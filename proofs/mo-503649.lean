import OMAStatements.S_mo_503649

namespace OMA.P_mo_503649

open OMA.S_mo_503649

noncomputable section

/-- The Wronskian matrix of `g : Fin n → ℝ → ℝ` at `x`. -/
def wronskianMatrix (n : ℕ) (g : Fin n → ℝ → ℝ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => iteratedDeriv i.val (g j) x

/-- The Wronskian determinant of `g : Fin n → ℝ → ℝ` at `x`. -/
def wronskian (n : ℕ) (g : Fin n → ℝ → ℝ) (x : ℝ) : ℝ :=
  (wronskianMatrix n g x).det

lemma contDiffOn_iteratedDeriv_Ioi {u : ℝ → ℝ} (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Set.Ioi 0)) :
    ∀ k : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv k u) (Set.Ioi 0) := by
  intro k
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

lemma differentiableAt_of_contDiffOn_Ioi {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Set.Ioi 0)) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    DifferentiableAt ℝ u x :=
  (hu.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)

/-- Leibniz rule for `iteratedDeriv` of a product of smooth functions on `(0, ∞)`. -/
lemma iteratedDeriv_mul_on_Ioi {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u (Set.Ioi 0)) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Set.Ioi 0)) :
    ∀ k : ℕ, ∀ x ∈ Set.Ioi (0 : ℝ),
      iteratedDeriv k (fun t => u t * v t) x =
        ∑ m ∈ Finset.range (k + 1),
          (k.choose m : ℝ) * iteratedDeriv (k - m) u x * iteratedDeriv m v x := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t => u t * v t) =ᶠ[nhds x]
        fun t => ∑ m ∈ Finset.range (k + 1),
          (k.choose m : ℝ) * iteratedDeriv (k - m) u t * iteratedDeriv m v t :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) (fun t ht => ih t ht)
    rw [hev.deriv_eq]
    have hdiff : ∀ m ∈ Finset.range (k + 1),
        HasDerivAt (fun t => (k.choose m : ℝ) * iteratedDeriv (k - m) u t * iteratedDeriv m v t)
          ((k.choose m : ℝ) * iteratedDeriv (k - m + 1) u x * iteratedDeriv m v x +
           (k.choose m : ℝ) * iteratedDeriv (k - m) u x * iteratedDeriv (m + 1) v x) x := by
      intro m _
      have hdu : HasDerivAt (iteratedDeriv (k - m) u) (iteratedDeriv (k - m + 1) u x) x := by
        rw [iteratedDeriv_succ]
        exact (differentiableAt_of_contDiffOn_Ioi (contDiffOn_iteratedDeriv_Ioi hu (k - m)) hx).hasDerivAt
      have hdv : HasDerivAt (iteratedDeriv m v) (iteratedDeriv (m + 1) v x) x := by
        rw [iteratedDeriv_succ]
        exact (differentiableAt_of_contDiffOn_Ioi (contDiffOn_iteratedDeriv_Ioi hv m) hx).hasDerivAt
      have h1 : HasDerivAt (fun t => (k.choose m : ℝ) * iteratedDeriv (k - m) u t)
          ((k.choose m : ℝ) * iteratedDeriv (k - m + 1) u x) x := hdu.const_mul _
      have hm := h1.mul hdv
      change HasDerivAt (fun t => (k.choose m : ℝ) * iteratedDeriv (k - m) u t * iteratedDeriv m v t) _ x at hm
      exact hm.congr_deriv (by ring)
    have hsum_d : HasDerivAt (fun t => ∑ m ∈ Finset.range (k + 1),
        (k.choose m : ℝ) * iteratedDeriv (k - m) u t * iteratedDeriv m v t)
        (∑ m ∈ Finset.range (k + 1),
          ((k.choose m : ℝ) * iteratedDeriv (k - m + 1) u x * iteratedDeriv m v x +
           (k.choose m : ℝ) * iteratedDeriv (k - m) u x * iteratedDeriv (m + 1) v x)) x :=
      HasDerivAt.fun_sum hdiff
    rw [hsum_d.deriv, Finset.sum_add_distrib]
    have h1 : (∑ m ∈ Finset.range (k + 1),
          (k.choose m : ℝ) * iteratedDeriv (k - m + 1) u x * iteratedDeriv m v x) =
        iteratedDeriv (k + 1) u x * v x +
        ∑ m ∈ Finset.range k,
          (k.choose (m + 1) : ℝ) * iteratedDeriv (k - m) u x * iteratedDeriv (m + 1) v x := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero,
        add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m < k := Finset.mem_range.mp hm
      have hsub : 1 + (k - (m + 1)) = k - m := by omega
      rw [hsub]
    have h2 : (∑ m ∈ Finset.range (k + 1),
          (k.choose m : ℝ) * iteratedDeriv (k - m) u x * iteratedDeriv (m + 1) v x) =
        (∑ m ∈ Finset.range k,
          (k.choose m : ℝ) * iteratedDeriv (k - m) u x * iteratedDeriv (m + 1) v x) +
        u x * iteratedDeriv (k + 1) v x := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
    rw [h1, h2]
    have hcomb : (∑ m ∈ Finset.range k,
          (k.choose (m + 1) : ℝ) * iteratedDeriv (k - m) u x * iteratedDeriv (m + 1) v x) +
        (∑ m ∈ Finset.range k,
          (k.choose m : ℝ) * iteratedDeriv (k - m) u x * iteratedDeriv (m + 1) v x) =
        ∑ m ∈ Finset.range k,
          (((k + 1).choose (m + 1) : ℝ) * iteratedDeriv (k - m) u x * iteratedDeriv (m + 1) v x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hrhs : (∑ m ∈ Finset.range (k + 2),
          ((k + 1).choose m : ℝ) * iteratedDeriv (k + 1 - m) u x * iteratedDeriv m v x) =
        iteratedDeriv (k + 1) u x * v x +
        (∑ m ∈ Finset.range k,
          ((k + 1).choose (m + 1) : ℝ) * iteratedDeriv (k - m) u x * iteratedDeriv (m + 1) v x) +
        u x * iteratedDeriv (k + 1) v x := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.sub_self, iteratedDeriv_zero, Nat.add_sub_add_right]
      ring
    rw [hrhs]
    linarith [hcomb]

/-- Scaling every function by a smooth factor `h` scales the `n × n` Wronskian by `h(x)^n`. -/
lemma wronskian_mul_scale {n : ℕ} {h : ℝ → ℝ} {q : Fin n → ℝ → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h (Set.Ioi 0))
    (hq : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (q j) (Set.Ioi 0))
    {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    wronskian n (fun j t => h t * q j t) x = (h x) ^ n * wronskian n q x := by
  let L : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i m => if m.val ≤ i.val then (i.val.choose m.val : ℝ) * iteratedDeriv (i.val - m.val) h x else 0
  have hprod : wronskianMatrix n (fun j t => h t * q j t) x = L * wronskianMatrix n q x := by
    ext i j
    dsimp [wronskianMatrix, Matrix.mul_apply, L]
    rw [iteratedDeriv_mul_on_Ioi hh (hq j) i.val x hx]
    have hsum : (∑ m : Fin n,
        (if m.val ≤ i.val then (i.val.choose m.val : ℝ) * iteratedDeriv (i.val - m.val) h x else 0) *
          iteratedDeriv m.val (q j) x) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val ≤ i.val),
          (i.val.choose m.val : ℝ) * iteratedDeriv (i.val - m.val) h x * iteratedDeriv m.val (q j) x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    rw [hsum]
    refine Finset.sum_bij (fun m hm => ⟨m, lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) i.isLt⟩)
      (fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩)
      (fun m1 _ m2 _ heq => by simpa using congrArg Fin.val heq)
      (fun m hm => ⟨m.val, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Finset.mem_filter.mp hm).2), by ext; rfl⟩)
      (fun m _ => rfl)
  have hlow : L.IsLowerTriangular := by
    intro i m hlt
    dsimp [L]
    have hnot : ¬ m.val ≤ i.val := not_le.mpr hlt
    simp [hnot]
  have hdetL : L.det = (h x) ^ n := by
    rw [Matrix.det_of_isLowerTriangular L hlow]
    have hdiag : ∀ i : Fin n, L i i = h x := fun i => by
      dsimp [L]
      simp
    simp [hdiag]
  dsimp [wronskian]
  rw [hprod, Matrix.det_mul, hdetL]

/-- If `q 0 = 1` on `(0, ∞)`, then `W(q_0, ..., q_n) = W(q_1', ..., q_n')`. -/
lemma wronskian_cons_one {n : ℕ} {q : Fin (n + 1) → ℝ → ℝ}
    (hq0 : ∀ t ∈ Set.Ioi (0 : ℝ), q 0 t = 1) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    wronskian (n + 1) q x = wronskian n (fun j => deriv (q j.succ)) x := by
  dsimp [wronskian]
  rw [Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · have h00 : wronskianMatrix (n + 1) q x 0 0 = 1 := by
      dsimp [wronskianMatrix]
      rw [iteratedDeriv_zero]
      exact hq0 x hx
    simp only [Fin.val_zero, pow_zero, one_mul, h00]
    congr 1
    ext i j
    dsimp [wronskianMatrix, Matrix.submatrix]
    rw [iteratedDeriv_succ']
  · intro i _ hi
    have hival : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
    have hcol : wronskianMatrix (n + 1) q x i 0 = 0 := by
      dsimp [wronskianMatrix]
      have hev : q 0 =ᶠ[nhds x] fun _ => (1 : ℝ) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hq0
      rw [hev.iteratedDeriv_eq i.val]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hival
      rw [hk, iteratedDeriv_succ']
      simp [deriv_const]
    simp [hcol]
  · intro h; exact False.elim (h (Finset.mem_univ 0))

/-- One-step Pólya reduction for the Wronskian. -/
lemma wronskian_step {n : ℕ} {g : Fin (n + 1) → ℝ → ℝ}
    (hg : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (g j) (Set.Ioi 0))
    (hg0 : ∀ t ∈ Set.Ioi (0 : ℝ), g 0 t ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    wronskian (n + 1) g x =
      (g 0 x) ^ (n + 1) * wronskian n (fun j => deriv (fun t => g j.succ t / g 0 t)) x := by
  let q : Fin (n + 1) → ℝ → ℝ := fun j t => g j t / g 0 t
  have hq_smooth : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (q j) (Set.Ioi 0) :=
    fun j => (hg j).div (hg 0) hg0
  have heq_on : ∀ j, ∀ t ∈ Set.Ioi (0 : ℝ), g j t = g 0 t * q j t := fun j t ht => by
    dsimp [q]
    exact (mul_div_cancel₀ (g j t) (hg0 t ht)).symm
  have hW_eq : wronskian (n + 1) g x = wronskian (n + 1) (fun j t => g 0 t * q j t) x := by
    dsimp [wronskian]
    congr 1
    ext i j
    dsimp [wronskianMatrix]
    have hev : g j =ᶠ[nhds x] fun t => g 0 t * q j t :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) (heq_on j)
    exact hev.iteratedDeriv_eq i.val
  rw [hW_eq, wronskian_mul_scale (hg 0) hq_smooth hx,
    wronskian_cons_one (fun t ht => div_self (hg0 t ht)) hx]

/-- Pólya's theorem: if all leading Wronskians of smooth functions `g_0, ..., g_{n-1}` are nonzero
on `(0, ∞)`, then no nontrivial linear combination has `n` distinct positive zeros. -/
lemma polya_no_zeros :
    ∀ (n : ℕ) (g : Fin n → ℝ → ℝ),
      (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (g j) (Set.Ioi 0)) →
      (∀ (k : ℕ) (hk : k < n), ∀ t ∈ Set.Ioi (0 : ℝ),
        wronskian (k + 1) (fun j : Fin (k + 1) => g ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) t ≠ 0) →
      ∀ (x : Fin n → ℝ), (∀ i, 0 < x i) → StrictMono x →
      ∀ (c : Fin n → ℝ), (∀ i, ∑ j : Fin n, c j * g j (x i) = 0) → c = 0 := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ c _
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    intro g hg hW x hxpos hxmono c hc
    have hg0_ne : ∀ t ∈ Set.Ioi (0 : ℝ), g 0 t ≠ 0 := fun t ht => by
      have h1 := hW 0 (Nat.zero_lt_succ n) t ht
      dsimp [wronskian, wronskianMatrix] at h1
      simpa using h1
    let g' : Fin n → ℝ → ℝ := fun j => deriv (fun t => g j.succ t / g 0 t)
    have hg'_smooth : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (g' j) (Set.Ioi 0) := fun j =>
      ((hg j.succ).div (hg 0) hg0_ne).deriv_of_isOpen isOpen_Ioi (by simp)
    have hW' : ∀ (k : ℕ) (hk : k < n), ∀ t ∈ Set.Ioi (0 : ℝ),
        wronskian (k + 1) (fun j : Fin (k + 1) => g' ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) t ≠ 0 := by
      intro k hk t ht
      have hWk2 := hW (k + 1) (Nat.succ_lt_succ hk) t ht
      let gsub : Fin (k + 2) → ℝ → ℝ :=
        fun j => g ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_lt_succ hk)⟩
      have hstep := wronskian_step (g := gsub)
        (fun j => hg _) (fun s hs => hg0_ne s hs) ht
      have heq_sub : wronskian (k + 1) (fun j : Fin (k + 1) => deriv (fun s => gsub j.succ s / gsub 0 s)) t =
          wronskian (k + 1) (fun j : Fin (k + 1) => g' ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) t := by
        rfl
      rw [heq_sub] at hstep
      intro hzero
      apply hWk2
      change wronskian (k + 2) gsub t = 0
      rw [hstep, hzero, mul_zero]
    let Q : ℝ → ℝ := fun t => c 0 + ∑ j : Fin n, c j.succ * (g j.succ t / g 0 t)
    have hQ_zero : ∀ i : Fin (n + 1), Q (x i) = 0 := by
      intro i
      have hci := hc i
      rw [Fin.sum_univ_succ] at hci
      have hdiv : (c 0 * g 0 (x i) + ∑ j : Fin n, c j.succ * g j.succ (x i)) / g 0 (x i) = 0 := by
        rw [hci, zero_div]
      have hne : g 0 (x i) ≠ 0 := hg0_ne (x i) (hxpos i)
      dsimp [Q]
      rw [← hdiv, add_div, mul_div_cancel_right₀ _ hne, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc]
    have hQ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Q (Set.Ioi 0) :=
      contDiffOn_const.add (ContDiffOn.sum fun j _ =>
        contDiffOn_const.mul ((hg j.succ).div (hg 0) hg0_ne))
    have hrolle : ∀ i : Fin n, ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv Q y = 0 := by
      intro i
      have hlt : x i.castSucc < x i.succ := hxmono Fin.castSucc_lt_succ
      have hsub : Set.Icc (x i.castSucc) (x i.succ) ⊆ Set.Ioi 0 := fun t ht =>
        lt_of_lt_of_le (hxpos i.castSucc) ht.1
      have hcont : ContinuousOn Q (Set.Icc (x i.castSucc) (x i.succ)) :=
        (hQ_smooth.continuousOn).mono hsub
      exact exists_deriv_eq_zero hlt hcont (by rw [hQ_zero, hQ_zero])
    choose y hy_mem hy_deriv using hrolle
    have hy_pos : ∀ i : Fin n, 0 < y i := fun i => lt_trans (hxpos i.castSucc) (hy_mem i).1
    have hy_mono : StrictMono y := by
      intro a b hab
      have h1 : y a < x a.succ := (hy_mem a).2
      have h2 : x b.castSucc < y b := (hy_mem b).1
      have h3 : x a.succ ≤ x b.castSucc := by
        apply hxmono.monotone
        exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hab)
      exact lt_of_lt_of_le h1 (le_trans h3 h2.le)
    have hQ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), deriv Q t = ∑ j : Fin n, c j.succ * g' j t := by
      intro t ht
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          HasDerivAt (fun s => c j.succ * (g j.succ s / g 0 s)) (c j.succ * g' j t) t := by
        intro j _
        have hd : DifferentiableAt ℝ (fun s => g j.succ s / g 0 s) t :=
          differentiableAt_of_contDiffOn_Ioi ((hg j.succ).div (hg 0) hg0_ne) ht
        exact hd.hasDerivAt.const_mul (c j.succ)
      have hsum_t : HasDerivAt (fun s => ∑ j : Fin n, c j.succ * (g j.succ s / g 0 s))
          (∑ j : Fin n, c j.succ * g' j t) t := HasDerivAt.fun_sum hterm
      have htot : HasDerivAt Q (0 + ∑ j : Fin n, c j.succ * g' j t) t :=
        (hasDerivAt_const t (c 0)).add hsum_t
      simpa using htot.deriv
    have hc_succ : (fun j : Fin n => c j.succ) = 0 :=
      ih g' hg'_smooth hW' y hy_pos hy_mono (fun j => c j.succ) (fun i => by
        rw [← hQ_deriv (y i) (hy_pos i)]
        exact hy_deriv i)
    have hc0 : c 0 = 0 := by
      have h0 := hc 0
      rw [Fin.sum_univ_succ] at h0
      have hsum0 : (∑ j : Fin n, c j.succ * g j.succ (x 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : c j.succ = 0 := congrFun hc_succ j
        simp [hj]
      rw [hsum0, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right (hg0_ne (x 0) (hxpos 0))
    ext i
    refine Fin.cases hc0 (fun j => congrFun hc_succ j) i

/-- Helper: Bell polynomial derivatives for a smooth function satisfying `deriv g = g * L` on `(0, ∞)`. -/
lemma bell_derivs {g L L1 L2 L3 : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0))
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L (Set.Ioi 0))
    (hL1 : ContDiffOn ℝ (⊤ : ℕ∞) L1 (Set.Ioi 0))
    (hL2 : ContDiffOn ℝ (⊤ : ℕ∞) L2 (Set.Ioi 0))
    (hdg : ∀ x ∈ Set.Ioi (0 : ℝ), deriv g x = g x * L x)
    (hdL : ∀ x ∈ Set.Ioi (0 : ℝ), deriv L x = L1 x)
    (hdL1 : ∀ x ∈ Set.Ioi (0 : ℝ), deriv L1 x = L2 x)
    (hdL2 : ∀ x ∈ Set.Ioi (0 : ℝ), deriv L2 x = L3 x)
    {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    iteratedDeriv 0 g x = g x ∧
    iteratedDeriv 1 g x = g x * L x ∧
    iteratedDeriv 2 g x = g x * (L1 x + L x ^ 2) ∧
    iteratedDeriv 3 g x = g x * (L2 x + 3 * L x * L1 x + L x ^ 3) ∧
    iteratedDeriv 4 g x = g x * (L3 x + 4 * L x * L2 x + 3 * L1 x ^ 2 + 6 * L x ^ 2 * L1 x + L x ^ 4) := by
  have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), iteratedDeriv 1 g t = g t * L t := fun t ht => by
    rw [iteratedDeriv_one]; exact hdg t ht
  have h2 : ∀ t ∈ Set.Ioi (0 : ℝ), iteratedDeriv 2 g t = g t * (L1 t + L t ^ 2) := by
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv 1 g =ᶠ[nhds t] fun s => g s * L s :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) h1
    rw [hev.deriv_eq]
    have hdg' : HasDerivAt g (g t * L t) t := by
      rw [← hdg t ht]; exact (differentiableAt_of_contDiffOn_Ioi hg ht).hasDerivAt
    have hdL' : HasDerivAt L (L1 t) t := by
      rw [← hdL t ht]; exact (differentiableAt_of_contDiffOn_Ioi hL ht).hasDerivAt
    have hprod := hdg'.mul hdL'
    change HasDerivAt (fun s => g s * L s) _ t at hprod
    rw [hprod.deriv]; ring
  have h3 : ∀ t ∈ Set.Ioi (0 : ℝ),
      iteratedDeriv 3 g t = g t * (L2 t + 3 * L t * L1 t + L t ^ 3) := by
    intro t ht
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv 2 g =ᶠ[nhds t] fun s => g s * (L1 s + L s ^ 2) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) h2
    rw [hev.deriv_eq]
    have hdg' : HasDerivAt g (g t * L t) t := by
      rw [← hdg t ht]; exact (differentiableAt_of_contDiffOn_Ioi hg ht).hasDerivAt
    have hdL' : HasDerivAt L (L1 t) t := by
      rw [← hdL t ht]; exact (differentiableAt_of_contDiffOn_Ioi hL ht).hasDerivAt
    have hdL1' : HasDerivAt L1 (L2 t) t := by
      rw [← hdL1 t ht]; exact (differentiableAt_of_contDiffOn_Ioi hL1 ht).hasDerivAt
    have hpow : HasDerivAt (fun s => L s ^ 2) (2 * L t ^ 1 * L1 t) t := hdL'.pow 2
    have hprod := hdg'.mul (hdL1'.add hpow)
    change HasDerivAt (fun s => g s * (L1 s + L s ^ 2)) _ t at hprod
    rw [hprod.deriv]; dsimp only [Pi.add_apply]; ring
  have h4 : iteratedDeriv 4 g x =
      g x * (L3 x + 4 * L x * L2 x + 3 * L1 x ^ 2 + 6 * L x ^ 2 * L1 x + L x ^ 4) := by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv 3 g =ᶠ[nhds x] fun s => g s * (L2 s + 3 * L s * L1 s + L s ^ 3) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) h3
    rw [hev.deriv_eq]
    have hdg' : HasDerivAt g (g x * L x) x := by
      rw [← hdg x hx]; exact (differentiableAt_of_contDiffOn_Ioi hg hx).hasDerivAt
    have hdL' : HasDerivAt L (L1 x) x := by
      rw [← hdL x hx]; exact (differentiableAt_of_contDiffOn_Ioi hL hx).hasDerivAt
    have hdL1' : HasDerivAt L1 (L2 x) x := by
      rw [← hdL1 x hx]; exact (differentiableAt_of_contDiffOn_Ioi hL1 hx).hasDerivAt
    have hdL2' : HasDerivAt L2 (L3 x) x := by
      rw [← hdL2 x hx]; exact (differentiableAt_of_contDiffOn_Ioi hL2 hx).hasDerivAt
    have hmid : HasDerivAt (fun s => 3 * L s * L1 s)
        (3 * L1 x * L1 x + 3 * L x * L2 x) x := by
      have h3L : HasDerivAt (fun s => 3 * L s) (3 * L1 x) x := hdL'.const_mul 3
      have hmul := h3L.mul hdL1'
      change HasDerivAt (fun s => 3 * L s * L1 s) _ x at hmul
      exact hmul.congr_deriv (by ring)
    have hpow : HasDerivAt (fun s => L s ^ 3) (3 * L x ^ 2 * L1 x) x := hdL'.pow 3
    have hprod := hdg'.mul ((hdL2'.add hmid).add hpow)
    change HasDerivAt (fun s => g s * (L2 s + 3 * L s * L1 s + L s ^ 3)) _ x at hprod
    rw [hprod.deriv]; dsimp only [Pi.add_apply]; ring
  exact ⟨by simp, h1 x hx, h2 x hx, h3 x hx, h4⟩

lemma contDiffOn_rpow_shift (a r : ℝ) (ha : 0 < a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => (x + a) ^ r) (Set.Ioi 0) := by
  intro x hx
  have hpos : x + a ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hx])
  exact (Real.contDiffAt_rpow_const_of_ne hpos).comp_contDiffWithinAt x
    (contDiffWithinAt_id.add contDiffWithinAt_const)

lemma hasDerivAt_rpow_shift (a r x : ℝ) (hpos : 0 < x + a) :
    HasDerivAt (fun t : ℝ => (t + a) ^ r) ((x + a) ^ r * (r * (x + a)⁻¹)) x := by
  have hlin : HasDerivAt (fun t : ℝ => t + a) 1 x := by
    simpa using (hasDerivAt_id x).add_const a
  have h1 : HasDerivAt (fun t : ℝ => (t + a) ^ r) (r * (x + a) ^ (r - 1) * 1) x := by
    simpa [mul_comm, mul_assoc] using hlin.rpow_const (Or.inl (ne_of_gt hpos))
  convert h1 using 1
  rw [Real.rpow_sub hpos, Real.rpow_one, div_eq_mul_inv]
  ring

lemma contDiffOn_f (r : ℝ) (j : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (f r j) (Set.Ioi 0) := by
  fin_cases j
  · exact contDiffOn_const
  · exact contDiffOn_rpow_shift 4 r (by norm_num)
  · exact (contDiffOn_rpow_shift 4 r (by norm_num)).mul (contDiffOn_rpow_shift 3 r (by norm_num))
  · exact ((contDiffOn_rpow_shift 4 r (by norm_num)).mul (contDiffOn_rpow_shift 3 r (by norm_num))).mul
      (contDiffOn_rpow_shift 2 r (by norm_num))
  · exact (((contDiffOn_rpow_shift 4 r (by norm_num)).mul (contDiffOn_rpow_shift 3 r (by norm_num))).mul
      (contDiffOn_rpow_shift 2 r (by norm_num))).mul (contDiffOn_rpow_shift 1 r (by norm_num))

lemma f_pos (r : ℝ) (j : Fin 5) {x : ℝ} (hx : 0 < x) : 0 < f r j x := by
  fin_cases j <;> dsimp [f] <;> positivity

lemma contDiffOn_inv_pow_shift (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => ((x + a)⁻¹) ^ k) (Set.Ioi 0) :=
  ((contDiffOn_id.add contDiffOn_const).inv fun x hx =>
    ne_of_gt (by simp only [id_eq]; linarith [Set.mem_Ioi.mp hx])).pow k

lemma hasDerivAt_inv_pow_shift (a x : ℝ) (hpos : 0 < x + a) (k : ℕ) :
    HasDerivAt (fun t : ℝ => ((t + a)⁻¹) ^ k) (-(k : ℝ) * ((x + a)⁻¹) ^ (k + 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ => (t + a)⁻¹) (-((x + a) ^ 2)⁻¹) x := by
    have hlin : HasDerivAt (fun t : ℝ => t + a) 1 x := by
      simpa using (hasDerivAt_id x).add_const a
    have hi := hlin.inv (ne_of_gt hpos)
    change HasDerivAt (fun t : ℝ => (t + a)⁻¹) _ x at hi
    exact hi.congr_deriv (by rw [neg_div, one_div])
  have h2 := h1.pow k
  change HasDerivAt (fun t : ℝ => ((t + a)⁻¹) ^ k) _ x at h2
  refine h2.congr_deriv ?_
  rw [← inv_pow]
  cases k with
  | zero => simp
  | succ k => simp [pow_succ]; ring

/-- Log-derivative coefficients `U r i j x` for `i, j ∈ Fin 4` (representing `f_{j+1}^{(i+1)} / f_{j+1}`). -/
def U (r : ℝ) (x : ℝ) (i j : Fin 4) : ℝ :=
  let a1 := (x + 4)⁻¹
  let a2 := (x + 3)⁻¹
  let a3 := (x + 2)⁻¹
  let a4 := (x + 1)⁻¹
  let S1 : Fin 4 → ℝ := ![a1, a1 + a2, a1 + a2 + a3, a1 + a2 + a3 + a4]
  let S2 : Fin 4 → ℝ := ![a1^2, a1^2 + a2^2, a1^2 + a2^2 + a3^2, a1^2 + a2^2 + a3^2 + a4^2]
  let S3 : Fin 4 → ℝ := ![a1^3, a1^3 + a2^3, a1^3 + a2^3 + a3^3, a1^3 + a2^3 + a3^3 + a4^3]
  let S4 : Fin 4 → ℝ := ![a1^4, a1^4 + a2^4, a1^4 + a2^4 + a3^4, a1^4 + a2^4 + a3^4 + a4^4]
  let L := r * S1 j
  let L1 := -r * S2 j
  let L2 := 2 * r * S3 j
  let L3 := -6 * r * S4 j
  match i with
  | ⟨0, _⟩ => L
  | ⟨1, _⟩ => L1 + L ^ 2
  | ⟨2, _⟩ => L2 + 3 * L * L1 + L ^ 3
  | ⟨3, _⟩ => L3 + 4 * L * L2 + 3 * L1 ^ 2 + 6 * L ^ 2 * L1 + L ^ 4

lemma iteratedDeriv_f_eq_mul_U (r : ℝ) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ))
    (i j : Fin 4) :
    iteratedDeriv (i.val + 1) (f r j.succ) x = f r j.succ x * U r x i j := by
  have hx0 : 0 < x := hx
  have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < t + 4 := fun t ht => by linarith [Set.mem_Ioi.mp ht]
  have h2 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < t + 3 := fun t ht => by linarith [Set.mem_Ioi.mp ht]
  have h3 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < t + 2 := fun t ht => by linarith [Set.mem_Ioi.mp ht]
  have h4 : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < t + 1 := fun t ht => by linarith [Set.mem_Ioi.mp ht]
  have hc4 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => (x + 4)⁻¹) (Set.Ioi 0) := by
    simpa using contDiffOn_inv_pow_shift 4 (by norm_num) 1
  have hc3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => (x + 3)⁻¹) (Set.Ioi 0) := by
    simpa using contDiffOn_inv_pow_shift 3 (by norm_num) 1
  have hc2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => (x + 2)⁻¹) (Set.Ioi 0) := by
    simpa using contDiffOn_inv_pow_shift 2 (by norm_num) 1
  have hc1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : ℝ => (x + 1)⁻¹) (Set.Ioi 0) := by
    simpa using contDiffOn_inv_pow_shift 1 (by norm_num) 1
  fin_cases j
  · -- j = 0: f 1 = (x+4)^r
    have hb := bell_derivs
      (g := f r 1)
      (L := fun t => r * (t + 4)⁻¹)
      (L1 := fun t => -r * ((t + 4)⁻¹) ^ 2)
      (L2 := fun t => 2 * r * ((t + 4)⁻¹) ^ 3)
      (L3 := fun t => -6 * r * ((t + 4)⁻¹) ^ 4)
      (contDiffOn_f r 1)
      (contDiffOn_const.mul hc4)
      (contDiffOn_const.mul (contDiffOn_inv_pow_shift 4 (by norm_num) 2))
      (contDiffOn_const.mul (contDiffOn_inv_pow_shift 4 (by norm_num) 3))
      (fun t ht => (hasDerivAt_rpow_shift 4 r t (h1 t ht)).deriv)
      (fun t ht => by
        have hd := (hasDerivAt_inv_pow_shift 4 t (h1 t ht) 1).const_mul r
        convert hd.deriv using 1; simp; ring)
      (fun t ht => by
        have hd := (hasDerivAt_inv_pow_shift 4 t (h1 t ht) 2).const_mul (-r)
        convert hd.deriv using 1; norm_num; ring)
      (fun t ht => by
        have hd := (hasDerivAt_inv_pow_shift 4 t (h1 t ht) 3).const_mul (2 * r)
        convert hd.deriv using 1; norm_num; ring)
      hx
    fin_cases i
    · exact hb.2.1
    · exact hb.2.2.1
    · exact hb.2.2.2.1
    · exact hb.2.2.2.2
  · -- j = 1: f 2 = (x+4)^r * (x+3)^r
    have hb := bell_derivs
      (g := f r 2)
      (L := fun t => r * ((t + 4)⁻¹ + (t + 3)⁻¹))
      (L1 := fun t => -r * (((t + 4)⁻¹) ^ 2 + ((t + 3)⁻¹) ^ 2))
      (L2 := fun t => 2 * r * (((t + 4)⁻¹) ^ 3 + ((t + 3)⁻¹) ^ 3))
      (L3 := fun t => -6 * r * (((t + 4)⁻¹) ^ 4 + ((t + 3)⁻¹) ^ 4))
      (contDiffOn_f r 2)
      (contDiffOn_const.mul (hc4.add hc3))
      (contDiffOn_const.mul ((contDiffOn_inv_pow_shift 4 (by norm_num) 2).add
        (contDiffOn_inv_pow_shift 3 (by norm_num) 2)))
      (contDiffOn_const.mul ((contDiffOn_inv_pow_shift 4 (by norm_num) 3).add
        (contDiffOn_inv_pow_shift 3 (by norm_num) 3)))
      (fun t ht => by
        have hd : HasDerivAt (f r 2) _ t :=
          (hasDerivAt_rpow_shift 4 r t (h1 t ht)).mul (hasDerivAt_rpow_shift 3 r t (h2 t ht))
        rw [hd.deriv]; dsimp [f]; ring)
      (fun t ht => by
        have hd := ((hasDerivAt_inv_pow_shift 4 t (h1 t ht) 1).add
          (hasDerivAt_inv_pow_shift 3 t (h2 t ht) 1)).const_mul r
        convert hd.deriv using 1; simp; ring)
      (fun t ht => by
        have hd := ((hasDerivAt_inv_pow_shift 4 t (h1 t ht) 2).add
          (hasDerivAt_inv_pow_shift 3 t (h2 t ht) 2)).const_mul (-r)
        convert hd.deriv using 1; norm_num; ring)
      (fun t ht => by
        have hd := ((hasDerivAt_inv_pow_shift 4 t (h1 t ht) 3).add
          (hasDerivAt_inv_pow_shift 3 t (h2 t ht) 3)).const_mul (2 * r)
        convert hd.deriv using 1; norm_num; ring)
      hx
    fin_cases i
    · exact hb.2.1
    · exact hb.2.2.1
    · exact hb.2.2.2.1
    · exact hb.2.2.2.2
  · -- j = 2: f 3 = (x+4)^r * (x+3)^r * (x+2)^r
    have hb := bell_derivs
      (g := f r 3)
      (L := fun t => r * ((t + 4)⁻¹ + (t + 3)⁻¹ + (t + 2)⁻¹))
      (L1 := fun t => -r * (((t + 4)⁻¹) ^ 2 + ((t + 3)⁻¹) ^ 2 + ((t + 2)⁻¹) ^ 2))
      (L2 := fun t => 2 * r * (((t + 4)⁻¹) ^ 3 + ((t + 3)⁻¹) ^ 3 + ((t + 2)⁻¹) ^ 3))
      (L3 := fun t => -6 * r * (((t + 4)⁻¹) ^ 4 + ((t + 3)⁻¹) ^ 4 + ((t + 2)⁻¹) ^ 4))
      (contDiffOn_f r 3)
      (contDiffOn_const.mul ((hc4.add hc3).add hc2))
      (contDiffOn_const.mul (((contDiffOn_inv_pow_shift 4 (by norm_num) 2).add
        (contDiffOn_inv_pow_shift 3 (by norm_num) 2)).add
        (contDiffOn_inv_pow_shift 2 (by norm_num) 2)))
      (contDiffOn_const.mul (((contDiffOn_inv_pow_shift 4 (by norm_num) 3).add
        (contDiffOn_inv_pow_shift 3 (by norm_num) 3)).add
        (contDiffOn_inv_pow_shift 2 (by norm_num) 3)))
      (fun t ht => by
        have hd : HasDerivAt (f r 3) _ t :=
          ((hasDerivAt_rpow_shift 4 r t (h1 t ht)).mul
            (hasDerivAt_rpow_shift 3 r t (h2 t ht))).mul (hasDerivAt_rpow_shift 2 r t (h3 t ht))
        rw [hd.deriv]; dsimp [f]; ring)
      (fun t ht => by
        have hd := (((hasDerivAt_inv_pow_shift 4 t (h1 t ht) 1).add
          (hasDerivAt_inv_pow_shift 3 t (h2 t ht) 1)).add
          (hasDerivAt_inv_pow_shift 2 t (h3 t ht) 1)).const_mul r
        convert hd.deriv using 1; simp; ring)
      (fun t ht => by
        have hd := (((hasDerivAt_inv_pow_shift 4 t (h1 t ht) 2).add
          (hasDerivAt_inv_pow_shift 3 t (h2 t ht) 2)).add
          (hasDerivAt_inv_pow_shift 2 t (h3 t ht) 2)).const_mul (-r)
        convert hd.deriv using 1; norm_num; ring)
      (fun t ht => by
        have hd := (((hasDerivAt_inv_pow_shift 4 t (h1 t ht) 3).add
          (hasDerivAt_inv_pow_shift 3 t (h2 t ht) 3)).add
          (hasDerivAt_inv_pow_shift 2 t (h3 t ht) 3)).const_mul (2 * r)
        convert hd.deriv using 1; norm_num; ring)
      hx
    fin_cases i
    · exact hb.2.1
    · exact hb.2.2.1
    · exact hb.2.2.2.1
    · exact hb.2.2.2.2
  · -- j = 3: f 4 = (x+4)^r * (x+3)^r * (x+2)^r * (x+1)^r
    have hb := bell_derivs
      (g := f r 4)
      (L := fun t => r * ((t + 4)⁻¹ + (t + 3)⁻¹ + (t + 2)⁻¹ + (t + 1)⁻¹))
      (L1 := fun t => -r * (((t + 4)⁻¹) ^ 2 + ((t + 3)⁻¹) ^ 2 + ((t + 2)⁻¹) ^ 2 + ((t + 1)⁻¹) ^ 2))
      (L2 := fun t => 2 * r * (((t + 4)⁻¹) ^ 3 + ((t + 3)⁻¹) ^ 3 + ((t + 2)⁻¹) ^ 3 + ((t + 1)⁻¹) ^ 3))
      (L3 := fun t => -6 * r * (((t + 4)⁻¹) ^ 4 + ((t + 3)⁻¹) ^ 4 + ((t + 2)⁻¹) ^ 4 + ((t + 1)⁻¹) ^ 4))
      (contDiffOn_f r 4)
      (contDiffOn_const.mul (((hc4.add hc3).add hc2).add hc1))
      (contDiffOn_const.mul ((((contDiffOn_inv_pow_shift 4 (by norm_num) 2).add
        (contDiffOn_inv_pow_shift 3 (by norm_num) 2)).add
        (contDiffOn_inv_pow_shift 2 (by norm_num) 2)).add
        (contDiffOn_inv_pow_shift 1 (by norm_num) 2)))
      (contDiffOn_const.mul ((((contDiffOn_inv_pow_shift 4 (by norm_num) 3).add
        (contDiffOn_inv_pow_shift 3 (by norm_num) 3)).add
        (contDiffOn_inv_pow_shift 2 (by norm_num) 3)).add
        (contDiffOn_inv_pow_shift 1 (by norm_num) 3)))
      (fun t ht => by
        have hd : HasDerivAt (f r 4) _ t :=
          (((hasDerivAt_rpow_shift 4 r t (h1 t ht)).mul
            (hasDerivAt_rpow_shift 3 r t (h2 t ht))).mul (hasDerivAt_rpow_shift 2 r t (h3 t ht))).mul
            (hasDerivAt_rpow_shift 1 r t (h4 t ht))
        rw [hd.deriv]; dsimp [f]; ring)
      (fun t ht => by
        have hd := ((((hasDerivAt_inv_pow_shift 4 t (h1 t ht) 1).add
          (hasDerivAt_inv_pow_shift 3 t (h2 t ht) 1)).add
          (hasDerivAt_inv_pow_shift 2 t (h3 t ht) 1)).add
          (hasDerivAt_inv_pow_shift 1 t (h4 t ht) 1)).const_mul r
        convert hd.deriv using 1; simp; ring)
      (fun t ht => by
        have hd := ((((hasDerivAt_inv_pow_shift 4 t (h1 t ht) 2).add
          (hasDerivAt_inv_pow_shift 3 t (h2 t ht) 2)).add
          (hasDerivAt_inv_pow_shift 2 t (h3 t ht) 2)).add
          (hasDerivAt_inv_pow_shift 1 t (h4 t ht) 2)).const_mul (-r)
        convert hd.deriv using 1; norm_num; ring)
      (fun t ht => by
        have hd := ((((hasDerivAt_inv_pow_shift 4 t (h1 t ht) 3).add
          (hasDerivAt_inv_pow_shift 3 t (h2 t ht) 3)).add
          (hasDerivAt_inv_pow_shift 2 t (h3 t ht) 3)).add
          (hasDerivAt_inv_pow_shift 1 t (h4 t ht) 3)).const_mul (2 * r)
        convert hd.deriv using 1; norm_num; ring)
      hx
    fin_cases i
    · exact hb.2.1
    · exact hb.2.2.1
    · exact hb.2.2.2.1
    · exact hb.2.2.2.2

/-- Factoring out `f_j(x)` from columns reduces the `(m+1) × (m+1)` Wronskian of `f`
to `∏_{j=1}^m f_j(x) * det(U)`. -/
lemma wronskian_f_eq_prod_det_U {m : ℕ} (hm : m ≤ 4) (r : ℝ) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    wronskian (m + 1) (fun j : Fin (m + 1) => f r ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_succ hm)⟩) x =
      (∏ j : Fin m, f r ⟨j.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) (Nat.succ_le_succ hm)⟩ x) *
        (Matrix.of fun i j : Fin m =>
          U r x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩).det := by
  rw [wronskian_cons_one (fun _ _ => rfl) hx]
  let D : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun j : Fin m =>
      f r ⟨j.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) (Nat.succ_le_succ hm)⟩ x
  let M : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j : Fin m =>
      U r x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  have hmat : wronskianMatrix m (fun j : Fin m => deriv (f r ⟨j.val + 1,
        lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) (Nat.succ_le_succ hm)⟩)) x = M * D := by
    ext i j
    dsimp only [wronskianMatrix, M, D]
    rw [Matrix.mul_diagonal]
    simp only [Matrix.of_apply]
    rw [← iteratedDeriv_succ']
    have h := iteratedDeriv_f_eq_mul_U r hx ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
    change iteratedDeriv (i.val + 1) (f r (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin 4).succ) x = _
    rw [h, mul_comm]; rfl
  dsimp [wronskian]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

lemma det_U_1_pos {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    0 < (Matrix.of fun i j : Fin 1 => U r x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det := by
  simp only [Matrix.det_fin_one, Matrix.of_apply, U, Fin.val_zero]
  dsimp
  positivity

lemma det_U_2_pos {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    0 < (Matrix.of fun i j : Fin 2 => U r x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  set s := r - 1
  have hs : 0 < s := by linarith
  have hreq : r = s + 1 := by linarith
  have heq : (Matrix.of fun i j : Fin 2 => U r x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det =
      r ^ 2 * ((6 + 2 * x) + s * (7 + 2 * x)) / ((x + 4) ^ 2 * (x + 3) ^ 2) := by
    rw [Matrix.det_fin_two]
    dsimp [U]
    rw [hreq]
    field_simp [hd4, hd3]
    ring
  rw [heq]
  positivity

lemma det_U_3_pos {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    0 < (Matrix.of fun i j : Fin 3 => U r x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  set s := r - 1
  have hs : 0 < s := by linarith
  have hreq : r = s + 1 := by linarith
  let Q4 : ℝ :=
    (432 + 720 * x + 444 * x ^ 2 + 120 * x ^ 3 + 12 * x ^ 4)
    + s * (1628 + 2588 * x + 1510 * x ^ 2 + 384 * x ^ 3 + 36 * x ^ 4)
    + s ^ 2 * (2094 + 3118 * x + 1707 * x ^ 2 + 408 * x ^ 3 + 36 * x ^ 4)
    + s ^ 3 * (910 + 1254 * x + 641 * x ^ 2 + 144 * x ^ 3 + 12 * x ^ 4)
  have heq : (Matrix.of fun i j : Fin 3 => U r x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det =
      r ^ 3 * Q4 / ((x + 4) ^ 3 * (x + 3) ^ 4 * (x + 2) ^ 3) := by
    rw [Matrix.det_fin_three]
    dsimp [U, Q4]
    rw [hreq]
    field_simp [hd4, hd3, hd2]
    ring
  rw [heq]
  have hQ4 : 0 < Q4 := by dsimp [Q4]; positivity
  positivity

lemma det_fin_four_laplace (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
      (M 0 0 * M 1 2 - M 0 2 * M 1 0) * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
      (M 0 0 * M 1 3 - M 0 3 * M 1 0) * (M 2 1 * M 3 2 - M 2 2 * M 3 1) +
      (M 0 1 * M 1 2 - M 0 2 * M 1 1) * (M 2 0 * M 3 3 - M 2 3 * M 3 0) -
      (M 0 1 * M 1 3 - M 0 3 * M 1 1) * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
      (M 0 2 * M 1 3 - M 0 3 * M 1 2) * (M 2 0 * M 3 1 - M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 by decide,
    show Fin.succ (0 : Fin 3) = (1 : Fin 4) by decide,
    show Fin.succ (1 : Fin 3) = (2 : Fin 4) by decide,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) by decide,
    show (0 : Fin 4).succAbove 0 = 1 by decide, show (0 : Fin 4).succAbove 1 = 2 by decide,
    show (0 : Fin 4).succAbove 2 = 3 by decide, show (1 : Fin 4).succAbove 0 = 0 by decide,
    show (1 : Fin 4).succAbove 1 = 2 by decide, show (1 : Fin 4).succAbove 2 = 3 by decide,
    show (2 : Fin 4).succAbove 0 = 0 by decide, show (2 : Fin 4).succAbove 1 = 1 by decide,
    show (2 : Fin 4).succAbove 2 = 3 by decide, show (3 : Fin 4).succAbove 0 = 0 by decide,
    show (3 : Fin 4).succAbove 1 = 1 by decide, show (3 : Fin 4).succAbove 2 = 2 by decide]
  ring

private lemma div_eq_mul_div {a b k : ℝ} (hk : k ≠ 0) : a / b = (a * k) / (b * k) := by
  rw [mul_div_mul_right _ _ hk]

private lemma u4_row0_eq {r n1 D : ℝ} : r * (n1 / D) = (r * n1) / D := by ring

private lemma u4_row1_eq {r n1 n2 D : ℝ} (hD : D ≠ 0) :
    -r * (n2 / D ^ 2) + (r * (n1 / D)) ^ 2 = (-r * n2 + r ^ 2 * n1 ^ 2) / D ^ 2 := by
  field_simp [hD]

private lemma u4_row2_eq {r n1 n2 n3 D : ℝ} (hD : D ≠ 0) :
    2 * r * (n3 / D ^ 3) + 3 * (r * (n1 / D)) * (-r * (n2 / D ^ 2)) + (r * (n1 / D)) ^ 3 =
      (2 * r * n3 - 3 * r ^ 2 * n1 * n2 + r ^ 3 * n1 ^ 3) / D ^ 3 := by
  field_simp [hD]; ring

private lemma u4_row3_eq {r n1 n2 n3 n4 D : ℝ} (hD : D ≠ 0) :
    -6 * r * (n4 / D ^ 4) + 4 * (r * (n1 / D)) * (2 * r * (n3 / D ^ 3)) +
      3 * (-r * (n2 / D ^ 2)) ^ 2 + 6 * (r * (n1 / D)) ^ 2 * (-r * (n2 / D ^ 2)) +
      (r * (n1 / D)) ^ 4 =
      (-6 * r * n4 + 8 * r ^ 2 * n1 * n3 + 3 * r ^ 2 * n2 ^ 2 -
        6 * r ^ 3 * n1 ^ 2 * n2 + r ^ 4 * n1 ^ 4) / D ^ 4 := by
  field_simp [hD]; ring

private lemma frac_sub_frac_eq {n1 d1 n2 d2 n3 d3 n4 d4 nb db m1 m2 : ℝ}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) (hd4 : d4 ≠ 0) (hdb : db ≠ 0) (hm2 : m2 ≠ 0)
    (hden1 : d1 * d2 = db * m2) (hden2 : d3 * d4 * m1 = db * m2)
    (hnum : n1 * n2 - m1 * (n3 * n4) = m2 * nb) :
    (n1 / d1) * (n2 / d2) - (n3 / d3) * (n4 / d4) = nb / db := by
  have hm1 : m1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hden2; exact mul_ne_zero hdb hm2 hden2.symm
  rw [div_mul_div_comm, div_mul_div_comm, hden1]
  have h2 : (n3 * n4) / (d3 * d4) = (m1 * (n3 * n4)) / (db * m2) := by
    rw [← hden2, mul_comm m1 (n3 * n4), mul_div_mul_right _ _ hm1]
  rw [h2, ← sub_div, hnum, mul_comm m2 nb, mul_div_mul_right _ _ hm2]

private lemma u4_bilinear1_eq {s m1 m2 u10 u11 v10 v11 v12 u20 u21 v20 v21 v22 a0 a1 a2 a3 : ℝ}
    (h0 : u10 * v10 - m1 * u20 * v20 = m2 * a0)
    (h1 : u10 * v11 + u11 * v10 - m1 * (u20 * v21 + u21 * v20) = m2 * a1)
    (h2 : u10 * v12 + u11 * v11 - m1 * (u20 * v22 + u21 * v21) = m2 * a2)
    (h3 : u11 * v12 - m1 * (u21 * v22) = m2 * a3) :
    (u10 + s * u11) * (v10 + s * v11 + s ^ 2 * v12) -
      m1 * ((u20 + s * u21) * (v20 + s * v21 + s ^ 2 * v22)) =
      m2 * (a0 + s * a1 + s ^ 2 * a2 + s ^ 3 * a3) := by
  linear_combination h0 + s * h1 + s ^ 2 * h2 + s ^ 3 * h3

private lemma u4_bilinear4_eq {s m1 m2 u10 u11 u12 u13 v10 v11 v12 v13 v14
    u20 u21 u22 u23 v20 v21 v22 v23 v24 b0 b1 b2 b3 b4 b5 b6 b7 : ℝ}
    (h0 : u10 * v10 - m1 * u20 * v20 = m2 * b0)
    (h1 : u10 * v11 + u11 * v10 - m1 * (u20 * v21 + u21 * v20) = m2 * b1)
    (h2 : u10 * v12 + u11 * v11 + u12 * v10 - m1 * (u20 * v22 + u21 * v21 + u22 * v20) = m2 * b2)
    (h3 : u10 * v13 + u11 * v12 + u12 * v11 + u13 * v10 - m1 * (u20 * v23 + u21 * v22 + u22 * v21 + u23 * v20) = m2 * b3)
    (h4 : u10 * v14 + u11 * v13 + u12 * v12 + u13 * v11 - m1 * (u20 * v24 + u21 * v23 + u22 * v22 + u23 * v21) = m2 * b4)
    (h5 : u11 * v14 + u12 * v13 + u13 * v12 - m1 * (u21 * v24 + u22 * v23 + u23 * v22) = m2 * b5)
    (h6 : u12 * v14 + u13 * v13 - m1 * (u22 * v24 + u23 * v23) = m2 * b6)
    (h7 : u13 * v14 - m1 * (u23 * v24) = m2 * b7) :
    (u10 + s * u11 + s ^ 2 * u12 + s ^ 3 * u13) * (v10 + s * v11 + s ^ 2 * v12 + s ^ 3 * v13 + s ^ 4 * v14) -
      m1 * ((u20 + s * u21 + s ^ 2 * u22 + s ^ 3 * u23) * (v20 + s * v21 + s ^ 2 * v22 + s ^ 3 * v23 + s ^ 4 * v24)) =
      m2 * (b0 + s * b1 + s ^ 2 * b2 + s ^ 3 * b3 + s ^ 4 * b4 + s ^ 5 * b5 + s ^ 6 * b6 + s ^ 7 * b7) := by
  linear_combination h0 + s * h1 + s ^ 2 * h2 + s ^ 3 * h3 + s ^ 4 * h4 + s ^ 5 * h5 + s ^ 6 * h6 + s ^ 7 * h7

private lemma u4_s1_eq {s c0 c1 b0 b1 : ℝ} (h0 : c0 = b0) (h1 : c1 = b1) :
    c0 + s * c1 = b0 + s * b1 := by rw [h0, h1]

private lemma u4_s2_eq {s c0 c1 c2 b0 b1 b2 : ℝ} (h0 : c0 = b0) (h1 : c1 = b1) (h2 : c2 = b2) :
    c0 + s * c1 + s ^ 2 * c2 = b0 + s * b1 + s ^ 2 * b2 := by rw [h0, h1, h2]

private lemma u4_s3_eq {s c0 c1 c2 c3 b0 b1 b2 b3 : ℝ}
    (h0 : c0 = b0) (h1 : c1 = b1) (h2 : c2 = b2) (h3 : c3 = b3) :
    c0 + s * c1 + s ^ 2 * c2 + s ^ 3 * c3 = b0 + s * b1 + s ^ 2 * b2 + s ^ 3 * b3 := by rw [h0, h1, h2, h3]

private lemma u4_s4_eq {s c0 c1 c2 c3 c4 b0 b1 b2 b3 b4 : ℝ}
    (h0 : c0 = b0) (h1 : c1 = b1) (h2 : c2 = b2) (h3 : c3 = b3) (h4 : c4 = b4) :
    c0 + s * c1 + s ^ 2 * c2 + s ^ 3 * c3 + s ^ 4 * c4 =
      b0 + s * b1 + s ^ 2 * b2 + s ^ 3 * b3 + s ^ 4 * b4 := by rw [h0, h1, h2, h3, h4]

private def cN1_0 (x : ℝ) : ℝ := (1)
private def cN1_1 (x : ℝ) : ℝ := (7 + 2 * x)
private def cN1_2 (x : ℝ) : ℝ := (26 + 18 * x + 3 * x ^ 2)
private def cN1_3 (x : ℝ) : ℝ := (50 + 70 * x + 30 * x ^ 2 + 4 * x ^ 3)
private def cN2_0 (x : ℝ) : ℝ := (1)
private def cN2_1 (x : ℝ) : ℝ := (25 + 14 * x + 2 * x ^ 2)
private def cN2_2 (x : ℝ) : ℝ := (244 + 324 * x + 162 * x ^ 2 + 36 * x ^ 3 + 3 * x ^ 4)
private def cN2_3 (x : ℝ) : ℝ := (820 + 2060 * x + 2162 * x ^ 2 + 1200 * x ^ 3 + 370 * x ^ 4 + 60 * x ^ 5 + 4 * x ^ 6)
private def cN3_0 (x : ℝ) : ℝ := (1)
private def cN3_1 (x : ℝ) : ℝ := (91 + 75 * x + 21 * x ^ 2 + 2 * x ^ 3)
private def cN3_2 (x : ℝ) : ℝ := (2456 + 4716 * x + 3810 * x ^ 2 + 1656 * x ^ 3 + 408 * x ^ 4 + 54 * x ^ 5 + 3 * x ^ 6)
private def cN3_3 (x : ℝ) : ℝ := (16280 + 57012 * x + 89550 * x ^ 2 + 82690 * x ^ 3 + 49350 * x ^ 4 + 19698 * x ^ 5 + 5250 * x ^ 6 + 900 * x ^ 7 + 90 * x ^ 8 + 4 * x ^ 9)
private def cN4_0 (x : ℝ) : ℝ := (1)
private def cN4_1 (x : ℝ) : ℝ := (337 + 364 * x + 150 * x ^ 2 + 28 * x ^ 3 + 2 * x ^ 4)
private def cN4_2 (x : ℝ) : ℝ := (26128 + 64992 * x + 71384 * x ^ 2 + 45240 * x ^ 3 + 18098 * x ^ 4 + 4680 * x ^ 5 + 764 * x ^ 6 + 72 * x ^ 7 + 3 * x ^ 8)
private def cN4_3 (x : ℝ) : ℝ := (357904 + 1607200 * x + 3322040 * x ^ 2 + 4185240 * x ^ 3 + 3582274 * x ^ 4 + 2195200 * x ^ 5 + 987480 * x ^ 6 + 328480 * x ^ 7 + 80174 * x ^ 8 + 14000 * x ^ 9 + 1660 * x ^ 10 + 120 * x ^ 11 + 4 * x ^ 12)

private lemma u4_S1_0 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ = cN1_0 x / (x + 4) := by
  have _ := hx; dsimp [cN1_0]; rw [one_div]

private lemma u4_S1_1 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ + (x + 3)⁻¹ = cN1_1 x / ((x + 4) * (x + 3)) := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN1_1]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S1_2 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ + (x + 3)⁻¹ + (x + 2)⁻¹ = cN1_2 x / ((x + 4) * (x + 3) * (x + 2)) := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN1_2]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S1_3 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ + (x + 3)⁻¹ + (x + 2)⁻¹ + (x + 1)⁻¹ = cN1_3 x / ((x + 4) * (x + 3) * (x + 2) * (x + 1)) := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN1_3]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S2_0 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 2 = cN2_0 x / (x + 4) ^ 2 := by
  have _ := hx; dsimp [cN2_0]; rw [one_div]; simp [inv_pow]

private lemma u4_S2_1 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 2 + (x + 3)⁻¹ ^ 2 = cN2_1 x / ((x + 4) * (x + 3)) ^ 2 := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN2_1]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S2_2 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 2 + (x + 3)⁻¹ ^ 2 + (x + 2)⁻¹ ^ 2 = cN2_2 x / ((x + 4) * (x + 3) * (x + 2)) ^ 2 := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN2_2]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S2_3 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 2 + (x + 3)⁻¹ ^ 2 + (x + 2)⁻¹ ^ 2 + (x + 1)⁻¹ ^ 2 = cN2_3 x / ((x + 4) * (x + 3) * (x + 2) * (x + 1)) ^ 2 := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN2_3]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S3_0 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 3 = cN3_0 x / (x + 4) ^ 3 := by
  have _ := hx; dsimp [cN3_0]; rw [one_div]; simp [inv_pow]

private lemma u4_S3_1 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 3 + (x + 3)⁻¹ ^ 3 = cN3_1 x / ((x + 4) * (x + 3)) ^ 3 := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN3_1]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S3_2 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 3 + (x + 3)⁻¹ ^ 3 + (x + 2)⁻¹ ^ 3 = cN3_2 x / ((x + 4) * (x + 3) * (x + 2)) ^ 3 := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN3_2]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S3_3 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 3 + (x + 3)⁻¹ ^ 3 + (x + 2)⁻¹ ^ 3 + (x + 1)⁻¹ ^ 3 = cN3_3 x / ((x + 4) * (x + 3) * (x + 2) * (x + 1)) ^ 3 := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN3_3]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S4_0 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 4 = cN4_0 x / (x + 4) ^ 4 := by
  have _ := hx; dsimp [cN4_0]; rw [one_div]; simp [inv_pow]

private lemma u4_S4_1 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 4 + (x + 3)⁻¹ ^ 4 = cN4_1 x / ((x + 4) * (x + 3)) ^ 4 := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN4_1]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S4_2 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 4 + (x + 3)⁻¹ ^ 4 + (x + 2)⁻¹ ^ 4 = cN4_2 x / ((x + 4) * (x + 3) * (x + 2)) ^ 4 := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN4_2]; field_simp [hd4, hd3, hd2, hd1]; ring

private lemma u4_S4_3 {x : ℝ} (hx : 0 < x) : (x + 4)⁻¹ ^ 4 + (x + 3)⁻¹ ^ 4 + (x + 2)⁻¹ ^ 4 + (x + 1)⁻¹ ^ 4 = cN4_3 x / ((x + 4) * (x + 3) * (x + 2) * (x + 1)) ^ 4 := by
  have hd4 : x + 4 ≠ 0 := by linarith
  have hd3 : x + 3 ≠ 0 := by linarith
  have hd2 : x + 2 ≠ 0 := by linarith
  have hd1 : x + 1 ≠ 0 := by linarith
  dsimp [cN4_3]; field_simp [hd4, hd3, hd2, hd1]; ring

private def cU00 (x : ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => (1)
  | ⟨1, _⟩ => (1)

private def cU01 (x : ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => (7 + 2 * x)
  | ⟨1, _⟩ => (7 + 2 * x)

private def cU02 (x : ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => (26 + 18 * x + 3 * x ^ 2)
  | ⟨1, _⟩ => (26 + 18 * x + 3 * x ^ 2)

private def cU03 (x : ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => (50 + 70 * x + 30 * x ^ 2 + 4 * x ^ 3)
  | ⟨1, _⟩ => (50 + 70 * x + 30 * x ^ 2 + 4 * x ^ 3)

private def cU10 (x : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (1)
  | ⟨2, _⟩ => (1)

private def cU11 (x : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => (24 + 14 * x + 2 * x ^ 2)
  | ⟨1, _⟩ => (73 + 42 * x + 6 * x ^ 2)
  | ⟨2, _⟩ => (49 + 28 * x + 4 * x ^ 2)

private def cU12 (x : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => (432 + 612 * x + 318 * x ^ 2 + 72 * x ^ 3 + 6 * x ^ 4)
  | ⟨1, _⟩ => (1108 + 1548 * x + 798 * x ^ 2 + 180 * x ^ 3 + 15 * x ^ 4)
  | ⟨2, _⟩ => (676 + 936 * x + 480 * x ^ 2 + 108 * x ^ 3 + 9 * x ^ 4)

private def cU13 (x : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => (1680 + 4940 * x + 5738 * x ^ 2 + 3400 * x ^ 3 + 1090 * x ^ 4 + 180 * x ^ 5 + 12 * x ^ 6)
  | ⟨1, _⟩ => (4180 + 11940 * x + 13638 * x ^ 2 + 8000 * x ^ 3 + 2550 * x ^ 4 + 420 * x ^ 5 + 28 * x ^ 6)
  | ⟨2, _⟩ => (2500 + 7000 * x + 7900 * x ^ 2 + 4600 * x ^ 3 + 1460 * x ^ 4 + 240 * x ^ 5 + 16 * x ^ 6)

private def cU20 (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (-1)
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => (1)

private def cU21 (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (161 + 144 * x + 42 * x ^ 2 + 4 * x ^ 3)
  | ⟨2, _⟩ => (504 + 438 * x + 126 * x ^ 2 + 12 * x ^ 3)
  | ⟨3, _⟩ => (343 + 294 * x + 84 * x ^ 2 + 8 * x ^ 3)

private def cU22 (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (3456 + 7488 * x + 6648 * x ^ 2 + 3096 * x ^ 3 + 798 * x ^ 4 + 108 * x ^ 5 + 6 * x ^ 6)
  | ⟨1, _⟩ => (19576 + 42048 * x + 37032 * x ^ 2 + 17136 * x ^ 3 + 4398 * x ^ 4 + 594 * x ^ 5 + 33 * x ^ 6)
  | ⟨2, _⟩ => (33696 + 71064 * x + 61740 * x ^ 2 + 28296 * x ^ 3 + 7218 * x ^ 4 + 972 * x ^ 5 + 54 * x ^ 6)
  | ⟨3, _⟩ => (17576 + 36504 * x + 31356 * x ^ 2 + 14256 * x ^ 3 + 3618 * x ^ 4 + 486 * x ^ 5 + 27 * x ^ 6)

private def cU23 (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (34560 + 157824 * x + 308400 * x ^ 2 + 339120 * x ^ 3 + 231900 * x ^ 4 + 102552 * x ^ 5 + 29400 * x ^ 6 + 5280 * x ^ 7 + 540 * x ^ 8 + 24 * x ^ 9)
  | ⟨1, _⟩ => (161560 + 726624 * x + 1397700 * x ^ 2 + 1515860 * x ^ 3 + 1025100 * x ^ 4 + 449508 * x ^ 5 + 128100 * x ^ 6 + 22920 * x ^ 7 + 2340 * x ^ 8 + 104 * x ^ 9)
  | ⟨2, _⟩ => (252000 + 1093800 * x + 2049300 * x ^ 2 + 2179740 * x ^ 3 + 1453200 * x ^ 4 + 630756 * x ^ 5 + 178500 * x ^ 6 + 31800 * x ^ 7 + 3240 * x ^ 8 + 144 * x ^ 9)
  | ⟨3, _⟩ => (125000 + 525000 * x + 960000 * x ^ 2 + 1003000 * x ^ 3 + 660000 * x ^ 4 + 283800 * x ^ 5 + 79800 * x ^ 6 + 14160 * x ^ 7 + 1440 * x ^ 8 + 64 * x ^ 9)

private def cU30 (x : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (2)
  | ⟨2, _⟩ => (-1)
  | ⟨3, _⟩ => (-2)
  | ⟨4, _⟩ => (1)

private def cU31 (x : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (-526 - 644 * x - 288 * x ^ 2 - 56 * x ^ 3 - 4 * x ^ 4)
  | ⟨2, _⟩ => (-673 - 728 * x - 300 * x ^ 2 - 56 * x ^ 3 - 4 * x ^ 4)
  | ⟨3, _⟩ => (2254 + 2660 * x + 1164 * x ^ 2 + 224 * x ^ 3 + 16 * x ^ 4)
  | ⟨4, _⟩ => (2401 + 2744 * x + 1176 * x ^ 2 + 224 * x ^ 3 + 16 * x ^ 4)

private def cU32 (x : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (81056 + 236448 * x + 299040 * x ^ 2 + 213552 * x ^ 3 + 94044 * x ^ 4 + 26136 * x ^ 5 + 4476 * x ^ 6 + 432 * x ^ 7 + 18 * x ^ 8)
  | ⟨2, _⟩ => (462320 + 1348416 * x + 1694832 * x ^ 2 + 1200240 * x ^ 3 + 524244 * x ^ 4 + 144720 * x ^ 5 + 24672 * x ^ 6 + 2376 * x ^ 7 + 99 * x ^ 8)
  | ⟨3, _⟩ => (838240 + 2377440 * x + 2920848 * x ^ 2 + 2031264 * x ^ 3 + 874944 * x ^ 4 + 239112 * x ^ 5 + 40500 * x ^ 6 + 3888 * x ^ 7 + 162 * x ^ 8)
  | ⟨4, _⟩ => (456976 + 1265472 * x + 1525056 * x ^ 2 + 1044576 * x ^ 3 + 444744 * x ^ 4 + 120528 * x ^ 5 + 20304 * x ^ 6 + 1944 * x ^ 7 + 81 * x ^ 8)

private def cU33 (x : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => (331776 + 2073600 * x + 5771520 * x ^ 2 + 9462720 * x ^ 3 + 10186272 * x ^ 4 + 7592400 * x ^ 5 + 4022760 * x ^ 6 + 1528560 * x ^ 7 + 413928 * x ^ 8 + 78000 * x ^ 9 + 9720 * x ^ 10 + 720 * x ^ 11 + 24 * x ^ 12)
  | ⟨1, _⟩ => (3010976 + 18450400 * x + 50657280 * x ^ 2 + 82156880 * x ^ 3 + 87618188 * x ^ 4 + 64778400 * x ^ 5 + 34084160 * x ^ 6 + 12876960 * x ^ 7 + 3471348 * x ^ 8 + 652000 * x ^ 9 + 81080 * x ^ 10 + 6000 * x ^ 11 + 200 * x ^ 12)
  | ⟨2, _⟩ => (9129200 + 56036800 * x + 152567760 * x ^ 2 + 244414160 * x ^ 3 + 257293916 * x ^ 4 + 187928400 * x ^ 5 + 97843160 * x ^ 6 + 36645360 * x ^ 7 + 9812268 * x ^ 8 + 1834000 * x ^ 9 + 227360 * x ^ 10 + 16800 * x ^ 11 + 560 * x ^ 12)
  | ⟨3, _⟩ => (12700000 + 74660000 * x + 196182000 * x ^ 2 + 305320000 * x ^ 3 + 313972000 * x ^ 4 + 225062400 * x ^ 5 + 115449760 * x ^ 6 + 42744960 * x ^ 7 + 11347248 * x ^ 8 + 2108000 * x ^ 9 + 260320 * x ^ 10 + 19200 * x ^ 11 + 640 * x ^ 12)
  | ⟨4, _⟩ => (6250000 + 35000000 * x + 88500000 * x ^ 2 + 133600000 * x ^ 3 + 134110000 * x ^ 4 + 94320000 * x ^ 5 + 47668000 * x ^ 6 + 17448000 * x ^ 7 + 4592400 * x ^ 8 + 848000 * x ^ 9 + 104320 * x ^ 10 + 7680 * x ^ 11 + 256 * x ^ 12)

private lemma u4_U00 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 0 0 = (cU00 x 0 + s * cU00 x 1) / (x + 4) := by
  dsimp [U]; rw [u4_S1_0 hx, u4_row0_eq]; congr 1; dsimp [cN1_0, cU00]; ring

private lemma u4_U01 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 0 1 = (cU01 x 0 + s * cU01 x 1) / ((x + 4) * (x + 3)) := by
  dsimp [U]; rw [u4_S1_1 hx, u4_row0_eq]; congr 1; dsimp [cN1_1, cU01]; ring

private lemma u4_U02 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 0 2 = (cU02 x 0 + s * cU02 x 1) / ((x + 4) * (x + 3) * (x + 2)) := by
  dsimp [U]; rw [u4_S1_2 hx, u4_row0_eq]; congr 1; dsimp [cN1_2, cU02]; ring

private lemma u4_U03 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 0 3 = (cU03 x 0 + s * cU03 x 1) / ((x + 4) * (x + 3) * (x + 2) * (x + 1)) := by
  dsimp [U]; rw [u4_S1_3 hx, u4_row0_eq]; congr 1; dsimp [cN1_3, cU03]; ring

private lemma u4_U10 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 1 0 = (cU10 x 0 + s * cU10 x 1 + s ^ 2 * cU10 x 2) / (x + 4) ^ 2 := by
  dsimp [U]; rw [u4_S2_0 hx, u4_S1_0 hx, u4_row1_eq (by positivity)]; congr 1
  have : (-(s + 1) * cN2_0 x + (s + 1) ^ 2 * cN1_0 x ^ 2) = (cN1_0 x ^ 2 - cN2_0 x) + s * (2 * cN1_0 x ^ 2 - cN2_0 x) + s ^ 2 * (cN1_0 x ^ 2) := by ring
  rw [this]; refine u4_s2_eq ?_ ?_ ?_
  · dsimp [cN1_0, cN2_0, cU10]; ring
  · dsimp [cN1_0, cN2_0, cU10]; ring
  · dsimp [cN1_0, cN2_0, cU10]; ring

private lemma u4_U11 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 1 1 = (cU11 x 0 + s * cU11 x 1 + s ^ 2 * cU11 x 2) / ((x + 4) * (x + 3)) ^ 2 := by
  dsimp [U]; rw [u4_S2_1 hx, u4_S1_1 hx, u4_row1_eq (by positivity)]; congr 1
  have : (-(s + 1) * cN2_1 x + (s + 1) ^ 2 * cN1_1 x ^ 2) = (cN1_1 x ^ 2 - cN2_1 x) + s * (2 * cN1_1 x ^ 2 - cN2_1 x) + s ^ 2 * (cN1_1 x ^ 2) := by ring
  rw [this]; refine u4_s2_eq ?_ ?_ ?_
  · dsimp [cN1_1, cN2_1, cU11]; ring
  · dsimp [cN1_1, cN2_1, cU11]; ring
  · dsimp [cN1_1, cN2_1, cU11]; ring

private lemma u4_U12 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 1 2 = (cU12 x 0 + s * cU12 x 1 + s ^ 2 * cU12 x 2) / ((x + 4) * (x + 3) * (x + 2)) ^ 2 := by
  dsimp [U]; rw [u4_S2_2 hx, u4_S1_2 hx, u4_row1_eq (by positivity)]; congr 1
  have : (-(s + 1) * cN2_2 x + (s + 1) ^ 2 * cN1_2 x ^ 2) = (cN1_2 x ^ 2 - cN2_2 x) + s * (2 * cN1_2 x ^ 2 - cN2_2 x) + s ^ 2 * (cN1_2 x ^ 2) := by ring
  rw [this]; refine u4_s2_eq ?_ ?_ ?_
  · dsimp [cN1_2, cN2_2, cU12]; ring
  · dsimp [cN1_2, cN2_2, cU12]; ring
  · dsimp [cN1_2, cN2_2, cU12]; ring

private lemma u4_U13 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 1 3 = (cU13 x 0 + s * cU13 x 1 + s ^ 2 * cU13 x 2) / ((x + 4) * (x + 3) * (x + 2) * (x + 1)) ^ 2 := by
  dsimp [U]; rw [u4_S2_3 hx, u4_S1_3 hx, u4_row1_eq (by positivity)]; congr 1
  have : (-(s + 1) * cN2_3 x + (s + 1) ^ 2 * cN1_3 x ^ 2) = (cN1_3 x ^ 2 - cN2_3 x) + s * (2 * cN1_3 x ^ 2 - cN2_3 x) + s ^ 2 * (cN1_3 x ^ 2) := by ring
  rw [this]; refine u4_s2_eq ?_ ?_ ?_
  · dsimp [cN1_3, cN2_3, cU13]; ring
  · dsimp [cN1_3, cN2_3, cU13]; ring
  · dsimp [cN1_3, cN2_3, cU13]; ring

private lemma u4_U20 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 2 0 = (cU20 x 0 + s * cU20 x 1 + s ^ 2 * cU20 x 2 + s ^ 3 * cU20 x 3) / (x + 4) ^ 3 := by
  dsimp [U]; rw [u4_S3_0 hx, u4_S2_0 hx, u4_S1_0 hx, u4_row2_eq (by positivity)]; congr 1
  have : (2 * (s + 1) * cN3_0 x - 3 * (s + 1) ^ 2 * cN1_0 x * cN2_0 x + (s + 1) ^ 3 * cN1_0 x ^ 3) = (2 * cN3_0 x - 3 * cN1_0 x * cN2_0 x + cN1_0 x ^ 3) + s * (2 * cN3_0 x - 6 * cN1_0 x * cN2_0 x + 3 * cN1_0 x ^ 3) + s ^ 2 * (-3 * cN1_0 x * cN2_0 x + 3 * cN1_0 x ^ 3) + s ^ 3 * (cN1_0 x ^ 3) := by ring
  rw [this]; refine u4_s3_eq ?_ ?_ ?_ ?_
  · dsimp [cN1_0, cN2_0, cN3_0, cU20]; ring
  · dsimp [cN1_0, cN2_0, cN3_0, cU20]; ring
  · dsimp [cN1_0, cN2_0, cN3_0, cU20]; ring
  · dsimp [cN1_0, cN2_0, cN3_0, cU20]; ring

private lemma u4_U21 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 2 1 = (cU21 x 0 + s * cU21 x 1 + s ^ 2 * cU21 x 2 + s ^ 3 * cU21 x 3) / ((x + 4) * (x + 3)) ^ 3 := by
  dsimp [U]; rw [u4_S3_1 hx, u4_S2_1 hx, u4_S1_1 hx, u4_row2_eq (by positivity)]; congr 1
  have : (2 * (s + 1) * cN3_1 x - 3 * (s + 1) ^ 2 * cN1_1 x * cN2_1 x + (s + 1) ^ 3 * cN1_1 x ^ 3) = (2 * cN3_1 x - 3 * cN1_1 x * cN2_1 x + cN1_1 x ^ 3) + s * (2 * cN3_1 x - 6 * cN1_1 x * cN2_1 x + 3 * cN1_1 x ^ 3) + s ^ 2 * (-3 * cN1_1 x * cN2_1 x + 3 * cN1_1 x ^ 3) + s ^ 3 * (cN1_1 x ^ 3) := by ring
  rw [this]; refine u4_s3_eq ?_ ?_ ?_ ?_
  · dsimp [cN1_1, cN2_1, cN3_1, cU21]; ring
  · dsimp [cN1_1, cN2_1, cN3_1, cU21]; ring
  · dsimp [cN1_1, cN2_1, cN3_1, cU21]; ring
  · dsimp [cN1_1, cN2_1, cN3_1, cU21]; ring

private lemma u4_U22 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 2 2 = (cU22 x 0 + s * cU22 x 1 + s ^ 2 * cU22 x 2 + s ^ 3 * cU22 x 3) / ((x + 4) * (x + 3) * (x + 2)) ^ 3 := by
  dsimp [U]; rw [u4_S3_2 hx, u4_S2_2 hx, u4_S1_2 hx, u4_row2_eq (by positivity)]; congr 1
  have : (2 * (s + 1) * cN3_2 x - 3 * (s + 1) ^ 2 * cN1_2 x * cN2_2 x + (s + 1) ^ 3 * cN1_2 x ^ 3) = (2 * cN3_2 x - 3 * cN1_2 x * cN2_2 x + cN1_2 x ^ 3) + s * (2 * cN3_2 x - 6 * cN1_2 x * cN2_2 x + 3 * cN1_2 x ^ 3) + s ^ 2 * (-3 * cN1_2 x * cN2_2 x + 3 * cN1_2 x ^ 3) + s ^ 3 * (cN1_2 x ^ 3) := by ring
  rw [this]; refine u4_s3_eq ?_ ?_ ?_ ?_
  · dsimp [cN1_2, cN2_2, cN3_2, cU22]; ring
  · dsimp [cN1_2, cN2_2, cN3_2, cU22]; ring
  · dsimp [cN1_2, cN2_2, cN3_2, cU22]; ring
  · dsimp [cN1_2, cN2_2, cN3_2, cU22]; ring

private lemma u4_U23 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 2 3 = (cU23 x 0 + s * cU23 x 1 + s ^ 2 * cU23 x 2 + s ^ 3 * cU23 x 3) / ((x + 4) * (x + 3) * (x + 2) * (x + 1)) ^ 3 := by
  dsimp [U]; rw [u4_S3_3 hx, u4_S2_3 hx, u4_S1_3 hx, u4_row2_eq (by positivity)]; congr 1
  have : (2 * (s + 1) * cN3_3 x - 3 * (s + 1) ^ 2 * cN1_3 x * cN2_3 x + (s + 1) ^ 3 * cN1_3 x ^ 3) = (2 * cN3_3 x - 3 * cN1_3 x * cN2_3 x + cN1_3 x ^ 3) + s * (2 * cN3_3 x - 6 * cN1_3 x * cN2_3 x + 3 * cN1_3 x ^ 3) + s ^ 2 * (-3 * cN1_3 x * cN2_3 x + 3 * cN1_3 x ^ 3) + s ^ 3 * (cN1_3 x ^ 3) := by ring
  rw [this]; refine u4_s3_eq ?_ ?_ ?_ ?_
  · dsimp [cN1_3, cN2_3, cN3_3, cU23]; ring
  · dsimp [cN1_3, cN2_3, cN3_3, cU23]; ring
  · dsimp [cN1_3, cN2_3, cN3_3, cU23]; ring
  · dsimp [cN1_3, cN2_3, cN3_3, cU23]; ring

private lemma u4_U30 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 3 0 = (cU30 x 0 + s * cU30 x 1 + s ^ 2 * cU30 x 2 + s ^ 3 * cU30 x 3 + s ^ 4 * cU30 x 4) / (x + 4) ^ 4 := by
  dsimp [U]; rw [u4_S4_0 hx, u4_S3_0 hx, u4_S2_0 hx, u4_S1_0 hx, u4_row3_eq (by positivity)]; congr 1
  have : (-6 * (s + 1) * cN4_0 x + 8 * (s + 1) ^ 2 * cN1_0 x * cN3_0 x + 3 * (s + 1) ^ 2 * cN2_0 x ^ 2 - 6 * (s + 1) ^ 3 * cN1_0 x ^ 2 * cN2_0 x + (s + 1) ^ 4 * cN1_0 x ^ 4) = (-6 * cN4_0 x + 8 * cN1_0 x * cN3_0 x + 3 * cN2_0 x ^ 2 - 6 * cN1_0 x ^ 2 * cN2_0 x + cN1_0 x ^ 4) + s * (-6 * cN4_0 x + 16 * cN1_0 x * cN3_0 x + 6 * cN2_0 x ^ 2 - 18 * cN1_0 x ^ 2 * cN2_0 x + 4 * cN1_0 x ^ 4) + s ^ 2 * (8 * cN1_0 x * cN3_0 x + 3 * cN2_0 x ^ 2 - 18 * cN1_0 x ^ 2 * cN2_0 x + 6 * cN1_0 x ^ 4) + s ^ 3 * (-6 * cN1_0 x ^ 2 * cN2_0 x + 4 * cN1_0 x ^ 4) + s ^ 4 * (cN1_0 x ^ 4) := by ring
  rw [this]; refine u4_s4_eq ?_ ?_ ?_ ?_ ?_
  · dsimp [cN1_0, cN2_0, cN3_0, cN4_0, cU30]; ring
  · dsimp [cN1_0, cN2_0, cN3_0, cN4_0, cU30]; ring
  · dsimp [cN1_0, cN2_0, cN3_0, cN4_0, cU30]; ring
  · dsimp [cN1_0, cN2_0, cN3_0, cN4_0, cU30]; ring
  · dsimp [cN1_0, cN2_0, cN3_0, cN4_0, cU30]; ring

private lemma u4_U31 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 3 1 = (cU31 x 0 + s * cU31 x 1 + s ^ 2 * cU31 x 2 + s ^ 3 * cU31 x 3 + s ^ 4 * cU31 x 4) / ((x + 4) * (x + 3)) ^ 4 := by
  dsimp [U]; rw [u4_S4_1 hx, u4_S3_1 hx, u4_S2_1 hx, u4_S1_1 hx, u4_row3_eq (by positivity)]; congr 1
  have : (-6 * (s + 1) * cN4_1 x + 8 * (s + 1) ^ 2 * cN1_1 x * cN3_1 x + 3 * (s + 1) ^ 2 * cN2_1 x ^ 2 - 6 * (s + 1) ^ 3 * cN1_1 x ^ 2 * cN2_1 x + (s + 1) ^ 4 * cN1_1 x ^ 4) = (-6 * cN4_1 x + 8 * cN1_1 x * cN3_1 x + 3 * cN2_1 x ^ 2 - 6 * cN1_1 x ^ 2 * cN2_1 x + cN1_1 x ^ 4) + s * (-6 * cN4_1 x + 16 * cN1_1 x * cN3_1 x + 6 * cN2_1 x ^ 2 - 18 * cN1_1 x ^ 2 * cN2_1 x + 4 * cN1_1 x ^ 4) + s ^ 2 * (8 * cN1_1 x * cN3_1 x + 3 * cN2_1 x ^ 2 - 18 * cN1_1 x ^ 2 * cN2_1 x + 6 * cN1_1 x ^ 4) + s ^ 3 * (-6 * cN1_1 x ^ 2 * cN2_1 x + 4 * cN1_1 x ^ 4) + s ^ 4 * (cN1_1 x ^ 4) := by ring
  rw [this]; refine u4_s4_eq ?_ ?_ ?_ ?_ ?_
  · dsimp [cN1_1, cN2_1, cN3_1, cN4_1, cU31]; ring
  · dsimp [cN1_1, cN2_1, cN3_1, cN4_1, cU31]; ring
  · dsimp [cN1_1, cN2_1, cN3_1, cN4_1, cU31]; ring
  · dsimp [cN1_1, cN2_1, cN3_1, cN4_1, cU31]; ring
  · dsimp [cN1_1, cN2_1, cN3_1, cN4_1, cU31]; ring

private lemma u4_U32 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 3 2 = (cU32 x 0 + s * cU32 x 1 + s ^ 2 * cU32 x 2 + s ^ 3 * cU32 x 3 + s ^ 4 * cU32 x 4) / ((x + 4) * (x + 3) * (x + 2)) ^ 4 := by
  dsimp [U]; rw [u4_S4_2 hx, u4_S3_2 hx, u4_S2_2 hx, u4_S1_2 hx, u4_row3_eq (by positivity)]; congr 1
  have : (-6 * (s + 1) * cN4_2 x + 8 * (s + 1) ^ 2 * cN1_2 x * cN3_2 x + 3 * (s + 1) ^ 2 * cN2_2 x ^ 2 - 6 * (s + 1) ^ 3 * cN1_2 x ^ 2 * cN2_2 x + (s + 1) ^ 4 * cN1_2 x ^ 4) = (-6 * cN4_2 x + 8 * cN1_2 x * cN3_2 x + 3 * cN2_2 x ^ 2 - 6 * cN1_2 x ^ 2 * cN2_2 x + cN1_2 x ^ 4) + s * (-6 * cN4_2 x + 16 * cN1_2 x * cN3_2 x + 6 * cN2_2 x ^ 2 - 18 * cN1_2 x ^ 2 * cN2_2 x + 4 * cN1_2 x ^ 4) + s ^ 2 * (8 * cN1_2 x * cN3_2 x + 3 * cN2_2 x ^ 2 - 18 * cN1_2 x ^ 2 * cN2_2 x + 6 * cN1_2 x ^ 4) + s ^ 3 * (-6 * cN1_2 x ^ 2 * cN2_2 x + 4 * cN1_2 x ^ 4) + s ^ 4 * (cN1_2 x ^ 4) := by ring
  rw [this]; refine u4_s4_eq ?_ ?_ ?_ ?_ ?_
  · dsimp [cN1_2, cN2_2, cN3_2, cN4_2, cU32]; ring
  · dsimp [cN1_2, cN2_2, cN3_2, cN4_2, cU32]; ring
  · dsimp [cN1_2, cN2_2, cN3_2, cN4_2, cU32]; ring
  · dsimp [cN1_2, cN2_2, cN3_2, cN4_2, cU32]; ring
  · dsimp [cN1_2, cN2_2, cN3_2, cN4_2, cU32]; ring

private lemma u4_U33 {s x : ℝ} (hx : 0 < x) : U (s + 1) x 3 3 = (cU33 x 0 + s * cU33 x 1 + s ^ 2 * cU33 x 2 + s ^ 3 * cU33 x 3 + s ^ 4 * cU33 x 4) / ((x + 4) * (x + 3) * (x + 2) * (x + 1)) ^ 4 := by
  dsimp [U]; rw [u4_S4_3 hx, u4_S3_3 hx, u4_S2_3 hx, u4_S1_3 hx, u4_row3_eq (by positivity)]; congr 1
  have : (-6 * (s + 1) * cN4_3 x + 8 * (s + 1) ^ 2 * cN1_3 x * cN3_3 x + 3 * (s + 1) ^ 2 * cN2_3 x ^ 2 - 6 * (s + 1) ^ 3 * cN1_3 x ^ 2 * cN2_3 x + (s + 1) ^ 4 * cN1_3 x ^ 4) = (-6 * cN4_3 x + 8 * cN1_3 x * cN3_3 x + 3 * cN2_3 x ^ 2 - 6 * cN1_3 x ^ 2 * cN2_3 x + cN1_3 x ^ 4) + s * (-6 * cN4_3 x + 16 * cN1_3 x * cN3_3 x + 6 * cN2_3 x ^ 2 - 18 * cN1_3 x ^ 2 * cN2_3 x + 4 * cN1_3 x ^ 4) + s ^ 2 * (8 * cN1_3 x * cN3_3 x + 3 * cN2_3 x ^ 2 - 18 * cN1_3 x ^ 2 * cN2_3 x + 6 * cN1_3 x ^ 4) + s ^ 3 * (-6 * cN1_3 x ^ 2 * cN2_3 x + 4 * cN1_3 x ^ 4) + s ^ 4 * (cN1_3 x ^ 4) := by ring
  rw [this]; refine u4_s4_eq ?_ ?_ ?_ ?_ ?_
  · dsimp [cN1_3, cN2_3, cN3_3, cN4_3, cU33]; ring
  · dsimp [cN1_3, cN2_3, cN3_3, cN4_3, cU33]; ring
  · dsimp [cN1_3, cN2_3, cN3_3, cN4_3, cU33]; ring
  · dsimp [cN1_3, cN2_3, cN3_3, cN4_3, cU33]; ring
  · dsimp [cN1_3, cN2_3, cN3_3, cN4_3, cU33]; ring

private def cA01 (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (6 + 2 * x)
  | ⟨1, _⟩ => (19 + 6 * x)
  | ⟨2, _⟩ => (20 + 6 * x)
  | ⟨3, _⟩ => (7 + 2 * x)

private def cA02 (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (108 + 126 * x + 48 * x ^ 2 + 6 * x ^ 3)
  | ⟨1, _⟩ => (346 + 394 * x + 147 * x ^ 2 + 18 * x ^ 3)
  | ⟨2, _⟩ => (368 + 410 * x + 150 * x ^ 2 + 18 * x ^ 3)
  | ⟨3, _⟩ => (130 + 142 * x + 51 * x ^ 2 + 6 * x ^ 3)

private def cA03 (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (420 + 1130 * x + 1152 * x ^ 2 + 562 * x ^ 3 + 132 * x ^ 4 + 12 * x ^ 5)
  | ⟨1, _⟩ => (1390 + 3630 * x + 3624 * x ^ 2 + 1738 * x ^ 3 + 402 * x ^ 4 + 36 * x ^ 5)
  | ⟨2, _⟩ => (1520 + 3870 * x + 3792 * x ^ 2 + 1790 * x ^ 3 + 408 * x ^ 4 + 36 * x ^ 5)
  | ⟨3, _⟩ => (550 + 1370 * x + 1320 * x ^ 2 + 614 * x ^ 3 + 138 * x ^ 4 + 12 * x ^ 5)

private def cA12 (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (148 + 158 * x + 54 * x ^ 2 + 6 * x ^ 3)
  | ⟨1, _⟩ => (478 + 494 * x + 165 * x ^ 2 + 18 * x ^ 3)
  | ⟨2, _⟩ => (512 + 514 * x + 168 * x ^ 2 + 18 * x ^ 3)
  | ⟨3, _⟩ => (182 + 178 * x + 57 * x ^ 2 + 6 * x ^ 3)

private def cA13 (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (780 + 2010 * x + 1938 * x ^ 2 + 884 * x ^ 3 + 192 * x ^ 4 + 16 * x ^ 5)
  | ⟨1, _⟩ => (2610 + 6490 * x + 6106 * x ^ 2 + 2732 * x ^ 3 + 584 * x ^ 4 + 48 * x ^ 5)
  | ⟨2, _⟩ => (2880 + 6950 * x + 6398 * x ^ 2 + 2812 * x ^ 3 + 592 * x ^ 4 + 48 * x ^ 5)
  | ⟨3, _⟩ => (1050 + 2470 * x + 2230 * x ^ 2 + 964 * x ^ 3 + 200 * x ^ 4 + 16 * x ^ 5)

private def cA23 (x : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => (920 + 2180 * x + 1902 * x ^ 2 + 786 * x ^ 3 + 156 * x ^ 4 + 12 * x ^ 5)
  | ⟨1, _⟩ => (3140 + 7080 * x + 5994 * x ^ 2 + 2426 * x ^ 3 + 474 * x ^ 4 + 36 * x ^ 5)
  | ⟨2, _⟩ => (3520 + 7620 * x + 6282 * x ^ 2 + 2494 * x ^ 3 + 480 * x ^ 4 + 36 * x ^ 5)
  | ⟨3, _⟩ => (1300 + 2720 * x + 2190 * x ^ 2 + 854 * x ^ 3 + 162 * x ^ 4 + 12 * x ^ 5)

private def cB01 (x : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => (-110 - 108 * x - 36 * x ^ 2 - 4 * x ^ 3)
  | ⟨3, _⟩ => (-467 - 462 * x - 150 * x ^ 2 - 16 * x ^ 3)
  | ⟨4, _⟩ => (-590 - 540 * x - 162 * x ^ 2 - 16 * x ^ 3)
  | ⟨5, _⟩ => (124 + 168 * x + 66 * x ^ 2 + 8 * x ^ 3)
  | ⟨6, _⟩ => (700 + 648 * x + 198 * x ^ 2 + 20 * x ^ 3)
  | ⟨7, _⟩ => (343 + 294 * x + 84 * x ^ 2 + 8 * x ^ 3)

private def cB02 (x : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (-10368 - 28512 * x - 33264 * x ^ 2 - 21336 * x ^ 3 - 8124 * x ^ 4 - 1836 * x ^ 5 - 228 * x ^ 6 - 12 * x ^ 7)
  | ⟨2, _⟩ => (-73808 - 200192 * x - 230520 * x ^ 2 - 145944 * x ^ 3 - 54846 * x ^ 4 - 12234 * x ^ 5 - 1500 * x ^ 6 - 78 * x ^ 7)
  | ⟨3, _⟩ => (-176936 - 471656 * x - 532128 * x ^ 2 - 329640 * x ^ 3 - 121182 * x ^ 4 - 26454 * x ^ 5 - 3177 * x ^ 6 - 162 * x ^ 7)
  | ⟨4, _⟩ => (-137936 - 345968 * x - 367404 * x ^ 2 - 214416 * x ^ 3 - 74340 * x ^ 4 - 15324 * x ^ 5 - 1740 * x ^ 6 - 84 * x ^ 7)
  | ⟨5, _⟩ => (99424 + 282496 * x + 335604 * x ^ 2 + 216984 * x ^ 3 + 82704 * x ^ 4 + 18624 * x ^ 5 + 2298 * x ^ 6 + 120 * x ^ 7)
  | ⟨6, _⟩ => (211744 + 546160 * x + 597924 * x ^ 2 + 360360 * x ^ 3 + 129186 * x ^ 4 + 27558 * x ^ 5 + 3240 * x ^ 6 + 162 * x ^ 7)
  | ⟨7, _⟩ => (87880 + 217672 * x + 229788 * x ^ 2 + 133992 * x ^ 3 + 46602 * x ^ 4 + 9666 * x ^ 5 + 1107 * x ^ 6 + 54 * x ^ 7)

private def cB03 (x : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (-186624 - 1135296 * x - 3055968 * x ^ 2 - 4806000 * x ^ 3 - 4910040 * x ^ 4 - 3425256 * x ^ 5 - 1666872 * x ^ 6 - 566568 * x ^ 7 - 131976 * x ^ 8 - 20088 * x ^ 9 - 1800 * x ^ 10 - 72 * x ^ 11)
  | ⟨2, _⟩ => (-1185584 - 7052880 * x - 18626856 * x ^ 2 - 28775932 * x ^ 3 - 28897020 * x ^ 4 - 19826016 * x ^ 5 - 9495612 * x ^ 6 - 3179148 * x ^ 7 - 730116 * x ^ 8 - 109672 * x ^ 9 - 9708 * x ^ 10 - 384 * x ^ 11)
  | ⟨3, _⟩ => (-2609336 - 15308088 * x - 39557820 * x ^ 2 - 59614072 * x ^ 3 - 58366920 * x ^ 4 - 39069840 * x ^ 5 - 18279360 * x ^ 6 - 5987040 * x ^ 7 - 1347120 * x ^ 8 - 198544 * x ^ 9 - 17268 * x ^ 10 - 672 * x ^ 11)
  | ⟨4, _⟩ => (-1986416 - 10747920 * x - 25651044 * x ^ 2 - 35802208 * x ^ 3 - 32568960 * x ^ 4 - 20319120 * x ^ 5 - 8885280 * x ^ 6 - 2726640 * x ^ 7 - 576000 * x ^ 8 - 79840 * x ^ 9 - 6540 * x ^ 10 - 240 * x ^ 11)
  | ⟨5, _⟩ => (1420960 + 9168384 * x + 25378788 * x ^ 2 + 40292072 * x ^ 3 + 41100960 * x ^ 4 + 28444296 * x ^ 5 + 13682832 * x ^ 6 + 4588848 * x ^ 7 + 1053936 * x ^ 8 + 158168 * x ^ 9 + 13980 * x ^ 10 + 552 * x ^ 11)
  | ⟨6, _⟩ => (3172000 + 17800800 * x + 44277900 * x ^ 2 + 64578140 * x ^ 3 + 61465980 * x ^ 4 + 40145136 * x ^ 5 + 18380892 * x ^ 6 + 5905788 * x ^ 7 + 1306116 * x ^ 8 + 189512 * x ^ 9 + 16248 * x ^ 10 + 624 * x ^ 11)
  | ⟨7, _⟩ => (1375000 + 7275000 * x + 17235000 * x ^ 2 + 24128000 * x ^ 3 + 22176000 * x ^ 4 + 14050800 * x ^ 5 + 6263400 * x ^ 6 + 1964760 * x ^ 7 + 425160 * x ^ 8 + 60464 * x ^ 9 + 5088 * x ^ 10 + 192 * x ^ 11)

private def cB12 (x : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (302976 + 1002144 * x + 1456272 * x ^ 2 + 1219848 * x ^ 3 + 648948 * x ^ 4 + 227340 * x ^ 5 + 52440 * x ^ 6 + 7680 * x ^ 7 + 648 * x ^ 8 + 24 * x ^ 9)
  | ⟨2, _⟩ => (3191312 + 10381920 * x + 14860728 * x ^ 2 + 12276040 * x ^ 3 + 6447318 * x ^ 4 + 2232258 * x ^ 5 + 509526 * x ^ 6 + 73944 * x ^ 7 + 6192 * x ^ 8 + 228 * x ^ 9)
  | ⟨3, _⟩ => (13458632 + 43196424 * x + 60960600 * x ^ 2 + 49646080 * x ^ 3 + 25717014 * x ^ 4 + 8789550 * x ^ 5 + 1982733 * x ^ 6 + 284754 * x ^ 7 + 23634 * x ^ 8 + 864 * x ^ 9)
  | ⟨4, _⟩ => (29564048 + 93349104 * x + 129573588 * x ^ 2 + 103831816 * x ^ 3 + 52965948 * x ^ 4 + 17846220 * x ^ 5 + 3973752 * x ^ 6 + 564120 * x ^ 7 + 46350 * x ^ 8 + 1680 * x ^ 9)
  | ⟨5, _⟩ => (36031136 + 111314112 * x + 151390596 * x ^ 2 + 119045728 * x ^ 3 + 59683560 * x ^ 4 + 19794864 * x ^ 5 + 4345314 * x ^ 6 + 609060 * x ^ 7 + 49482 * x ^ 8 + 1776 * x ^ 9)
  | ⟨6, _⟩ => (23065952 + 69469872 * x + 92336820 * x ^ 2 + 71119216 * x ^ 3 + 34994430 * x ^ 4 + 11412018 * x ^ 5 + 2467314 * x ^ 6 + 341136 * x ^ 7 + 27378 * x ^ 8 + 972 * x ^ 9)
  | ⟨7, _⟩ => (6028568 + 17688216 * x + 22963668 * x ^ 2 + 17315416 * x ^ 3 + 8358174 * x ^ 4 + 2678742 * x ^ 5 + 570105 * x ^ 6 + 77706 * x ^ 7 + 6156 * x ^ 8 + 216 * x ^ 9)

private def cB13 (x : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => (7481088 + 49528128 * x + 147432096 * x ^ 2 + 261409680 * x ^ 3 + 308274408 * x ^ 4 + 255581496 * x ^ 5 + 153422424 * x ^ 6 + 67587744 * x ^ 7 + 21872808 * x ^ 8 + 5140584 * x ^ 9 + 853560 * x ^ 10 + 94896 * x ^ 11 + 6336 * x ^ 12 + 192 * x ^ 13)
  | ⟨2, _⟩ => (72371760 + 470655952 * x + 1379761704 * x ^ 2 + 2411912100 * x ^ 3 + 2805782176 * x ^ 4 + 2295796452 * x ^ 5 + 1360890180 * x ^ 6 + 592419736 * x ^ 7 + 189604044 * x ^ 8 + 44110704 * x ^ 9 + 7257848 * x ^ 10 + 800496 * x ^ 11 + 53088 * x ^ 12 + 1600 * x ^ 13)
  | ⟨3, _⟩ => (285658296 + 1837238296 * x + 5313977772 * x ^ 2 + 9155727240 * x ^ 3 + 10496131696 * x ^ 4 + 8466456000 * x ^ 5 + 4950689664 * x ^ 6 + 2127689248 * x ^ 7 + 672936972 * x ^ 8 + 154868976 * x ^ 9 + 25234328 * x ^ 10 + 2759280 * x ^ 11 + 181632 * x ^ 12 + 5440 * x ^ 13)
  | ⟨4, _⟩ => (604583664 + 3825522448 * x + 10867505916 * x ^ 2 + 18388334760 * x ^ 3 + 20716090216 * x ^ 4 + 16438154352 * x ^ 5 + 9466662192 * x ^ 6 + 4011849184 * x ^ 7 + 1252679532 * x ^ 8 + 284953632 * x ^ 9 + 45946280 * x ^ 10 + 4977360 * x ^ 11 + 324960 * x ^ 12 + 9664 * x ^ 13)
  | ⟨5, _⟩ => (732899040 + 4510538176 * x + 12491004852 * x ^ 2 + 20652454800 * x ^ 3 + 22786586008 * x ^ 4 + 17744369232 * x ^ 5 + 10047152592 * x ^ 6 + 4193227888 * x ^ 7 + 1291366524 * x ^ 8 + 290120808 * x ^ 9 + 46258640 * x ^ 10 + 4961184 * x ^ 11 + 321024 * x ^ 12 + 9472 * x ^ 13)
  | ⟨6, _⟩ => (477708000 + 2837351200 * x + 7621187100 * x ^ 2 + 12271711860 * x ^ 3 + 13230163720 * x ^ 4 + 10094606124 * x ^ 5 + 5613160908 * x ^ 6 + 2305093000 * x ^ 7 + 699658968 * x ^ 8 + 155146608 * x ^ 9 + 24447872 * x ^ 10 + 2594304 * x ^ 11 + 166272 * x ^ 12 + 4864 * x ^ 13)
  | ⟨7, _⟩ => (128625000 + 736225000 * x + 1916040000 * x ^ 2 + 3002367000 * x ^ 3 + 3161044000 * x ^ 4 + 2362150200 * x ^ 5 + 1289448600 * x ^ 6 + 520857040 * x ^ 7 + 155766240 * x ^ 8 + 34080576 * x ^ 9 + 5305472 * x ^ 10 + 556800 * x ^ 11 + 35328 * x ^ 12 + 1024 * x ^ 13)

private def cB23 (x : ℝ) : Fin 8 → ℝ
  | ⟨0, _⟩ => (47775744 + 350355456 * x + 1172496384 * x ^ 2 + 2376953856 * x ^ 3 + 3267111168 * x ^ 4 + 3227980032 * x ^ 5 + 2370526848 * x ^ 6 + 1318770432 * x ^ 7 + 560844432 * x ^ 8 + 182483568 * x ^ 9 + 45091152 * x ^ 10 + 8315568 * x ^ 11 + 1108656 * x ^ 12 + 100944 * x ^ 13 + 5616 * x ^ 14 + 144 * x ^ 15)
  | ⟨1, _⟩ => (587478528 + 4242254976 * x + 14021068224 * x ^ 2 + 28111856256 * x ^ 3 + 38242869120 * x ^ 4 + 37414261392 * x ^ 5 + 27217334904 * x ^ 6 + 15005573256 * x ^ 7 + 6327419904 * x ^ 8 + 2042491968 * x ^ 9 + 501028104 * x ^ 10 + 91791600 * x ^ 11 + 12166656 * x ^ 12 + 1102176 * x ^ 13 + 61056 * x ^ 14 + 1560 * x ^ 15)
  | ⟨2, _⟩ => (3024988288 + 21619809600 * x + 70644859680 * x ^ 2 + 139959777440 * x ^ 3 + 188122287504 * x ^ 4 + 181888177776 * x ^ 5 + 130824800016 * x ^ 6 + 71357774304 * x ^ 7 + 29790073476 * x ^ 8 + 9528012524 * x ^ 9 + 2317710360 * x ^ 10 + 421426692 * x ^ 11 + 55485816 * x ^ 12 + 4997136 * x ^ 13 + 275436 * x ^ 14 + 7008 * x ^ 15)
  | ⟨3, _⟩ => (8575227328 + 60611141760 * x + 195412188000 * x ^ 2 + 381648482720 * x ^ 3 + 505681570944 * x ^ 4 + 482189877072 * x ^ 5 + 342294666120 * x ^ 6 + 184429859160 * x ^ 7 + 76129902648 * x ^ 8 + 24099290432 * x ^ 9 + 5807681520 * x ^ 10 + 1047184512 * x ^ 11 + 136850196 * x ^ 12 + 12244440 * x ^ 13 + 671076 * x ^ 14 + 16992 * x ^ 15)
  | ⟨4, _⟩ => (14704077184 + 101986854144 * x + 322534935936 * x ^ 2 + 618263895104 * x ^ 3 + 804872281776 * x ^ 4 + 755004994320 * x ^ 5 + 527939049552 * x ^ 6 + 280564621728 * x ^ 7 + 114372421056 * x ^ 8 + 35797615808 * x ^ 9 + 8539385136 * x ^ 10 + 1525745520 * x ^ 11 + 197775804 * x ^ 12 + 17568888 * x ^ 13 + 956844 * x ^ 14 + 24096 * x ^ 15)
  | ⟨5, _⟩ => (15328687360 + 103300779264 * x + 318299443776 * x ^ 2 + 596040361664 * x ^ 3 + 759829404144 * x ^ 4 + 699466378560 * x ^ 5 + 480917720376 * x ^ 6 + 251734796664 * x ^ 7 + 101234920824 * x ^ 8 + 31301801768 * x ^ 9 + 7385790600 * x ^ 10 + 1306791384 * x ^ 11 + 167921604 * x ^ 12 + 14801496 * x ^ 13 + 800604 * x ^ 14 + 20040 * x ^ 15)
  | ⟨6, _⟩ => (8911552000 + 57987556800 * x + 173337468000 * x ^ 2 + 316116542240 * x ^ 3 + 393744245760 * x ^ 4 + 355126101696 * x ^ 5 + 239783277984 * x ^ 6 + 123508339776 * x ^ 7 + 48960430092 * x ^ 8 + 14945422052 * x ^ 9 + 3486130632 * x ^ 10 + 610491420 * x ^ 11 + 77726844 * x ^ 12 + 6794856 * x ^ 13 + 364824 * x ^ 14 + 9072 * x ^ 15)
  | ⟨7, _⟩ => (2197000000 + 13790400000 * x + 39957060000 * x ^ 2 + 70916468000 * x ^ 3 + 86252082000 * x ^ 4 + 76176736800 * x ^ 5 + 50487933000 * x ^ 6 + 25579277160 * x ^ 7 + 9991525680 * x ^ 8 + 3009949784 * x ^ 9 + 693817056 * x ^ 10 + 120211704 * x ^ 11 + 15158664 * x ^ 12 + 1313712 * x ^ 13 + 69984 * x ^ 14 + 1728 * x ^ 15)

private lemma u4_A01 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 0 0 * U (s + 1) x 1 1 - U (s + 1) x 0 1 * U (s + 1) x 1 0 =
    (cA01 x 0 + s * cA01 x 1 + s ^ 2 * cA01 x 2 + s ^ 3 * cA01 x 3) / ((x + 4) ^ 2 * (x + 3) ^ 2) := by
  rw [u4_U00 hx, u4_U11 hx, u4_U01 hx, u4_U10 hx]
  refine frac_sub_frac_eq (m1 := (x + 3)) (m2 := (x + 4)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear1_eq ?_ ?_ ?_ ?_
  · dsimp [cU00, cU11, cU01, cU10, cA01]; ring
  · dsimp [cU00, cU11, cU01, cU10, cA01]; ring
  · dsimp [cU00, cU11, cU01, cU10, cA01]; ring
  · dsimp [cU00, cU11, cU01, cU10, cA01]; ring

private lemma u4_A02 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 0 0 * U (s + 1) x 1 2 - U (s + 1) x 0 2 * U (s + 1) x 1 0 =
    (cA02 x 0 + s * cA02 x 1 + s ^ 2 * cA02 x 2 + s ^ 3 * cA02 x 3) / ((x + 4) ^ 2 * (x + 3) ^ 2 * (x + 2) ^ 2) := by
  rw [u4_U00 hx, u4_U12 hx, u4_U02 hx, u4_U10 hx]
  refine frac_sub_frac_eq (m1 := (x + 3) * (x + 2)) (m2 := (x + 4)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear1_eq ?_ ?_ ?_ ?_
  · dsimp [cU00, cU12, cU02, cU10, cA02]; ring
  · dsimp [cU00, cU12, cU02, cU10, cA02]; ring
  · dsimp [cU00, cU12, cU02, cU10, cA02]; ring
  · dsimp [cU00, cU12, cU02, cU10, cA02]; ring

private lemma u4_A03 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 0 0 * U (s + 1) x 1 3 - U (s + 1) x 0 3 * U (s + 1) x 1 0 =
    (cA03 x 0 + s * cA03 x 1 + s ^ 2 * cA03 x 2 + s ^ 3 * cA03 x 3) / ((x + 4) ^ 2 * (x + 3) ^ 2 * (x + 2) ^ 2 * (x + 1) ^ 2) := by
  rw [u4_U00 hx, u4_U13 hx, u4_U03 hx, u4_U10 hx]
  refine frac_sub_frac_eq (m1 := (x + 3) * (x + 2) * (x + 1)) (m2 := (x + 4)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear1_eq ?_ ?_ ?_ ?_
  · dsimp [cU00, cU13, cU03, cU10, cA03]; ring
  · dsimp [cU00, cU13, cU03, cU10, cA03]; ring
  · dsimp [cU00, cU13, cU03, cU10, cA03]; ring
  · dsimp [cU00, cU13, cU03, cU10, cA03]; ring

private lemma u4_A12 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 0 1 * U (s + 1) x 1 2 - U (s + 1) x 0 2 * U (s + 1) x 1 1 =
    (cA12 x 0 + s * cA12 x 1 + s ^ 2 * cA12 x 2 + s ^ 3 * cA12 x 3) / ((x + 4) ^ 2 * (x + 3) ^ 2 * (x + 2) ^ 2) := by
  rw [u4_U01 hx, u4_U12 hx, u4_U02 hx, u4_U11 hx]
  refine frac_sub_frac_eq (m1 := (x + 2)) (m2 := (x + 4) * (x + 3)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear1_eq ?_ ?_ ?_ ?_
  · dsimp [cU01, cU12, cU02, cU11, cA12]; ring
  · dsimp [cU01, cU12, cU02, cU11, cA12]; ring
  · dsimp [cU01, cU12, cU02, cU11, cA12]; ring
  · dsimp [cU01, cU12, cU02, cU11, cA12]; ring

private lemma u4_A13 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 0 1 * U (s + 1) x 1 3 - U (s + 1) x 0 3 * U (s + 1) x 1 1 =
    (cA13 x 0 + s * cA13 x 1 + s ^ 2 * cA13 x 2 + s ^ 3 * cA13 x 3) / ((x + 4) ^ 2 * (x + 3) ^ 2 * (x + 2) ^ 2 * (x + 1) ^ 2) := by
  rw [u4_U01 hx, u4_U13 hx, u4_U03 hx, u4_U11 hx]
  refine frac_sub_frac_eq (m1 := (x + 2) * (x + 1)) (m2 := (x + 4) * (x + 3)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear1_eq ?_ ?_ ?_ ?_
  · dsimp [cU01, cU13, cU03, cU11, cA13]; ring
  · dsimp [cU01, cU13, cU03, cU11, cA13]; ring
  · dsimp [cU01, cU13, cU03, cU11, cA13]; ring
  · dsimp [cU01, cU13, cU03, cU11, cA13]; ring

private lemma u4_A23 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 0 2 * U (s + 1) x 1 3 - U (s + 1) x 0 3 * U (s + 1) x 1 2 =
    (cA23 x 0 + s * cA23 x 1 + s ^ 2 * cA23 x 2 + s ^ 3 * cA23 x 3) / ((x + 4) ^ 2 * (x + 3) ^ 2 * (x + 2) ^ 2 * (x + 1) ^ 2) := by
  rw [u4_U02 hx, u4_U13 hx, u4_U03 hx, u4_U12 hx]
  refine frac_sub_frac_eq (m1 := (x + 1)) (m2 := (x + 4) * (x + 3) * (x + 2)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear1_eq ?_ ?_ ?_ ?_
  · dsimp [cU02, cU13, cU03, cU12, cA23]; ring
  · dsimp [cU02, cU13, cU03, cU12, cA23]; ring
  · dsimp [cU02, cU13, cU03, cU12, cA23]; ring
  · dsimp [cU02, cU13, cU03, cU12, cA23]; ring

private lemma u4_B01 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 2 0 * U (s + 1) x 3 1 - U (s + 1) x 2 1 * U (s + 1) x 3 0 =
    (cB01 x 0 + s * cB01 x 1 + s ^ 2 * cB01 x 2 + s ^ 3 * cB01 x 3 + s ^ 4 * cB01 x 4 + s ^ 5 * cB01 x 5 + s ^ 6 * cB01 x 6 + s ^ 7 * cB01 x 7) / ((x + 4) ^ 6 * (x + 3) ^ 4) := by
  rw [u4_U20 hx, u4_U31 hx, u4_U21 hx, u4_U30 hx]
  refine frac_sub_frac_eq (m1 := (x + 3)) (m2 := (x + 4)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear4_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp [cU20, cU31, cU21, cU30, cB01]; ring
  · dsimp [cU20, cU31, cU21, cU30, cB01]; ring
  · dsimp [cU20, cU31, cU21, cU30, cB01]; ring
  · dsimp [cU20, cU31, cU21, cU30, cB01]; ring
  · dsimp [cU20, cU31, cU21, cU30, cB01]; ring
  · dsimp [cU20, cU31, cU21, cU30, cB01]; ring
  · dsimp [cU20, cU31, cU21, cU30, cB01]; ring
  · dsimp [cU20, cU31, cU21, cU30, cB01]; ring

private lemma u4_B02 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 2 0 * U (s + 1) x 3 2 - U (s + 1) x 2 2 * U (s + 1) x 3 0 =
    (cB02 x 0 + s * cB02 x 1 + s ^ 2 * cB02 x 2 + s ^ 3 * cB02 x 3 + s ^ 4 * cB02 x 4 + s ^ 5 * cB02 x 5 + s ^ 6 * cB02 x 6 + s ^ 7 * cB02 x 7) / ((x + 4) ^ 6 * (x + 3) ^ 4 * (x + 2) ^ 4) := by
  rw [u4_U20 hx, u4_U32 hx, u4_U22 hx, u4_U30 hx]
  refine frac_sub_frac_eq (m1 := (x + 3) * (x + 2)) (m2 := (x + 4)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear4_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp [cU20, cU32, cU22, cU30, cB02]; ring
  · dsimp [cU20, cU32, cU22, cU30, cB02]; ring
  · dsimp [cU20, cU32, cU22, cU30, cB02]; ring
  · dsimp [cU20, cU32, cU22, cU30, cB02]; ring
  · dsimp [cU20, cU32, cU22, cU30, cB02]; ring
  · dsimp [cU20, cU32, cU22, cU30, cB02]; ring
  · dsimp [cU20, cU32, cU22, cU30, cB02]; ring
  · dsimp [cU20, cU32, cU22, cU30, cB02]; ring

private lemma u4_B03 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 2 0 * U (s + 1) x 3 3 - U (s + 1) x 2 3 * U (s + 1) x 3 0 =
    (cB03 x 0 + s * cB03 x 1 + s ^ 2 * cB03 x 2 + s ^ 3 * cB03 x 3 + s ^ 4 * cB03 x 4 + s ^ 5 * cB03 x 5 + s ^ 6 * cB03 x 6 + s ^ 7 * cB03 x 7) / ((x + 4) ^ 6 * (x + 3) ^ 4 * (x + 2) ^ 4 * (x + 1) ^ 4) := by
  rw [u4_U20 hx, u4_U33 hx, u4_U23 hx, u4_U30 hx]
  refine frac_sub_frac_eq (m1 := (x + 3) * (x + 2) * (x + 1)) (m2 := (x + 4)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear4_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp [cU20, cU33, cU23, cU30, cB03]; ring
  · dsimp [cU20, cU33, cU23, cU30, cB03]; ring
  · dsimp [cU20, cU33, cU23, cU30, cB03]; ring
  · dsimp [cU20, cU33, cU23, cU30, cB03]; ring
  · dsimp [cU20, cU33, cU23, cU30, cB03]; ring
  · dsimp [cU20, cU33, cU23, cU30, cB03]; ring
  · dsimp [cU20, cU33, cU23, cU30, cB03]; ring
  · dsimp [cU20, cU33, cU23, cU30, cB03]; ring

private lemma u4_B12 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 2 1 * U (s + 1) x 3 2 - U (s + 1) x 2 2 * U (s + 1) x 3 1 =
    (cB12 x 0 + s * cB12 x 1 + s ^ 2 * cB12 x 2 + s ^ 3 * cB12 x 3 + s ^ 4 * cB12 x 4 + s ^ 5 * cB12 x 5 + s ^ 6 * cB12 x 6 + s ^ 7 * cB12 x 7) / ((x + 4) ^ 6 * (x + 3) ^ 6 * (x + 2) ^ 4) := by
  rw [u4_U21 hx, u4_U32 hx, u4_U22 hx, u4_U31 hx]
  refine frac_sub_frac_eq (m1 := (x + 2)) (m2 := (x + 4) * (x + 3)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear4_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp [cU21, cU32, cU22, cU31, cB12]; ring
  · dsimp [cU21, cU32, cU22, cU31, cB12]; ring
  · dsimp [cU21, cU32, cU22, cU31, cB12]; ring
  · dsimp [cU21, cU32, cU22, cU31, cB12]; ring
  · dsimp [cU21, cU32, cU22, cU31, cB12]; ring
  · dsimp [cU21, cU32, cU22, cU31, cB12]; ring
  · dsimp [cU21, cU32, cU22, cU31, cB12]; ring
  · dsimp [cU21, cU32, cU22, cU31, cB12]; ring

private lemma u4_B13 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 2 1 * U (s + 1) x 3 3 - U (s + 1) x 2 3 * U (s + 1) x 3 1 =
    (cB13 x 0 + s * cB13 x 1 + s ^ 2 * cB13 x 2 + s ^ 3 * cB13 x 3 + s ^ 4 * cB13 x 4 + s ^ 5 * cB13 x 5 + s ^ 6 * cB13 x 6 + s ^ 7 * cB13 x 7) / ((x + 4) ^ 6 * (x + 3) ^ 6 * (x + 2) ^ 4 * (x + 1) ^ 4) := by
  rw [u4_U21 hx, u4_U33 hx, u4_U23 hx, u4_U31 hx]
  refine frac_sub_frac_eq (m1 := (x + 2) * (x + 1)) (m2 := (x + 4) * (x + 3)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear4_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp [cU21, cU33, cU23, cU31, cB13]; ring
  · dsimp [cU21, cU33, cU23, cU31, cB13]; ring
  · dsimp [cU21, cU33, cU23, cU31, cB13]; ring
  · dsimp [cU21, cU33, cU23, cU31, cB13]; ring
  · dsimp [cU21, cU33, cU23, cU31, cB13]; ring
  · dsimp [cU21, cU33, cU23, cU31, cB13]; ring
  · dsimp [cU21, cU33, cU23, cU31, cB13]; ring
  · dsimp [cU21, cU33, cU23, cU31, cB13]; ring

private lemma u4_B23 {s x : ℝ} (hx : 0 < x) :
    U (s + 1) x 2 2 * U (s + 1) x 3 3 - U (s + 1) x 2 3 * U (s + 1) x 3 2 =
    (cB23 x 0 + s * cB23 x 1 + s ^ 2 * cB23 x 2 + s ^ 3 * cB23 x 3 + s ^ 4 * cB23 x 4 + s ^ 5 * cB23 x 5 + s ^ 6 * cB23 x 6 + s ^ 7 * cB23 x 7) / ((x + 4) ^ 6 * (x + 3) ^ 6 * (x + 2) ^ 6 * (x + 1) ^ 4) := by
  rw [u4_U22 hx, u4_U33 hx, u4_U23 hx, u4_U32 hx]
  refine frac_sub_frac_eq (m1 := (x + 1)) (m2 := (x + 4) * (x + 3) * (x + 2)) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by ring) (by ring) ?_
  refine u4_bilinear4_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp [cU22, cU33, cU23, cU32, cB23]; ring
  · dsimp [cU22, cU33, cU23, cU32, cB23]; ring
  · dsimp [cU22, cU33, cU23, cU32, cB23]; ring
  · dsimp [cU22, cU33, cU23, cU32, cB23]; ring
  · dsimp [cU22, cU33, cU23, cU32, cB23]; ring
  · dsimp [cU22, cU33, cU23, cU32, cB23]; ring
  · dsimp [cU22, cU33, cU23, cU32, cB23]; ring
  · dsimp [cU22, cU33, cU23, cU32, cB23]; ring

private def cQ5 (x : ℝ) : Fin 7 → ℝ
  | ⟨0, _⟩ => (124416 + 746496 * x + 1969920 * x ^ 2 + 3011328 * x ^ 3 + 2954592 * x ^ 4 + 1945728 * x ^ 5 + 871776 * x ^ 6 + 262656 * x ^ 7 + 50976 * x ^ 8 + 5760 * x ^ 9 + 288 * x ^ 10)
  | ⟨1, _⟩ => (1054464 + 6118320 * x + 15681816 * x ^ 2 + 23287440 * x ^ 3 + 22161912 * x ^ 4 + 14126040 * x ^ 5 + 6112704 * x ^ 6 + 1775208 * x ^ 7 + 331536 * x ^ 8 + 36000 * x ^ 9 + 1728 * x ^ 10)
  | ⟨2, _⟩ => (3711632 + 21121936 * x + 52707552 * x ^ 2 + 75842324 * x ^ 3 + 69725740 * x ^ 4 + 42851264 * x ^ 5 + 17856788 * x ^ 6 + 4990188 * x ^ 7 + 896400 * x ^ 8 + 93600 * x ^ 9 + 4320 * x ^ 10)
  | ⟨3, _⟩ => (7240240 + 40013212 * x + 96324094 * x ^ 2 + 133290698 * x ^ 3 + 117696188 * x ^ 4 + 69455758 * x ^ 5 + 27800190 * x ^ 6 + 7466196 * x ^ 7 + 1289760 * x ^ 8 + 129600 * x ^ 9 + 5760 * x ^ 10)
  | ⟨4, _⟩ => (8367940 + 44044680 * x + 100944446 * x ^ 2 + 133141590 * x ^ 3 + 112255652 * x ^ 4 + 63375370 * x ^ 5 + 24313370 * x ^ 6 + 6269700 * x ^ 7 + 1041600 * x ^ 8 + 100800 * x ^ 9 + 4320 * x ^ 10)
  | ⟨5, _⟩ => (5405600 + 26583140 * x + 57298670 * x ^ 2 + 71473294 * x ^ 3 + 57257128 * x ^ 4 + 30833834 * x ^ 5 + 11320458 * x ^ 6 + 2801460 * x ^ 7 + 447696 * x ^ 8 + 41760 * x ^ 9 + 1728 * x ^ 10)
  | ⟨6, _⟩ => (1501500 + 6810200 * x + 13687990 * x ^ 2 + 16057630 * x ^ 3 + 12179388 * x ^ 4 + 6243270 * x ^ 5 + 2191418 * x ^ 6 + 520320 * x ^ 7 + 80016 * x ^ 8 + 7200 * x ^ 9 + 288 * x ^ 10)

private def poly3 (s : ℝ) (a : Fin 4 → ℝ) : ℝ :=
  a 0 + s * a 1 + s ^ 2 * a 2 + s ^ 3 * a 3

private def poly7 (s : ℝ) (b : Fin 8 → ℝ) : ℝ :=
  b 0 + s * b 1 + s ^ 2 * b 2 + s ^ 3 * b 3 + s ^ 4 * b 4 + s ^ 5 * b 5 + s ^ 6 * b 6 + s ^ 7 * b 7

private def conv37 (a : Fin 4 → ℝ) (b : Fin 8 → ℝ) : Fin 11 → ℝ
  | ⟨0, _⟩ => a 0 * b 0
  | ⟨1, _⟩ => a 0 * b 1 + a 1 * b 0
  | ⟨2, _⟩ => a 0 * b 2 + a 1 * b 1 + a 2 * b 0
  | ⟨3, _⟩ => a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0
  | ⟨4, _⟩ => a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1
  | ⟨5, _⟩ => a 0 * b 5 + a 1 * b 4 + a 2 * b 3 + a 3 * b 2
  | ⟨6, _⟩ => a 0 * b 6 + a 1 * b 5 + a 2 * b 4 + a 3 * b 3
  | ⟨7, _⟩ => a 0 * b 7 + a 1 * b 6 + a 2 * b 5 + a 3 * b 4
  | ⟨8, _⟩ => a 1 * b 7 + a 2 * b 6 + a 3 * b 5
  | ⟨9, _⟩ => a 2 * b 7 + a 3 * b 6
  | ⟨10, _⟩ => a 3 * b 7

private lemma poly3_mul_poly7 (s : ℝ) (a : Fin 4 → ℝ) (b : Fin 8 → ℝ) :
    poly3 s a * poly7 s b =
      conv37 a b 0 + s * conv37 a b 1 + s ^ 2 * conv37 a b 2 + s ^ 3 * conv37 a b 3 +
      s ^ 4 * conv37 a b 4 + s ^ 5 * conv37 a b 5 + s ^ 6 * conv37 a b 6 + s ^ 7 * conv37 a b 7 +
      s ^ 8 * conv37 a b 8 + s ^ 9 * conv37 a b 9 + s ^ 10 * conv37 a b 10 := by
  dsimp [poly3, poly7, conv37]
  ring

private def mulS4 (q : Fin 7 → ℝ) : Fin 11 → ℝ
  | ⟨0, _⟩ => q 0
  | ⟨1, _⟩ => 4 * q 0 + q 1
  | ⟨2, _⟩ => 6 * q 0 + 4 * q 1 + q 2
  | ⟨3, _⟩ => 4 * q 0 + 6 * q 1 + 4 * q 2 + q 3
  | ⟨4, _⟩ => q 0 + 4 * q 1 + 6 * q 2 + 4 * q 3 + q 4
  | ⟨5, _⟩ => q 1 + 4 * q 2 + 6 * q 3 + 4 * q 4 + q 5
  | ⟨6, _⟩ => q 2 + 4 * q 3 + 6 * q 4 + 4 * q 5 + q 6
  | ⟨7, _⟩ => q 3 + 4 * q 4 + 6 * q 5 + 4 * q 6
  | ⟨8, _⟩ => q 4 + 4 * q 5 + 6 * q 6
  | ⟨9, _⟩ => q 5 + 4 * q 6
  | ⟨10, _⟩ => q 6

private lemma pow4_mul_poly6 (s : ℝ) (q : Fin 7 → ℝ) :
    (s + 1) ^ 4 * (q 0 + s * q 1 + s ^ 2 * q 2 + s ^ 3 * q 3 + s ^ 4 * q 4 + s ^ 5 * q 5 + s ^ 6 * q 6) =
      mulS4 q 0 + s * mulS4 q 1 + s ^ 2 * mulS4 q 2 + s ^ 3 * mulS4 q 3 +
      s ^ 4 * mulS4 q 4 + s ^ 5 * mulS4 q 5 + s ^ 6 * mulS4 q 6 + s ^ 7 * mulS4 q 7 +
      s ^ 8 * mulS4 q 8 + s ^ 9 * mulS4 q 9 + s ^ 10 * mulS4 q 10 := by
  dsimp [mulS4]
  ring

private lemma u4_coeff_0 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 0 - conv37 (cA02 x) (cB13 x) 0 +
    conv37 (cA03 x) (cB12 x) 0 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 0 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 0 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 0 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 0 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_coeff_1 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 1 - conv37 (cA02 x) (cB13 x) 1 +
    conv37 (cA03 x) (cB12 x) 1 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 1 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 1 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 1 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 1 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_coeff_2 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 2 - conv37 (cA02 x) (cB13 x) 2 +
    conv37 (cA03 x) (cB12 x) 2 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 2 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 2 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 2 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 2 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_coeff_3 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 3 - conv37 (cA02 x) (cB13 x) 3 +
    conv37 (cA03 x) (cB12 x) 3 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 3 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 3 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 3 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 3 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_coeff_4 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 4 - conv37 (cA02 x) (cB13 x) 4 +
    conv37 (cA03 x) (cB12 x) 4 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 4 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 4 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 4 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 4 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_coeff_5 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 5 - conv37 (cA02 x) (cB13 x) 5 +
    conv37 (cA03 x) (cB12 x) 5 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 5 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 5 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 5 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 5 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_coeff_6 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 6 - conv37 (cA02 x) (cB13 x) 6 +
    conv37 (cA03 x) (cB12 x) 6 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 6 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 6 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 6 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 6 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_coeff_7 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 7 - conv37 (cA02 x) (cB13 x) 7 +
    conv37 (cA03 x) (cB12 x) 7 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 7 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 7 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 7 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 7 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_coeff_8 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 8 - conv37 (cA02 x) (cB13 x) 8 +
    conv37 (cA03 x) (cB12 x) 8 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 8 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 8 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 8 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 8 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_coeff_9 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 9 - conv37 (cA02 x) (cB13 x) 9 +
    conv37 (cA03 x) (cB12 x) 9 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 9 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 9 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 9 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 9 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_coeff_10 (x : ℝ) :
    conv37 (cA01 x) (cB23 x) 10 - conv37 (cA02 x) (cB13 x) 10 +
    conv37 (cA03 x) (cB12 x) 10 * (x + 1) ^ 2 + conv37 (cA12 x) (cB03 x) 10 * (x + 3) ^ 2 -
    conv37 (cA13 x) (cB02 x) 10 * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    conv37 (cA23 x) (cB01 x) 10 * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    mulS4 (cQ5 x) 10 * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  dsimp [conv37, mulS4, cA01, cA02, cA03, cA12, cA13, cA23, cB01, cB02, cB03, cB12, cB13, cB23, cQ5]
  ring

private lemma u4_num_identity (s x : ℝ) :
    poly3 s (cA01 x) * poly7 s (cB23 x) -
    poly3 s (cA02 x) * poly7 s (cB13 x) +
    poly3 s (cA03 x) * poly7 s (cB12 x) * (x + 1) ^ 2 +
    poly3 s (cA12 x) * poly7 s (cB03 x) * (x + 3) ^ 2 -
    poly3 s (cA13 x) * poly7 s (cB02 x) * ((x + 3) ^ 2 * (x + 1) ^ 2) +
    poly3 s (cA23 x) * poly7 s (cB01 x) * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) =
    (s + 1) ^ 4 * (cQ5 x 0 + s * cQ5 x 1 + s ^ 2 * cQ5 x 2 + s ^ 3 * cQ5 x 3 +
      s ^ 4 * cQ5 x 4 + s ^ 5 * cQ5 x 5 + s ^ 6 * cQ5 x 6) * ((x + 4) ^ 4 * (x + 3) ^ 2) := by
  rw [poly3_mul_poly7, poly3_mul_poly7, poly3_mul_poly7, poly3_mul_poly7, poly3_mul_poly7, poly3_mul_poly7,
    pow4_mul_poly6]
  have h0 := u4_coeff_0 x; have h1 := u4_coeff_1 x; have h2 := u4_coeff_2 x
  have h3 := u4_coeff_3 x; have h4 := u4_coeff_4 x; have h5 := u4_coeff_5 x
  have h6 := u4_coeff_6 x; have h7 := u4_coeff_7 x; have h8 := u4_coeff_8 x
  have h9 := u4_coeff_9 x; have h10 := u4_coeff_10 x
  linear_combination h0 + s * h1 + s ^ 2 * h2 + s ^ 3 * h3 + s ^ 4 * h4 + s ^ 5 * h5 +
    s ^ 6 * h6 + s ^ 7 * h7 + s ^ 8 * h8 + s ^ 9 * h9 + s ^ 10 * h10

lemma det_U_4_pos {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    0 < (Matrix.of fun i j : Fin 4 => U r x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det := by
  set s := r - 1
  have hs : 0 < s := by linarith
  have hreq : r = s + 1 := by linarith
  let Q5 : ℝ := cQ5 x 0 + s * cQ5 x 1 + s ^ 2 * cQ5 x 2 + s ^ 3 * cQ5 x 3 +
      s ^ 4 * cQ5 x 4 + s ^ 5 * cQ5 x 5 + s ^ 6 * cQ5 x 6
  have heq : (Matrix.of fun i j : Fin 4 => U r x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det =
      r ^ 4 * Q5 * ((x + 4) ^ 4 * (x + 3) ^ 2) / ((x + 4) ^ 8 * (x + 3) ^ 8 * (x + 2) ^ 6 * (x + 1) ^ 4) := by
    rw [det_fin_four_laplace]
    simp only [Matrix.of_apply]
    change (U r x 0 0 * U r x 1 1 - U r x 0 1 * U r x 1 0) * (U r x 2 2 * U r x 3 3 - U r x 2 3 * U r x 3 2) -
      (U r x 0 0 * U r x 1 2 - U r x 0 2 * U r x 1 0) * (U r x 2 1 * U r x 3 3 - U r x 2 3 * U r x 3 1) +
      (U r x 0 0 * U r x 1 3 - U r x 0 3 * U r x 1 0) * (U r x 2 1 * U r x 3 2 - U r x 2 2 * U r x 3 1) +
      (U r x 0 1 * U r x 1 2 - U r x 0 2 * U r x 1 1) * (U r x 2 0 * U r x 3 3 - U r x 2 3 * U r x 3 0) -
      (U r x 0 1 * U r x 1 3 - U r x 0 3 * U r x 1 1) * (U r x 2 0 * U r x 3 2 - U r x 2 2 * U r x 3 0) +
      (U r x 0 2 * U r x 1 3 - U r x 0 3 * U r x 1 2) * (U r x 2 0 * U r x 3 1 - U r x 2 1 * U r x 3 0) = _
    rw [hreq, u4_A01 hx, u4_B23 hx, u4_A02 hx, u4_B13 hx, u4_A03 hx, u4_B12 hx,
      u4_A12 hx, u4_B03 hx, u4_A13 hx, u4_B02 hx, u4_A23 hx, u4_B01 hx]
    have hP1 : (poly3 s (cA01 x) / ((x + 4) ^ 2 * (x + 3) ^ 2)) *
        (poly7 s (cB23 x) / ((x + 4) ^ 6 * (x + 3) ^ 6 * (x + 2) ^ 6 * (x + 1) ^ 4)) =
        (poly3 s (cA01 x) * poly7 s (cB23 x)) / ((x + 4) ^ 8 * (x + 3) ^ 8 * (x + 2) ^ 6 * (x + 1) ^ 4) := by
      rw [div_mul_div_comm]; congr 1; ring
    have hP2 : (poly3 s (cA02 x) / ((x + 4) ^ 2 * (x + 3) ^ 2 * (x + 2) ^ 2)) *
        (poly7 s (cB13 x) / ((x + 4) ^ 6 * (x + 3) ^ 6 * (x + 2) ^ 4 * (x + 1) ^ 4)) =
        (poly3 s (cA02 x) * poly7 s (cB13 x)) / ((x + 4) ^ 8 * (x + 3) ^ 8 * (x + 2) ^ 6 * (x + 1) ^ 4) := by
      rw [div_mul_div_comm]; congr 1; ring
    have hP3 : (poly3 s (cA03 x) / ((x + 4) ^ 2 * (x + 3) ^ 2 * (x + 2) ^ 2 * (x + 1) ^ 2)) *
        (poly7 s (cB12 x) / ((x + 4) ^ 6 * (x + 3) ^ 6 * (x + 2) ^ 4)) =
        (poly3 s (cA03 x) * poly7 s (cB12 x) * (x + 1) ^ 2) / ((x + 4) ^ 8 * (x + 3) ^ 8 * (x + 2) ^ 6 * (x + 1) ^ 4) := by
      rw [div_mul_div_comm, div_eq_mul_div (k := (x + 1) ^ 2) (by positivity)]; congr 1; ring
    have hP4 : (poly3 s (cA12 x) / ((x + 4) ^ 2 * (x + 3) ^ 2 * (x + 2) ^ 2)) *
        (poly7 s (cB03 x) / ((x + 4) ^ 6 * (x + 3) ^ 4 * (x + 2) ^ 4 * (x + 1) ^ 4)) =
        (poly3 s (cA12 x) * poly7 s (cB03 x) * (x + 3) ^ 2) / ((x + 4) ^ 8 * (x + 3) ^ 8 * (x + 2) ^ 6 * (x + 1) ^ 4) := by
      rw [div_mul_div_comm, div_eq_mul_div (k := (x + 3) ^ 2) (by positivity)]; congr 1; ring
    have hP5 : (poly3 s (cA13 x) / ((x + 4) ^ 2 * (x + 3) ^ 2 * (x + 2) ^ 2 * (x + 1) ^ 2)) *
        (poly7 s (cB02 x) / ((x + 4) ^ 6 * (x + 3) ^ 4 * (x + 2) ^ 4)) =
        (poly3 s (cA13 x) * poly7 s (cB02 x) * ((x + 3) ^ 2 * (x + 1) ^ 2)) / ((x + 4) ^ 8 * (x + 3) ^ 8 * (x + 2) ^ 6 * (x + 1) ^ 4) := by
      rw [div_mul_div_comm, div_eq_mul_div (k := (x + 3) ^ 2 * (x + 1) ^ 2) (by positivity)]; congr 1; ring
    have hP6 : (poly3 s (cA23 x) / ((x + 4) ^ 2 * (x + 3) ^ 2 * (x + 2) ^ 2 * (x + 1) ^ 2)) *
        (poly7 s (cB01 x) / ((x + 4) ^ 6 * (x + 3) ^ 4)) =
        (poly3 s (cA23 x) * poly7 s (cB01 x) * ((x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2)) / ((x + 4) ^ 8 * (x + 3) ^ 8 * (x + 2) ^ 6 * (x + 1) ^ 4) := by
      rw [div_mul_div_comm, div_eq_mul_div (k := (x + 3) ^ 2 * (x + 2) ^ 4 * (x + 1) ^ 2) (by positivity)]; congr 1; ring
    change (poly3 s (cA01 x) / _) * (poly7 s (cB23 x) / _) -
      (poly3 s (cA02 x) / _) * (poly7 s (cB13 x) / _) +
      (poly3 s (cA03 x) / _) * (poly7 s (cB12 x) / _) +
      (poly3 s (cA12 x) / _) * (poly7 s (cB03 x) / _) -
      (poly3 s (cA13 x) / _) * (poly7 s (cB02 x) / _) +
      (poly3 s (cA23 x) / _) * (poly7 s (cB01 x) / _) = _
    rw [hP1, hP2, hP3, hP4, hP5, hP6]
    simp only [← sub_div, ← add_div]
    congr 1
    exact u4_num_identity s x
  rw [heq]
  have hQ5 : 0 < Q5 := by dsimp [Q5, cQ5]; positivity
  positivity

lemma wronskian_f_ne_zero {r : ℝ} (hr : 1 < r) :
    ∀ (k : ℕ) (hk : k < 5), ∀ t ∈ Set.Ioi (0 : ℝ),
      wronskian (k + 1) (fun j : Fin (k + 1) => f r ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) t ≠ 0 := by
  intro k hk t ht
  have ht0 : 0 < t := ht
  have hprod_pos : ∀ (m : ℕ) (hm : m ≤ 4),
      0 < ∏ j : Fin m, f r ⟨j.val + 1, lt_of_lt_of_le (Nat.succ_lt_succ j.isLt) (Nat.succ_le_succ hm)⟩ t :=
    fun m hm => Finset.prod_pos fun j _ => f_pos r _ ht0
  match k with
  | 0 =>
    dsimp [wronskian, wronskianMatrix, f]
    simp
  | 1 =>
    rw [wronskian_f_eq_prod_det_U (by omega) r ht]
    exact ne_of_gt (mul_pos (hprod_pos 1 (by omega)) (det_U_1_pos hr ht0))
  | 2 =>
    rw [wronskian_f_eq_prod_det_U (by omega) r ht]
    exact ne_of_gt (mul_pos (hprod_pos 2 (by omega)) (det_U_2_pos hr ht0))
  | 3 =>
    rw [wronskian_f_eq_prod_det_U (by omega) r ht]
    exact ne_of_gt (mul_pos (hprod_pos 3 (by omega)) (det_U_3_pos hr ht0))
  | 4 =>
    rw [wronskian_f_eq_prod_det_U (by omega) r ht]
    exact ne_of_gt (mul_pos (hprod_pos 4 (by omega)) (det_U_4_pos hr ht0))

end

end OMA.P_mo_503649

theorem OMA.solution : type_of% @OMA.S_mo_503649.main := by
  intro r hr x hxpos hxinj hdet
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let σ : Equiv.Perm (Fin 5) := Tuple.sort x
  have hmono : StrictMono (x ∘ σ) := (Tuple.monotone_sort x).strictMono_of_injective (hxinj.comp σ.injective)
  have hzero : ∀ i : Fin 5, ∑ j : Fin 5, c j * OMA.S_mo_503649.f r j ((x ∘ σ) i) = 0 := by
    intro i
    have hi := congrFun hc_mul (σ i)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    simpa [mul_comm] using hi
  have hc0 : c = 0 :=
    OMA.P_mo_503649.polya_no_zeros 5 (OMA.S_mo_503649.f r)
      (OMA.P_mo_503649.contDiffOn_f r)
      (OMA.P_mo_503649.wronskian_f_ne_zero hr)
      (x ∘ σ) (fun i => hxpos (σ i)) hmono c hzero
  exact hc_ne hc0
