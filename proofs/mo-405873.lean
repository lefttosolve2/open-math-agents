import OMAStatements.S_mo_405873

open OMA.S_mo_405873

noncomputable section

private def eb (i : Fin 11) : Space 2 :=
  WithLp.toLp 2 (Pi.single (M := fun _ => ℝ) i 1)

private lemma eb_apply (i j : Fin 11) : eb i j = if j = i then 1 else 0 := by
  change (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) j = _
  rw [Pi.single_apply]

private lemma inner_eb (i j : Fin 11) :
    inner ℝ (eb i) (eb j) = if i = j then (1 : ℝ) else 0 := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, eb_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hk
    simp [hk]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma orthonormal_P1 : Orthonormal ℝ ![eb 0, eb 1, eb 2] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;> rw [inner_eb] <;> simp

private lemma orthonormal_P2 : Orthonormal ℝ ![eb 2, eb 3, eb 6] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp <;> rw [inner_eb] <;> simp

private def phiKZ (a b c : Fin 11) : ℤ :=
  let u : Fin 11 → ℤ := fun i => if i = a then 1 else 0
  let v : Fin 11 → ℤ := fun i => if i = b then 1 else 0
  let w : Fin 11 → ℤ := fun i => if i = c then 1 else 0
  let omI (x y : Fin 11 → ℤ) : ℤ :=
    ∑ k : Fin 2,
      (-x (blkIdx 2 k 1) * y (blkIdx 2 k 0) + x (blkIdx 2 k 0) * y (blkIdx 2 k 1) +
        x (blkIdx 2 k 3) * y (blkIdx 2 k 2) - x (blkIdx 2 k 2) * y (blkIdx 2 k 3))
  let omJ (x y : Fin 11 → ℤ) : ℤ :=
    ∑ k : Fin 2,
      (-x (blkIdx 2 k 2) * y (blkIdx 2 k 0) - x (blkIdx 2 k 3) * y (blkIdx 2 k 1) +
        x (blkIdx 2 k 0) * y (blkIdx 2 k 2) + x (blkIdx 2 k 1) * y (blkIdx 2 k 3))
  let omK (x y : Fin 11 → ℤ) : ℤ :=
    ∑ k : Fin 2,
      (-x (blkIdx 2 k 3) * y (blkIdx 2 k 0) + x (blkIdx 2 k 2) * y (blkIdx 2 k 1) -
        x (blkIdx 2 k 1) * y (blkIdx 2 k 2) + x (blkIdx 2 k 0) * y (blkIdx 2 k 3))
  let w3 := u 0 * v 1 * w 2 + u 1 * v 2 * w 0 + u 2 * v 0 * w 1 -
    u 0 * v 2 * w 1 - u 1 * v 0 * w 2 - u 2 * v 1 * w 0
  let wI := u 0 * omI v w + v 0 * omI w u + w 0 * omI u v
  let wJ := u 1 * omJ v w + v 1 * omJ w u + w 1 * omJ u v
  let wK := u 2 * omK v w + v 2 * omK w u + w 2 * omK u v
  w3 - wI - wJ + wK

private lemma phiK_eb (a b c : Fin 11) :
    phiK 2 (eb a) (eb b) (eb c) = (phiKZ a b c : ℝ) := by
  simp only [phiK, phiKZ, wedge3, wedge12, coord, omegaI, omegaJ, omegaK, eb_apply]
  norm_cast

private lemma phiK_P1_val : phiK 2 (eb 0) (eb 1) (eb 2) = 1 := by
  rw [phiK_eb]
  norm_cast

private lemma phiK_P2_val : phiK 2 (eb 2) (eb 3) (eb 6) = 1 := by
  rw [phiK_eb]
  norm_cast

private lemma omegaI_add_left (n : ℕ) (u₁ u₂ v : Space n) :
    omegaI n (u₁ + u₂) v = omegaI n u₁ v + omegaI n u₂ v := by
  simp only [omegaI, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaI_add_right (n : ℕ) (u v₁ v₂ : Space n) :
    omegaI n u (v₁ + v₂) = omegaI n u v₁ + omegaI n u v₂ := by
  simp only [omegaI, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaI_smul_left (n : ℕ) (r : ℝ) (u v : Space n) :
    omegaI n (r • u) v = r * omegaI n u v := by
  simp only [omegaI, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaI_smul_right (n : ℕ) (r : ℝ) (u v : Space n) :
    omegaI n u (r • v) = r * omegaI n u v := by
  simp only [omegaI, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaJ_add_left (n : ℕ) (u₁ u₂ v : Space n) :
    omegaJ n (u₁ + u₂) v = omegaJ n u₁ v + omegaJ n u₂ v := by
  simp only [omegaJ, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaJ_add_right (n : ℕ) (u v₁ v₂ : Space n) :
    omegaJ n u (v₁ + v₂) = omegaJ n u v₁ + omegaJ n u v₂ := by
  simp only [omegaJ, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaJ_smul_left (n : ℕ) (r : ℝ) (u v : Space n) :
    omegaJ n (r • u) v = r * omegaJ n u v := by
  simp only [omegaJ, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaJ_smul_right (n : ℕ) (r : ℝ) (u v : Space n) :
    omegaJ n u (r • v) = r * omegaJ n u v := by
  simp only [omegaJ, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaK_add_left (n : ℕ) (u₁ u₂ v : Space n) :
    omegaK n (u₁ + u₂) v = omegaK n u₁ v + omegaK n u₂ v := by
  simp only [omegaK, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaK_add_right (n : ℕ) (u v₁ v₂ : Space n) :
    omegaK n u (v₁ + v₂) = omegaK n u v₁ + omegaK n u v₂ := by
  simp only [omegaK, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaK_smul_left (n : ℕ) (r : ℝ) (u v : Space n) :
    omegaK n (r • u) v = r * omegaK n u v := by
  simp only [omegaK, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma omegaK_smul_right (n : ℕ) (r : ℝ) (u v : Space n) :
    omegaK n u (r • v) = r * omegaK n u v := by
  simp only [omegaK, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma phiK_add_1 (u₁ u₂ v w : Space 2) :
    phiK 2 (u₁ + u₂) v w = phiK 2 u₁ v w + phiK 2 u₂ v w := by
  simp only [phiK, wedge3, wedge12, coord, PiLp.add_apply,
    omegaI_add_left, omegaI_add_right, omegaJ_add_left, omegaJ_add_right,
    omegaK_add_left, omegaK_add_right]
  ring

private lemma phiK_smul_1 (r : ℝ) (u v w : Space 2) :
    phiK 2 (r • u) v w = r * phiK 2 u v w := by
  simp only [phiK, wedge3, wedge12, coord, PiLp.smul_apply, smul_eq_mul,
    omegaI_smul_left, omegaI_smul_right, omegaJ_smul_left, omegaJ_smul_right,
    omegaK_smul_left, omegaK_smul_right]
  ring

private lemma phiK_add_2 (u v₁ v₂ w : Space 2) :
    phiK 2 u (v₁ + v₂) w = phiK 2 u v₁ w + phiK 2 u v₂ w := by
  simp only [phiK, wedge3, wedge12, coord, PiLp.add_apply,
    omegaI_add_left, omegaI_add_right, omegaJ_add_left, omegaJ_add_right,
    omegaK_add_left, omegaK_add_right]
  ring

private lemma phiK_smul_2 (r : ℝ) (u v w : Space 2) :
    phiK 2 u (r • v) w = r * phiK 2 u v w := by
  simp only [phiK, wedge3, wedge12, coord, PiLp.smul_apply, smul_eq_mul,
    omegaI_smul_left, omegaI_smul_right, omegaJ_smul_left, omegaJ_smul_right,
    omegaK_smul_left, omegaK_smul_right]
  ring

private lemma phiK_add_3 (u v w₁ w₂ : Space 2) :
    phiK 2 u v (w₁ + w₂) = phiK 2 u v w₁ + phiK 2 u v w₂ := by
  simp only [phiK, wedge3, wedge12, coord, PiLp.add_apply,
    omegaI_add_left, omegaI_add_right, omegaJ_add_left, omegaJ_add_right,
    omegaK_add_left, omegaK_add_right]
  ring

private lemma phiK_smul_3 (r : ℝ) (u v w : Space 2) :
    phiK 2 u v (r • w) = r * phiK 2 u v w := by
  simp only [phiK, wedge3, wedge12, coord, PiLp.smul_apply, smul_eq_mul,
    omegaI_smul_left, omegaI_smul_right, omegaJ_smul_left, omegaJ_smul_right,
    omegaK_smul_left, omegaK_smul_right]
  ring

private lemma phiK_sum_2 (u : Space 2) (f : Fin 11 → Space 2) (w : Space 2) :
    phiK 2 u (∑ i, f i) w = ∑ i, phiK 2 u (f i) w := by
  induction (Finset.univ : Finset (Fin 11)) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 := phiK_smul_2 0 u (eb 0) w
      simpa using h0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, phiK_add_2, ih]

private lemma phiK_sum_3 (u v : Space 2) (f : Fin 11 → Space 2) :
    phiK 2 u v (∑ i, f i) = ∑ i, phiK 2 u v (f i) := by
  induction (Finset.univ : Finset (Fin 11)) using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 := phiK_smul_3 0 u v (eb 0)
      simpa using h0
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, phiK_add_3, ih]

private lemma matAct_eb (g : Matrix (Fin 11) (Fin 11) ℝ) (i : Fin 11) :
    matAct 2 g (eb i) = ∑ k : Fin 11, g k i • eb k := by
  ext j
  change (Matrix.mulVec g (eb i).ofLp) j = (∑ k : Fin 11, g k i • eb k) j
  rw [Matrix.mulVec, dotProduct]
  have heb : ∀ a b : Fin 11, (eb a).ofLp b = if b = a then (1 : ℝ) else 0 := eb_apply
  have hsum : ∀ s : Finset (Fin 11),
      (∑ k ∈ s, g k i • eb k) j = ∑ k ∈ s, g k i * (eb k).ofLp j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (g a i • eb a + ∑ k ∈ s, g k i • eb k) j = _
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]
  rw [hsum Finset.univ]
  simp only [heb]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; rw [if_neg (Ne.symm hk), mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro k _ hk; rw [if_neg hk, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma sum_orth_sq (g : Matrix (Fin 11) (Fin 11) ℝ)
    (hg : g * g.transpose = 1) (c : Fin 11 → ℝ) :
    ∑ i : Fin 11, (∑ k : Fin 11, g k i * c k) ^ 2 = ∑ k : Fin 11, (c k) ^ 2 := by
  calc
    ∑ i : Fin 11, (∑ k : Fin 11, g k i * c k) ^ 2
        = ∑ i : Fin 11, ∑ k₁ : Fin 11, ∑ k₂ : Fin 11,
            (g k₁ i * g k₂ i) * (c k₁ * c k₂) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          ring
    _ = ∑ k₁ : Fin 11, ∑ k₂ : Fin 11,
          (∑ i : Fin 11, g k₁ i * g k₂ i) * (c k₁ * c k₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ k₁ : Fin 11, ∑ k₂ : Fin 11,
          (if k₁ = k₂ then (1 : ℝ) else 0) * (c k₁ * c k₂) := by
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          have h12 : (g * g.transpose) k₁ k₂ = (1 : Matrix (Fin 11) (Fin 11) ℝ) k₁ k₂ :=
            congrArg (fun M => M k₁ k₂) hg
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h12
          rw [h12]
    _ = ∑ k : Fin 11, (c k) ^ 2 := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [Finset.sum_eq_single k₁]
          · simp [sq]
          · intro k₂ _ hk; simp [Ne.symm hk]
          · intro hk; exact False.elim (hk (Finset.mem_univ k₁))

private def Q (u : Space 2) : ℝ :=
  ∑ i : Fin 11, ∑ j : Fin 11, (phiK 2 u (eb i) (eb j)) ^ 2

private lemma Q_matAct (g : Matrix (Fin 11) (Fin 11) ℝ)
    (hg_orth : g ∈ Matrix.orthogonalGroup (Fin 11) ℝ)
    (hg_phi : ∀ u v w : Space 2, phiK 2 (matAct 2 g u) (matAct 2 g v) (matAct 2 g w) = phiK 2 u v w)
    (u : Space 2) : Q (matAct 2 g u) = Q u := by
  have hg_mul : g * g.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 11) ℝ).mp hg_orth
  have h1 : ∀ y : Space 2,
      ∑ i : Fin 11, (phiK 2 (matAct 2 g u) (matAct 2 g (eb i)) y) ^ 2 =
        ∑ k : Fin 11, (phiK 2 (matAct 2 g u) (eb k) y) ^ 2 := by
    intro y
    have heq : ∀ i : Fin 11,
        phiK 2 (matAct 2 g u) (matAct 2 g (eb i)) y =
          ∑ k : Fin 11, g k i * phiK 2 (matAct 2 g u) (eb k) y := by
      intro i
      rw [matAct_eb, phiK_sum_2]
      refine Finset.sum_congr rfl fun k _ => phiK_smul_2 _ _ _ _
    simp_rw [heq]
    exact sum_orth_sq g hg_mul (fun k => phiK 2 (matAct 2 g u) (eb k) y)
  have h2 : ∀ k : Fin 11,
      ∑ j : Fin 11, (phiK 2 (matAct 2 g u) (eb k) (matAct 2 g (eb j))) ^ 2 =
        ∑ l : Fin 11, (phiK 2 (matAct 2 g u) (eb k) (eb l)) ^ 2 := by
    intro k
    have heq : ∀ j : Fin 11,
        phiK 2 (matAct 2 g u) (eb k) (matAct 2 g (eb j)) =
          ∑ l : Fin 11, g l j * phiK 2 (matAct 2 g u) (eb k) (eb l) := by
      intro j
      rw [matAct_eb, phiK_sum_3]
      refine Finset.sum_congr rfl fun l _ => phiK_smul_3 _ _ _ _
    simp_rw [heq]
    exact sum_orth_sq g hg_mul (fun l => phiK 2 (matAct 2 g u) (eb k) (eb l))
  calc
    Q (matAct 2 g u)
        = ∑ k : Fin 11, ∑ l : Fin 11, (phiK 2 (matAct 2 g u) (eb k) (eb l)) ^ 2 := rfl
    _ = ∑ k : Fin 11, ∑ j : Fin 11, (phiK 2 (matAct 2 g u) (eb k) (matAct 2 g (eb j))) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => (h2 k).symm
    _ = ∑ j : Fin 11, ∑ k : Fin 11, (phiK 2 (matAct 2 g u) (eb k) (matAct 2 g (eb j))) ^ 2 :=
          Finset.sum_comm
    _ = ∑ j : Fin 11, ∑ i : Fin 11,
          (phiK 2 (matAct 2 g u) (matAct 2 g (eb i)) (matAct 2 g (eb j))) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => (h1 (matAct 2 g (eb j))).symm
    _ = ∑ i : Fin 11, ∑ j : Fin 11,
          (phiK 2 (matAct 2 g u) (matAct 2 g (eb i)) (matAct 2 g (eb j))) ^ 2 :=
          Finset.sum_comm
    _ = ∑ i : Fin 11, ∑ j : Fin 11, (phiK 2 u (eb i) (eb j)) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hg_phi]
    _ = Q u := rfl

private lemma Q_e0 : Q (eb 0) = 10 := by
  simp only [Q, phiK_eb]
  norm_cast

private lemma Q_e1 : Q (eb 1) = 10 := by
  simp only [Q, phiK_eb]
  norm_cast

private lemma Q_P2 (a b c : ℝ) :
    Q (a • eb 2 + b • eb 3 + c • eb 6) = 10 * a ^ 2 + 6 * b ^ 2 + 6 * c ^ 2 := by
  have hexp : ∀ i j : Fin 11,
      phiK 2 (a • eb 2 + b • eb 3 + c • eb 6) (eb i) (eb j) =
        a * (phiKZ 2 i j : ℝ) + b * (phiKZ 3 i j : ℝ) + c * (phiKZ 6 i j : ℝ) := by
    intro i j
    rw [phiK_add_1, phiK_add_1, phiK_smul_1, phiK_smul_1, phiK_smul_1,
      phiK_eb, phiK_eb, phiK_eb]
  simp only [Q]
  simp_rw [hexp]
  have hsq : ∀ i j : Fin 11,
      (a * (phiKZ 2 i j : ℝ) + b * (phiKZ 3 i j : ℝ) + c * (phiKZ 6 i j : ℝ)) ^ 2 =
        a ^ 2 * ((phiKZ 2 i j) ^ 2 : ℤ) +
        b ^ 2 * ((phiKZ 3 i j) ^ 2 : ℤ) +
        c ^ 2 * ((phiKZ 6 i j) ^ 2 : ℤ) +
        2 * a * b * ((phiKZ 2 i j * phiKZ 3 i j : ℤ) : ℝ) +
        2 * a * c * ((phiKZ 2 i j * phiKZ 6 i j : ℤ) : ℝ) +
        2 * b * c * ((phiKZ 3 i j * phiKZ 6 i j : ℤ) : ℝ) := by
    intro i j
    push_cast
    ring
  simp_rw [hsq]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h22 : (∑ i : Fin 11, ∑ j : Fin 11, (phiKZ 2 i j) ^ 2 : ℤ) = 10 := by decide
  have h33 : (∑ i : Fin 11, ∑ j : Fin 11, (phiKZ 3 i j) ^ 2 : ℤ) = 6 := by decide
  have h66 : (∑ i : Fin 11, ∑ j : Fin 11, (phiKZ 6 i j) ^ 2 : ℤ) = 6 := by decide
  have h23 : (∑ i : Fin 11, ∑ j : Fin 11, phiKZ 2 i j * phiKZ 3 i j : ℤ) = 0 := by decide
  have h26 : (∑ i : Fin 11, ∑ j : Fin 11, phiKZ 2 i j * phiKZ 6 i j : ℤ) = 0 := by decide
  have h36 : (∑ i : Fin 11, ∑ j : Fin 11, phiKZ 3 i j * phiKZ 6 i j : ℤ) = 0 := by decide
  norm_cast
  rw [h22, h33, h66, h23, h26, h36]
  push_cast
  ring

private lemma inner_matAct (g : Matrix (Fin 11) (Fin 11) ℝ)
    (hg : g ∈ Matrix.orthogonalGroup (Fin 11) ℝ) (u v : Space 2) :
    inner ℝ (matAct 2 g u) (matAct 2 g v) = inner ℝ u v := by
  have hg' : g.transpose * g = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 11) ℝ).mp hg
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change dotProduct (Matrix.mulVec g v.ofLp) (Matrix.mulVec g u.ofLp) = dotProduct v.ofLp u.ofLp
  rw [← Matrix.vecMul_transpose g v.ofLp, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hg', Matrix.vecMul_one]

private lemma inner_P2_self (a b c : ℝ) :
    inner ℝ (a • eb 2 + b • eb 3 + c • eb 6) (a • eb 2 + b • eb 3 + c • eb 6) =
      a ^ 2 + b ^ 2 + c ^ 2 := by
  have h22 : inner ℝ (eb 2) (eb 2) = 1 := by rw [inner_eb]; simp
  have h33 : inner ℝ (eb 3) (eb 3) = 1 := by rw [inner_eb]; simp
  have h66 : inner ℝ (eb 6) (eb 6) = 1 := by rw [inner_eb]; simp
  have h23 : inner ℝ (eb 2) (eb 3) = 0 := by rw [inner_eb]; simp
  have h32 : inner ℝ (eb 3) (eb 2) = 0 := by rw [inner_eb]; simp
  have h26 : inner ℝ (eb 2) (eb 6) = 0 := by rw [inner_eb]; simp
  have h62 : inner ℝ (eb 6) (eb 2) = 0 := by rw [inner_eb]; simp
  have h36 : inner ℝ (eb 3) (eb 6) = 0 := by rw [inner_eb]; simp
  have h63 : inner ℝ (eb 6) (eb 3) = 0 := by rw [inner_eb]; simp
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    h22, h33, h66, h23, h32, h26, h62, h36, h63]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405873.main) := by
  intro hmain
  let P₁ : Submodule ℝ (Space 2) := Submodule.span ℝ (Set.range ![eb 0, eb 1, eb 2])
  let P₂ : Submodule ℝ (Space 2) := Submodule.span ℝ (Set.range ![eb 2, eb 3, eb 6])
  have hP1 : isCalibratedPlane 2 P₁ := by
    refine ⟨?_, ![eb 0, eb 1, eb 2], orthonormal_P1, rfl, ?_⟩
    · rw [finrank_span_eq_card orthonormal_P1.linearIndependent, Fintype.card_fin]
    · exact phiK_P1_val
  have hP2 : isCalibratedPlane 2 P₂ := by
    refine ⟨?_, ![eb 2, eb 3, eb 6], orthonormal_P2, rfl, ?_⟩
    · rw [finrank_span_eq_card orthonormal_P2.linearIndependent, Fintype.card_fin]
    · exact phiK_P2_val
  obtain ⟨g, ⟨hg_so, hg_phi⟩, hmap⟩ := hmain 2 (by norm_num) P₁ P₂ hP1 hP2
  have hg_orth : g ∈ Matrix.orthogonalGroup (Fin 11) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hg_so).1
  have he0_P1 : eb 0 ∈ P₁ :=
    Submodule.subset_span ⟨0, rfl⟩
  have he1_P1 : eb 1 ∈ P₁ :=
    Submodule.subset_span ⟨1, rfl⟩
  have hge0_P2 : matAct 2 g (eb 0) ∈ P₂ := by
    have hmem : matAct 2 g (eb 0) ∈ matAct 2 g '' (P₁ : Set (Space 2)) := ⟨eb 0, he0_P1, rfl⟩
    rw [hmap] at hmem
    exact hmem
  have hge1_P2 : matAct 2 g (eb 1) ∈ P₂ := by
    have hmem : matAct 2 g (eb 1) ∈ matAct 2 g '' (P₁ : Set (Space 2)) := ⟨eb 1, he1_P1, rfl⟩
    rw [hmap] at hmem
    exact hmem
  have hspan_P2 : ∀ w ∈ P₂, ∃ a b c : ℝ, w = a • eb 2 + b • eb 3 + c • eb 6 := by
    intro w hw
    have hrange : Set.range ![eb 2, eb 3, eb 6] = {eb 2, eb 3, eb 6} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Matrix.cons_val_fin_one, IsEmpty.exists_iff, or_false,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    dsimp only [P₂] at hw
    rw [hrange] at hw
    rcases Submodule.mem_span_insert.mp hw with ⟨a, z₁, hz₁, rfl⟩
    rcases Submodule.mem_span_insert.mp hz₁ with ⟨b, z₂, hz₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz₂ with ⟨c, rfl⟩
    exact ⟨a, b, c, (add_assoc _ _ _).symm⟩
  obtain ⟨a₀, b₀, c₀, h0⟩ := hspan_P2 _ hge0_P2
  obtain ⟨a₁, b₁, c₁, h1⟩ := hspan_P2 _ hge1_P2
  have hnorm0 : a₀ ^ 2 + b₀ ^ 2 + c₀ ^ 2 = 1 := by
    have h := inner_matAct g hg_orth (eb 0) (eb 0)
    rw [h0, inner_P2_self, inner_eb] at h
    simpa using h
  have hnorm1 : a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2 = 1 := by
    have h := inner_matAct g hg_orth (eb 1) (eb 1)
    rw [h1, inner_P2_self, inner_eb] at h
    simpa using h
  have hQ0 : 10 * a₀ ^ 2 + 6 * b₀ ^ 2 + 6 * c₀ ^ 2 = 10 := by
    have h := Q_matAct g hg_orth hg_phi (eb 0)
    rw [h0, Q_P2, Q_e0] at h
    exact h
  have hQ1 : 10 * a₁ ^ 2 + 6 * b₁ ^ 2 + 6 * c₁ ^ 2 = 10 := by
    have h := Q_matAct g hg_orth hg_phi (eb 1)
    rw [h1, Q_P2, Q_e1] at h
    exact h
  have ha0 : a₀ ^ 2 = 1 := by linarith
  have ha1 : a₁ ^ 2 = 1 := by linarith
  have hb0 : b₀ = 0 := by nlinarith
  have hc0 : c₀ = 0 := by nlinarith
  have hb1 : b₁ = 0 := by nlinarith
  have hc1 : c₁ = 0 := by nlinarith
  have horth : inner ℝ (matAct 2 g (eb 0)) (matAct 2 g (eb 1)) = 0 := by
    rw [inner_matAct g hg_orth, inner_eb]
    simp
  rw [h0, h1, hb0, hc0, hb1, hc1] at horth
  have h22 : inner ℝ (eb 2) (eb 2) = 1 := by rw [inner_eb]; simp
  simp only [zero_smul, add_zero, inner_smul_left, inner_smul_right, conj_trivial, h22, mul_one] at horth
  nlinarith

end
