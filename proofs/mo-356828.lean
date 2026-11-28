import OMAStatements.S_mo_356828

-- Problem: Positivity of quadratic form minus linear form on the simplex
-- Upstream: formal-conjectures statements/mo-356828.lean:0 (declaration OMA.S_mo_356828.main)
-- Credit: @marcusbuffett
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Proof outline. For positive semidefinite A the value is a convex quadratic. The bordered
-- matrix is positive semidefinite exactly when its corner dominates the energy of y, by
-- completing the square, so the linear matrix inequality is the supporting hyperplane
-- certificate. A minimiser over the compact simplex satisfies the first order conditions,
-- which make the gradient constant on its support; there the value equals half of the
-- displayed linear expression. Strict positivity on the open simplex is handled through
-- continuity along segments to the barycentre. The bound 4 - A i i <= 4 value is the energy
-- of 2x - e_i, and diag(4,0) at the barycentre shows the threshold 4 is sharp.

namespace OMA.S_mo_356828
open Matrix Finset

lemma symm_of_psd {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (j k : Fin n) : A j k = A k j := by
  have h := hA.1
  have := congrFun (congrFun h k) j
  simpa [Matrix.conjTranspose_apply] using this

lemma dot_sym {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (x y : Vec n) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _
  rw [symm_of_psd hA j k]; ring

lemma energy_nonneg {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (x : Vec n) : 0 ≤ energy A x := by
  have := hA.dotProduct_mulVec_nonneg x
  simpa [energy] using this

lemma mulVec_apply' {n : ℕ} (A : Mat n) (x : Vec n) (i : Fin n) :
    (A *ᵥ x) i = ∑ j, A i j * x j := rfl

/-- the gradient-type vector -/
def grad {n : ℕ} (A : Mat n) (i : Fin n) (y : Vec n) (j : Fin n) : ℝ := 2 * (A *ᵥ y) j - A i j

lemma energy_add {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (x y : Vec n) :
    energy A (x + y) = energy A x + 2 * (x ⬝ᵥ (A *ᵥ y)) + energy A y := by
  unfold energy
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, dot_sym hA y x]; ring

lemma energy_smul {n : ℕ} (A : Mat n) (s : ℝ) (x : Vec n) :
    energy A (s • x) = s^2 * energy A x := by
  unfold energy
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct]; simp [smul_eq_mul]; ring

lemma grad_dot {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n) (y w : Vec n) :
    ∑ k, w k * grad A i y k = 2 * (y ⬝ᵥ (A *ᵥ w)) - (A *ᵥ w) i := by
  have h1 : ∑ k, w k * grad A i y k = 2 * (w ⬝ᵥ (A *ᵥ y)) - ∑ k, A i k * w k := by
    simp only [grad, mul_sub, Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
    congr 1
    · apply sum_congr rfl; intro k _; ring
    · apply sum_congr rfl; intro k _; ring
  rw [h1, dot_sym hA w y, mulVec_apply']

/-- expansion of the value along a line -/
lemma value_line {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n) (y w : Vec n) (s : ℝ) :
    value A i (y + s • w) = value A i y + s * ∑ k, w k * grad A i y k + s^2 * energy A w := by
  rw [grad_dot hA]
  unfold value
  rw [energy_add hA, energy_smul, mulVec_add, mulVec_smul, dotProduct_smul]
  simp [smul_eq_mul]; ring

lemma sum_x_grad {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n) (x : Vec n) :
    ∑ k, x k * grad A i x k = 2 * energy A x - (A *ᵥ x) i := by
  rw [grad_dot hA]; rfl

/-- value at a point which is stationary on its support -/
lemma value_stationary {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n) (x : Vec n) (s : ℝ)
    (hsum : ∑ j, x j = 1) (hst : ∀ j, x j = 0 ∨ grad A i x j = s) :
    2 * value A i x = 2 + s - (A *ᵥ x) i := by
  have h1 : ∑ k, x k * grad A i x k = s := by
    calc ∑ k, x k * grad A i x k = ∑ k, x k * s := by
          apply sum_congr rfl; intro k _
          rcases hst k with h | h <;> simp [h]
      _ = s := by rw [← Finset.sum_mul, hsum, one_mul]
  rw [sum_x_grad hA] at h1
  unfold value; linarith

/-- the supporting-hyperplane lower bound -/
lemma value_lower {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n) (x y : Vec n)
    (hsum : ∑ j, x j = 1) :
    value A i x = energy A (x - y) + ∑ j, x j * (1 + grad A i y j) - energy A y := by
  have hxy : x = y + (1:ℝ) • (x - y) := by simp
  have e1 := energy_add hA y (x - y)
  have hx : y + (x - y) = x := by abel
  rw [hx] at e1
  have h2 : ∑ j, x j * (1 + grad A i y j) = 1 + 2 * (y ⬝ᵥ (A *ᵥ x)) - (A *ᵥ x) i := by
    have : ∑ j, x j * (1 + grad A i y j) = ∑ j, x j + ∑ j, x j * grad A i y j := by
      rw [← Finset.sum_add_distrib]; apply sum_congr rfl; intro j _; ring
    rw [this, hsum, grad_dot hA]; ring
  rw [h2]
  have e2 : y ⬝ᵥ (A *ᵥ (x - y)) = y ⬝ᵥ (A *ᵥ x) - energy A y := by
    unfold energy; rw [mulVec_sub, dotProduct_sub]
  unfold value
  rw [e2] at e1
  linarith

lemma certificate_nonneg {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n)
    (h : certificate A i) : ∀ x ∈ stdSimplex ℝ (Fin n), 0 ≤ value A i x := by
  obtain ⟨y, t, hy, ht⟩ := h
  intro x hx
  rw [value_lower hA i x y hx.2]
  have h1 := energy_nonneg hA (x - y)
  have h2 : t ≤ ∑ j, x j * (1 + grad A i y j) := by
    calc t = ∑ j, x j * t := by rw [← Finset.sum_mul, hx.2, one_mul]
      _ ≤ _ := by
        apply sum_le_sum; intro j _
        apply mul_le_mul_of_nonneg_left _ (hx.1 j)
        have := ht j; simp only [grad]; linarith
  linarith

lemma bord_quad {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (y : Vec n) (t : ℝ)
    (v : Unit ⊕ Fin n → ℝ) :
    star v ⬝ᵥ (bordered A y t *ᵥ v) =
      (t - energy A y) * (v (Sum.inl ()))^2 +
        energy A ((fun j => v (Sum.inr j)) + v (Sum.inl ()) • y) := by
  set s := v (Sum.inl ())
  set z : Vec n := fun j => v (Sum.inr j)
  rw [energy_add hA, energy_smul, mulVec_smul, dotProduct_smul]
  have hL : star v ⬝ᵥ (bordered A y t *ᵥ v) =
      s * (t * s + ∑ j, (A *ᵥ y) j * z j) + ∑ j, z j * ((A *ᵥ y) j * s + (A *ᵥ z) j) := by
    simp only [bordered, dotProduct, Fintype.sum_sum_type, star_trivial, mulVec,
      Fintype.univ_punit, Finset.sum_singleton, s, z, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply]
  rw [hL]
  have h2 : z ⬝ᵥ (A *ᵥ y) = ∑ j, (A *ᵥ y) j * z j := by
    simp only [dotProduct]; apply sum_congr rfl; intro j _; ring
  have h3 : energy A z = ∑ j, z j * (A *ᵥ z) j := rfl
  rw [h2, h3, smul_eq_mul]
  have h4 : ∑ j, z j * ((A *ᵥ y) j * s + (A *ᵥ z) j) =
      s * ∑ j, (A *ᵥ y) j * z j + ∑ j, z j * (A *ᵥ z) j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; apply sum_congr rfl; intro j _; ring
  rw [h4]; ring

lemma bord_herm {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (y : Vec n) (t : ℝ) :
    (bordered A y t).IsHermitian := by
  unfold bordered
  rw [isHermitian_fromBlocks_iff]
  refine ⟨?_, ?_, ?_, hA.1⟩
  · ext a b; simp [Matrix.conjTranspose_apply]
  · ext a b; simp [Matrix.conjTranspose_apply]
  · ext a b; simp [Matrix.conjTranspose_apply]

lemma lmi_iff_cert {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n) :
    lmiTest A i ↔ certificate A i := by
  constructor
  · rintro ⟨y, t, hP, ht⟩
    refine ⟨y, t, ?_, ht⟩
    have := hP.dotProduct_mulVec_nonneg (Sum.elim (fun _ => 1) (-y))
    rw [bord_quad hA] at this
    simp only [Sum.elim_inl, Sum.elim_inr, one_pow, mul_one, one_smul] at this
    have h0 : (fun j => (-y) j) + y = 0 := by funext j; simp
    rw [h0] at this
    simp [energy] at this
    exact this
  · rintro ⟨y, t, hy, ht⟩
    refine ⟨y, t, ?_, ht⟩
    apply PosSemidef.of_dotProduct_mulVec_nonneg (bord_herm hA y t)
    intro v
    rw [bord_quad hA]
    have := energy_nonneg hA ((fun j => v (Sum.inr j)) + v (Sum.inl ()) • y)
    have h2 : 0 ≤ (t - energy A y) * (v (Sum.inl ()))^2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

lemma value_cont {n : ℕ} (A : Mat n) (i : Fin n) : Continuous (value A i) := by
  have : value A i = fun x => 1 - ∑ j, A i j * x j + ∑ j, x j * ∑ k, A j k * x k := by
    funext x; rfl
  rw [this]; fun_prop

lemma exists_min {n : ℕ} (A : Mat n) (i : Fin n) :
    ∃ y ∈ stdSimplex ℝ (Fin n), ∀ x ∈ stdSimplex ℝ (Fin n), value A i y ≤ value A i x := by
  obtain ⟨y, hy, hmin⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn
    ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ (value_cont A i).continuousOn
  exact ⟨y, hy, fun x hx => hmin hx⟩

lemma lim1 {D Q : ℝ} (h : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ D + s * Q) : 0 ≤ D := by
  by_contra hD
  push Not at hD
  set s := min 1 (-D / (|Q| + 1))
  have hQ : 0 < |Q| + 1 := by positivity
  have hs0 : 0 < s := lt_min one_pos (div_pos (by linarith) hQ)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s * (|Q| + 1) ≤ -D := by
    have : s ≤ -D / (|Q| + 1) := min_le_right _ _
    rwa [le_div_iff₀ hQ] at this
  have := h s hs0 hs1
  have : s * Q ≤ s * |Q| := mul_le_mul_of_nonneg_left (le_abs_self Q) hs0.le
  nlinarith

lemma lim2 {a b c : ℝ} (h : ∀ e : ℝ, 0 < e → e ≤ 1 → 0 < a + e * b + e^2 * c) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  set e := min 1 (-a / (|b| + |c| + 1))
  have hQ : 0 < |b| + |c| + 1 := by positivity
  have he0 : 0 < e := lt_min one_pos (div_pos (by linarith) hQ)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e * (|b| + |c| + 1) ≤ -a := by
    have : e ≤ -a / (|b| + |c| + 1) := min_le_right _ _
    rwa [le_div_iff₀ hQ] at this
  have := h e he0 he1
  have h1 : e * b ≤ e * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) he0.le
  have h2 : e^2 * c ≤ e^2 * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)
  have h3 : e^2 * |c| ≤ e * |c| := by
    have : e^2 ≤ e := by nlinarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg c)
  nlinarith

lemma fo1 {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n) {y : Vec n}
    (hy : y ∈ stdSimplex ℝ (Fin n))
    (hmin : ∀ x ∈ stdSimplex ℝ (Fin n), value A i y ≤ value A i x) :
    ∀ x ∈ stdSimplex ℝ (Fin n), 0 ≤ ∑ k, (x - y) k * grad A i y k := by
  intro x hx
  apply lim1 (Q := energy A (x - y))
  intro s hs0 hs1
  have hmem : y + s • (x - y) ∈ stdSimplex ℝ (Fin n) := by
    have := convex_stdSimplex ℝ (Fin n) hy hx (a := 1 - s) (b := s) (by linarith) hs0.le (by ring)
    convert this using 1
    funext k; simp; ring
  have := hmin _ hmem
  rw [value_line hA] at this
  have : 0 ≤ s * (∑ k, (x - y) k * grad A i y k + s * energy A (x - y)) := by nlinarith
  exact (mul_nonneg_iff_of_pos_left hs0).mp this

lemma fo2 {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n) {y : Vec n}
    (hy : y ∈ stdSimplex ℝ (Fin n))
    (hmin : ∀ x ∈ stdSimplex ℝ (Fin n), value A i y ≤ value A i x) (l : Fin n) :
    ∑ k, y k * grad A i y k ≤ grad A i y l := by
  have := fo1 hA i hy hmin (Pi.single l 1) (single_mem_stdSimplex ℝ l)
  have h : ∑ k, ((Pi.single l (1:ℝ) : Vec n) - y) k * grad A i y k =
      grad A i y l - ∑ k, y k * grad A i y k := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    simp [Pi.single_apply]
  linarith

lemma fo3 {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n) {y : Vec n}
    (hy : y ∈ stdSimplex ℝ (Fin n))
    (hmin : ∀ x ∈ stdSimplex ℝ (Fin n), value A i y ≤ value A i x) (l : Fin n) (hl : 0 < y l) :
    grad A i y l = ∑ k, y k * grad A i y k := by
  set S := ∑ k, y k * grad A i y k
  have hz : ∑ k, y k * (grad A i y k - S) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hy.2, one_mul]; ring
  have hnn : ∀ k ∈ univ, 0 ≤ y k * (grad A i y k - S) := fun k _ =>
    mul_nonneg (hy.1 k) (by linarith [fo2 hA i hy hmin k])
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz l (mem_univ l)
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

lemma nonneg_of_pos_interior {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n)
    (h : ∀ x, interiorWeights x → 0 < value A i x) :
    ∀ x ∈ stdSimplex ℝ (Fin n), 0 ≤ value A i x := by
  intro x hx
  have hn : (0:ℝ) < n := by exact_mod_cast Fin.pos i
  let u : Vec n := fun _ => 1 / n
  have hu : ∑ j, u j = 1 := by simp [u]; field_simp
  apply lim2 (b := ∑ k, (u - x) k * grad A i x k) (c := energy A (u - x))
  intro e he0 he1
  rw [← value_line hA]
  apply h
  constructor
  · intro j
    have hxj := hx.1 j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, u]
    have : 0 < 1 / (n:ℝ) := by positivity
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hu, hx.2]; ring

lemma value_four {n : ℕ} {A : Mat n} (hA : A.PosSemidef) (i : Fin n) (x : Vec n) :
    4 - A i i ≤ 4 * value A i x := by
  have h := energy_nonneg hA ((2:ℝ) • x + (-1:ℝ) • (Pi.single i 1 : Vec n))
  rw [energy_add hA, energy_smul, energy_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
    dot_sym hA x] at h
  have e1 : (Pi.single i (1:ℝ) : Vec n) ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) i := by
    simp [dotProduct, Pi.single_apply]
  have e2 : energy A (Pi.single i (1:ℝ) : Vec n) = A i i := by
    simp [energy, dotProduct, Pi.single_apply, mulVec]
  rw [e1, e2] at h
  simp only [smul_eq_mul] at h
  unfold value
  nlinarith

lemma part_one {n : ℕ} (A : Mat n) (hA : A.PosSemidef) (i : Fin n) :
      ((∀ x ∈ stdSimplex ℝ (Fin n), 0 ≤ value A i x) ↔ lmiTest A i) ∧
      ((∀ x, interiorWeights x → 0 < value A i x) ↔ lmiTest A i ∧ ¬ interiorContact A i) ∧
      ((∀ x, interiorWeights x → 0 < value A i x) ↔ ∀ T, ¬ badFace A i T) ∧
      (∀ x : Vec n, 4-A i i ≤ 4*value A i x) := by
  have hint : ∀ x, interiorWeights x → x ∈ stdSimplex ℝ (Fin n) :=
    fun x hx => ⟨fun j => (hx.1 j).le, hx.2⟩
  have pa : (∀ x ∈ stdSimplex ℝ (Fin n), 0 ≤ value A i x) ↔ lmiTest A i := by
    constructor
    · intro h
      rw [lmi_iff_cert hA]
      obtain ⟨y, hy, hmin⟩ := exists_min A i
      refine ⟨y, energy A y, le_refl _, fun j => ?_⟩
      have h1 := fo2 hA i hy hmin j
      rw [sum_x_grad hA] at h1
      have h2 := h y hy
      unfold value at h2
      unfold grad at h1
      linarith
    · intro h
      exact certificate_nonneg hA i ((lmi_iff_cert hA i).mp h)
  refine ⟨pa, ?_, ?_, value_four hA i⟩
  · constructor
    · intro h
      refine ⟨pa.mp (nonneg_of_pos_interior hA i h), ?_⟩
      rintro ⟨x, s, hx, hg, he⟩
      have := value_stationary hA i x s hx.2 (fun j => Or.inr (hg j))
      have := h x hx
      linarith
    · rintro ⟨hl, hc⟩ x hx
      by_contra hle
      push Not at hle
      have hnn := pa.mpr hl
      have h0 : value A i x = 0 := le_antisymm hle (hnn x (hint x hx))
      have hmin : ∀ x' ∈ stdSimplex ℝ (Fin n), value A i x ≤ value A i x' := by
        intro x' hx'; rw [h0]; exact hnn x' hx'
      set S := ∑ k, x k * grad A i x k
      have hg : ∀ j, grad A i x j = S := fun j => fo3 hA i (hint x hx) hmin j (hx.1 j)
      have := value_stationary hA i x S hx.2 (fun j => Or.inr (hg j))
      exact hc ⟨x, S, hx, hg, by linarith⟩
  · constructor
    · intro h T ⟨x, s, hsum, hpos, hzero, hg, hcase⟩
      have hst : ∀ j, x j = 0 ∨ grad A i x j = s := by
        intro j; by_cases hj : j ∈ T
        · exact Or.inr (hg j hj)
        · exact Or.inl (hzero j hj)
      have hv := value_stationary hA i x s hsum hst
      rcases hcase with hlt | ⟨hT, heq⟩
      · have hmem : x ∈ stdSimplex ℝ (Fin n) := by
          refine ⟨fun j => ?_, hsum⟩
          by_cases hj : j ∈ T
          · exact (hpos j hj).le
          · exact (hzero j hj).ge
        have := nonneg_of_pos_interior hA i h x hmem
        linarith
      · subst hT
        have := h x ⟨fun j => hpos j (mem_univ j), hsum⟩
        linarith
    · intro h x hx
      by_contra hle
      push Not at hle
      obtain ⟨y, hy, hmin⟩ := exists_min A i
      have hyx := hmin x (hint x hx)
      set S := ∑ k, y k * grad A i y k
      have hst : ∀ j, y j = 0 ∨ grad A i y j = S := by
        intro j
        rcases (hy.1 j).lt_or_eq with hj | hj
        · exact Or.inr (fo3 hA i hy hmin j hj)
        · exact Or.inl hj.symm
      have hv := value_stationary hA i y S hy.2 hst
      rcases lt_or_eq_of_le (le_trans hyx hle) with hlt | heq
      · apply h (univ.filter fun j => 0 < y j)
        refine ⟨y, S, hy.2, fun j hj => (mem_filter.mp hj).2, fun j hj => ?_, fun j hj => ?_,
          Or.inl (by linarith)⟩
        · simp only [mem_filter, mem_univ, true_and, not_lt] at hj
          exact le_antisymm hj (hy.1 j)
        · exact fo3 hA i hy hmin j (mem_filter.mp hj).2
      · have hx0 : value A i x = 0 := le_antisymm hle (by rw [← heq]; exact hyx)
        have hminx : ∀ x' ∈ stdSimplex ℝ (Fin n), value A i x ≤ value A i x' := by
          intro x' hx'; rw [hx0, ← heq]; exact hmin x' hx'
        set Sx := ∑ k, x k * grad A i x k
        have hg : ∀ j, grad A i x j = Sx := fun j => fo3 hA i (hint x hx) hminx j (hx.1 j)
        have := value_stationary hA i x Sx hx.2 (fun j => Or.inr (hg j))
        apply h univ
        exact ⟨x, Sx, hx.2, fun j _ => hx.1 j, fun j hj => absurd (mem_univ j) hj,
          fun j _ => hg j, Or.inr ⟨rfl, by linarith⟩⟩

lemma part_two (d : ℝ) : (∀ (n : ℕ) (A : Mat n), A.PosSemidef → (∀ i, A i i ≤ d) →
      ∀ (i : Fin n) (x : Vec n), interiorWeights x → 0 < value A i x) ↔ d < 4 := by
  constructor
  · intro H
    by_contra hd
    push Not at hd
    have hA : (Matrix.diagonal ![(4:ℝ), 0] : Mat 2).PosSemidef := by
      rw [posSemidef_diagonal_iff]; intro j; fin_cases j <;> norm_num
    have := H 2 _ hA (by intro j; fin_cases j <;> simp <;> linarith) 0 ![1/2, 1/2]
      ⟨by intro j; fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
    simp [value, energy, dotProduct, mulVec, Fin.sum_univ_two, diagonal] at this
    norm_num at this
  · intro hd n A hA hdiag i x _
    have := value_four hA i x
    have := hdiag i
    linarith


end OMA.S_mo_356828

theorem OMA.solution : type_of% @OMA.S_mo_356828.main :=
  ⟨fun _ A hA i => OMA.S_mo_356828.part_one A hA i, OMA.S_mo_356828.part_two⟩
