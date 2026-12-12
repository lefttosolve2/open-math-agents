import OMAStatements.S_mo_164167

/-!
Conjugation by diag(4,1) multiplies the shear parameter by four. Thus the
points with parameters 4^n i for a fixed finite family of distinct integers i
lie at distance O(n) from the identity. Subdivision into short steps gives an
exponential upper bound for the matrix norm in terms of distance, so the
mutual distances are bounded below linearly in n. Two applications of
triangle comparison move this family into a fixed compact ball while retaining
a uniform positive separation, independently of the size of the family.
-/

open Matrix Topology OMA.S_mo_164167


namespace OMA.Comparison
noncomputable section

open scoped Matrix.Norms.Operator in
lemma closedU : IsClosed (unitaryGroup (Fin 2) ℂ : Set Mat) := isClosed_unitary

open scoped Matrix.Norms.Elementwise in
lemma compactU : IsCompact (unitaryGroup (Fin 2) ℂ : Set Mat) := by
  refine (isCompact_closedBall (0 : Mat) 1).of_isClosed_subset closedU ?_
  intro X hX
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
  intro i j
  have h := congrArg (fun A : Mat => A i i) (Matrix.mem_unitaryGroup_iff.mp hX)
  simp only [mul_apply, star_apply, Complex.star_def, Complex.mul_conj,
    one_apply_eq, ← Complex.ofReal_sum, Complex.normSq_eq_norm_sq] at h
  have h' : ∑ k, ‖X i k‖ ^ 2 = 1 := by exact_mod_cast h
  have hb : ‖X i j‖ ^ 2 ≤ ∑ k, ‖X i k‖ ^ 2 :=
    Finset.single_le_sum (f := fun k => ‖X i k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith

open scoped Matrix.Norms.Operator

def u (x : ℝ) : G :=
  ⟨!![1, (x : ℂ); 0, 1], !![1, -(x : ℂ); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

def a : G :=
  ⟨!![4, 0; 0, 1], !![1/4, 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma scale (x : ℝ) : a * u x * a⁻¹ = u (4 * x) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [a, u, Matrix.mul_apply, Fin.sum_univ_two]

lemma diff (x y : ℝ) : (u x)⁻¹ * u y = u (y - x) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_neg_add, add_comm]

lemma unorm (x : ℝ) : |x| ≤ ‖(u x : Mat)‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h := Finset.le_sup (f := fun i => ∑ j, ‖(u x : Mat) i j‖₊)
    (Finset.mem_univ (0 : Fin 2))
  apply le_trans _ (NNReal.coe_le_coe.mpr h)
  simp [Fin.sum_univ_two, u, Real.norm_eq_abs]

lemma decomp (Z : Mat) : ∃! P : Mat × Mat, star P.1 = -P.1 ∧ star P.2 = -P.2 ∧
    Z = P.1 + Complex.I • P.2 := by
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  refine ⟨((1/2 : ℂ) • (Z - star Z), (-Complex.I/2) • (Z + star Z)), ?_, ?_⟩
  · dsimp
    refine ⟨?_, ?_, ?_⟩
    · simp only [star_smul, star_div₀, star_one, star_ofNat, star_sub, star_star]
      module
    · simp only [star_smul, star_div₀, star_neg, hi, star_ofNat, star_add, star_star]
      module
    · rw [smul_smul, ← mul_div_assoc, mul_neg, Complex.I_mul_I]
      module
  · rintro ⟨X, Y⟩ ⟨hX, hY, hz⟩
    change star X = -X at hX
    change star Y = -Y at hY
    change Z = X + Complex.I • Y at hz
    subst Z
    apply Prod.ext <;> dsimp <;> rw [star_add, hX, star_smul, hi, hY, neg_smul, smul_neg, neg_neg]
    · module
    · rw [show X + Complex.I • Y + (-X + Complex.I • Y) =
          (2 : ℂ) • Complex.I • Y by module, smul_smul, smul_smul]
      rw [show -Complex.I / 2 * 2 * Complex.I = 1 by
        linear_combination -Complex.I_mul_I, one_smul]

variable {M : Type} [MetricSpace M]

/-- Compare points at the same fraction along two sides of a triangle. -/
lemma radial
    (cmp : ∀ x y z p : M, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        dist x p = t * dist x y → dist p y = (1 - t) * dist x y →
        (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
          t * (1 - t) * dist x y ^ 2 ≤ dist z p ^ 2)
    {x y z p q : M} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : dist x p = t * dist x y) (hp' : dist p y = (1 - t) * dist x y)
    (hq : dist x q = t * dist x z) (hq' : dist q z = (1 - t) * dist x z) :
    t * dist y z ≤ dist p q := by
  have h₁ := cmp x z p q t ht hq hq'
  have h₂ := cmp x y z p t ht hp hp'
  rw [dist_comm p x, hp, dist_comm p z] at h₁
  rw [dist_comm z x, dist_comm z y] at h₂
  apply (sq_le_sq₀ (mul_nonneg ht.1 dist_nonneg) dist_nonneg).mp
  have ht0 : 0 ≤ t := ht.1
  linear_combination h₁ + t * h₂

variable (e : G ≃ₜ M)
  (left : ∀ a x y : G, dist (e (a * x)) (e (a * y)) = dist (e x) (e y))
  (seg : ∀ x y : M, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        ∃ p : M, dist x p = t * dist x y ∧ dist p y = (1 - t) * dist x y)

def len (x : G) : ℝ := dist (e 1) (e x)

include left in
lemma subadd (x y : G) : len e (x * y) ≤ len e x + len e y := by
  have h := left x 1 y
  rw [mul_one] at h
  unfold len
  exact (dist_triangle _ (e x) _).trans (by rw [h])

include left in
lemma upper (n : ℕ) (x : ℝ) :
    len e (u (4 ^ n * x)) ≤ len e (u x) + n * (len e a + len e a⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ← scale, Nat.cast_succ]
    linarith [subadd e left (a * u (4 ^ n * x)) a⁻¹, subadd e left a (u (4 ^ n * x))]

lemma small : ∃ r : ℝ, 0 < r ∧ ∀ x : G, len e x < r → ‖(x : Mat)‖ < 2 := by
  have hc : Continuous (fun p : M => ‖(e.symm p : Mat)‖) :=
    (Units.continuous_val.comp e.symm.continuous).norm
  have h := (isOpen_lt hc (continuous_const (y := (2 : ℝ)))).mem_nhds
    (x := e 1) (by simp)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r, hr, fun x hx => ?_⟩
  have hx' : e x ∈ Metric.ball (e 1) r := by
    rw [Metric.mem_ball, dist_comm]; exact hx
  have h' : ‖(e.symm (e x) : Mat)‖ < 2 := hsub hx'
  simpa using h'

include left seg in
/-- Each short step contributes at most a factor of two to the operator norm. -/
lemma growth {r : ℝ} (hr : 0 < r)
    (hs : ∀ x : G, len e x < r → ‖(x : Mat)‖ < 2)
    (n : ℕ) (x : G) (hx : len e x ≤ n * (r / 2)) :
    ‖(x : Mat)‖ ≤ 2 ^ n := by
  induction n generalizing x with
  | zero =>
    have he : e 1 = e x := dist_le_zero.mp (by simpa [len] using hx)
    rw [← e.injective he]
    simp
  | succ n ih =>
    rw [Nat.cast_succ] at hx
    have hn : 0 < (n : ℝ) + 1 := by positivity
    let t : ℝ := 1 / ((n : ℝ) + 1)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by unfold t; positivity, (div_le_iff₀ hn).mpr (by simp)⟩
    obtain ⟨p, hp, hp'⟩ := seg (e 1) (e x) t ht
    obtain ⟨y, rfl⟩ := e.surjective p
    have hy : len e y ≤ r / 2 := by
      unfold len
      rw [hp, show t = 1 / ((n : ℝ) + 1) from rfl, div_mul_eq_mul_div, one_mul]
      exact (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact hx)
    have hz : len e (y⁻¹ * x) ≤ n * (r / 2) := by
      have h := left y 1 (y⁻¹ * x)
      rw [mul_one, mul_inv_cancel_left] at h
      unfold len
      rw [← h, hp']
      refine (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2)).trans_eq ?_
      unfold t
      field_simp
      ring
    calc
      ‖(x : Mat)‖ = ‖(y : Mat) * ((y⁻¹ * x : G) : Mat)‖ := by
        rw [← Units.val_mul, mul_inv_cancel_left]
      _ ≤ _ := norm_mul_le _ _
      _ ≤ 2 * 2 ^ n := mul_le_mul (hs y (by linarith)).le (ih _ hz)
        (norm_nonneg _) (by norm_num)
      _ = _ := (pow_succ' _ _).symm

include left seg in
lemma lower {r : ℝ} (hr : 0 < r)
    (hs : ∀ x : G, len e x < r → ‖(x : Mat)‖ < 2)
    {n : ℕ} (hn : 0 < n) {i j : ℕ} (hij : i ≠ j) :
    n * (r / 2) < dist (e (u (4 ^ n * i))) (e (u (4 ^ n * j))) := by
  have h := left (u (4 ^ n * i))⁻¹ (u (4 ^ n * i)) (u (4 ^ n * j))
  rw [inv_mul_cancel, diff, ← mul_sub] at h
  rw [← h]
  by_contra! hh
  have hu := (unorm _).trans (growth e left seg hr hs n _ hh)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n)] at hu
  have hd : (1 : ℝ) ≤ |(j : ℝ) - i| := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      exact le_trans (by linarith : (1 : ℝ) ≤ j - (i : ℝ)) (le_abs_self _)
    · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
      exact le_trans (by linarith : (1 : ℝ) ≤ -((j : ℝ) - i)) (neg_le_abs _)
  have hpow : (2 : ℝ) ^ n < 4 ^ n := pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'
  exact (not_lt.mpr hu) (hpow.trans_le (le_mul_of_one_le_right (by positivity) hd))

lemma packing (K : Set M) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ p : Fin N → M, (∀ i, p i ∈ K) →
      ∃ i j, i ≠ j ∧ dist (p i) (p j) < δ := by
  obtain ⟨S, _, hS, hcov⟩ := hK.finite_cover_balls (half_pos hδ)
  let := hS.fintype
  refine ⟨Fintype.card S + 1, ?_⟩
  intro p hp
  have hf : ∀ i, ∃ s : S, dist (p i) s.val < δ / 2 := by
    intro i
    obtain ⟨s, hs, hb⟩ := Set.mem_iUnion₂.mp (hcov (hp i))
    exact ⟨⟨s, hs⟩, hb⟩
  choose f h using hf
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  refine ⟨i, j, hij, ?_⟩
  have hi := h i
  rw [he] at hi
  have hj := h j
  rw [dist_comm] at hj
  linarith [dist_triangle (p i) (f j).val (p j)]

end
end OMA.Comparison

open OMA.Comparison
open scoped Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_mo_164167.main := by
  refine ⟨compactU, decomp, ?_⟩
  intro M inst e left seg cmp
  let : LocallyCompactSpace G :=
    (Units.isOpenEmbedding_val (R := Mat)).locallyCompactSpace
  let : LocallyCompactSpace M := e.symm.isOpenEmbedding.locallyCompactSpace
  obtain ⟨R, hR, hK⟩ := Metric.exists_isCompact_closedBall (e 1)
  obtain ⟨r, hr, hs⟩ := small e
  let C := 1 + (len e a + len e a⁻¹)
  have hC : 0 < C := by unfold C len; positivity
  let s := min 1 (R / C)
  have hs0 : 0 < s := lt_min zero_lt_one (div_pos hR hC)
  have hsR : s * C ≤ R := (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨N, hN⟩ := packing _ hK (mul_pos hs0 (half_pos hr))
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun i : Fin N => len e (u i.val))
  obtain ⟨n, hn⟩ := exists_nat_gt (max B 0)
  have hnR : 0 < (n : ℝ) := (le_max_right B 0).trans_lt hn
  have hn0 : 0 < n := by exact_mod_cast hnR
  let t := s / (n : ℝ)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(div_pos hs0 hnR).le, (div_le_iff₀ hnR).mpr ?_⟩
    rw [one_mul]
    exact (min_le_left _ _).trans (by exact_mod_cast hn0)
  let y : Fin N → M := fun i => e (u (4 ^ n * i.val))
  choose p hp hq using fun i => seg (e 1) (y i) t ht
  have hmem : ∀ i, p i ∈ Metric.closedBall (e 1) R := by
    intro i
    have hb : len e (u i.val) ≤ B := hB (Set.mem_range_self i)
    have hi : dist (e 1) (y i) ≤ n * C := by
      change len e (u (4 ^ n * i.val)) ≤ n * C
      unfold C
      linarith [upper e left n i.val, le_max_left B 0]
    rw [Metric.mem_closedBall, dist_comm, hp]
    refine (mul_le_mul_of_nonneg_left hi ht.1).trans ?_
    rw [show t * ((n : ℝ) * C) = s * C by unfold t; field_simp]
    exact hsR
  obtain ⟨i, j, hij, hclose⟩ := hN p hmem
  have hfar : n * (r / 2) < dist (y i) (y j) :=
    lower e left seg hr hs hn0 (fun he => hij (Fin.ext he))
  have hcomp := radial cmp ht (hp i) (hq i) (hp j) (hq j)
  have hbad := ((mul_le_mul_of_nonneg_left hfar.le ht.1).trans hcomp).trans_lt hclose
  rw [show t * ((n : ℝ) * (r / 2)) = s * (r / 2) by unfold t; field_simp] at hbad
  exact lt_irrefl _ hbad
