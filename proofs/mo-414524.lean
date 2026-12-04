import OMAStatements.S_mo_414524
import Mathlib

open Filter Topology

namespace OMA.MO414524
open OMA.S_mo_414524

/-- The squared Euclidean norm of an integer vector, as an integer. -/
def q (m : Fin 4 → ℤ) : ℤ := ∑ i, m i ^ 2

lemma q_cast (m : Fin 4 → ℤ) : (∑ i, (m i : ℝ) ^ 2) = ((q m : ℤ) : ℝ) := by
  simp [q]

lemma q_nonneg (m : Fin 4 → ℤ) : 0 ≤ q m := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma sq_le_q (m : Fin 4 → ℤ) (i : Fin 4) : m i ^ 2 ≤ q m :=
  Finset.single_le_sum (f := fun j => m j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma q_pos {m : Fin 4 → ℤ} (h : m ≠ 0) : 0 < q m := by
  by_contra hq
  have h0 : q m = 0 := le_antisymm (not_lt.mp hq) (q_nonneg m)
  apply h
  funext i
  have h1 := sq_le_q m i
  have h2 : m i ^ 2 = 0 := le_antisymm (h0 ▸ h1) (sq_nonneg _)
  simpa using h2

/-- The point `(1/2, 1/2, 1/2, 1/2)`. -/
noncomputable def x0 : Fin 4 → ℝ := fun _ => 1 / 2

/-- The summand of the series at `x0` with exponent `2`. -/
noncomputable def T (m : Fin 4 → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * x0 i : ℝ) : ℂ)) /
    ((Real.sqrt (∑ i, (m i : ℝ) ^ 2) ^ (2 : ℝ) : ℝ) : ℂ)

lemma parity (m : Fin 4 → ℤ) : Even (q m - ∑ i, m i) := by
  have h : q m - ∑ i, m i = m 0 * (m 0 - 1) + m 1 * (m 1 - 1) + m 2 * (m 2 - 1) + m 3 * (m 3 - 1) := by
    simp only [q, Fin.sum_univ_four]; ring
  rw [h]
  exact (((Int.even_mul_pred_self _).add (Int.even_mul_pred_self _)).add
    (Int.even_mul_pred_self _)).add (Int.even_mul_pred_self _)

lemma T_eq (m : Fin 4 → ℤ) : T m = (-1 : ℂ) ^ (q m) / ((q m : ℤ) : ℂ) := by
  unfold T
  have hnum : Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * x0 i : ℝ) : ℂ)) =
      (-1 : ℂ) ^ (∑ i, m i) := by
    have : (2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * x0 i : ℝ) : ℂ)) =
        ((∑ i, m i : ℤ) : ℂ) * (Real.pi * Complex.I) := by
      simp only [x0]
      rw [← Finset.sum_mul]
      push_cast
      ring
    rw [this, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hpar : (-1 : ℂ) ^ (q m) = (-1 : ℂ) ^ (∑ i, m i) := by
    have h1 : q m = (∑ i, m i) + (q m - ∑ i, m i) := by ring
    rw [h1, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), (parity m).neg_one_zpow, mul_one]
  have hden : (Real.sqrt (∑ i, (m i : ℝ) ^ 2) ^ (2 : ℝ) : ℝ) = ((q m : ℤ) : ℝ) := by
    rw [Real.rpow_two, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), q_cast]
  rw [hnum, hpar, hden]
  push_cast
  rfl

abbrev A (R : ℝ) : Set (Fin 4 → ℤ) := {m | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ R}

lemma A_finite (R : ℝ) : (A R).Finite := by
  have hsub : A R ⊆ Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (-⌈R⌉) ⌈R⌉) := by
    intro m hm i _
    have h1 : |(m i : ℝ)| ≤ Real.sqrt (∑ j, (m j : ℝ) ^ 2) := by
      apply Real.abs_le_sqrt
      exact Finset.single_le_sum (f := fun j => (m j : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    have h2 : |(m i : ℝ)| ≤ R := h1.trans hm.2
    have h3 := abs_le.mp h2
    have h4 := Int.le_ceil R
    constructor
    · have : ((-⌈R⌉ : ℤ) : ℝ) ≤ (m i : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (m i : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast this
  exact (Set.Finite.pi (fun _ => Set.finite_Icc _ _)).subset hsub

lemma S_eq (R : ℝ) : S 4 x0 2 R = ∑ m ∈ (A_finite R).toFinset, T m := by
  unfold S
  rw [finsum_mem_eq_finite_toFinset_sum _ (A_finite R)]
  rfl

lemma mem_A_sqrt (N : ℕ) (m : Fin 4 → ℤ) : m ∈ A (Real.sqrt N) ↔ m ≠ 0 ∧ q m ≤ N := by
  show (m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ Real.sqrt N) ↔ _
  rw [Real.sqrt_le_sqrt_iff (Nat.cast_nonneg N), q_cast]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by exact_mod_cast h2⟩

/-- The shell `|m|^2 = N`, as the difference of two consecutive index sets. -/
noncomputable def D (N : ℕ) : Finset (Fin 4 → ℤ) :=
  (A_finite (Real.sqrt (N + 1 : ℕ))).toFinset \ (A_finite (Real.sqrt N)).toFinset

lemma mem_D (N : ℕ) (m : Fin 4 → ℤ) : m ∈ D N ↔ q m = (N : ℤ) + 1 := by
  unfold D
  rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, mem_A_sqrt, mem_A_sqrt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : ¬ q m ≤ N := fun h => h3 ⟨h1, h⟩
    push_cast at h2
    omega
  · intro h
    have hm : m ≠ 0 := by
      rintro rfl
      simp [q] at h
      omega
    refine ⟨⟨hm, by push_cast; omega⟩, fun h3 => ?_⟩
    have := h3.2
    omega

lemma jump (N : ℕ) : S 4 x0 2 (Real.sqrt (N + 1 : ℕ)) - S 4 x0 2 (Real.sqrt N) =
    ((D N).card : ℂ) * ((-1 : ℂ) ^ ((N : ℤ) + 1) / (((N : ℤ) + 1 : ℤ) : ℂ)) := by
  rw [S_eq, S_eq]
  have hsub : (A_finite (Real.sqrt N)).toFinset ⊆ (A_finite (Real.sqrt (N + 1 : ℕ))).toFinset := by
    intro m hm
    rw [Set.Finite.mem_toFinset, mem_A_sqrt] at hm ⊢
    exact ⟨hm.1, by push_cast; linarith [hm.2]⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have : ∀ m ∈ D N, T m = (-1 : ℂ) ^ ((N : ℤ) + 1) / (((N : ℤ) + 1 : ℤ) : ℂ) := by
    intro m hm
    rw [T_eq, (mem_D N m).mp hm]
  show ∑ m ∈ D N, T m = _
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]

lemma jump_norm (N : ℕ) : ‖S 4 x0 2 (Real.sqrt (N + 1 : ℕ)) - S 4 x0 2 (Real.sqrt N)‖ =
    ((D N).card : ℝ) / ((N : ℝ) + 1) := by
  rw [jump, norm_mul, norm_div, norm_zpow]
  simp
  have : ‖((N : ℂ) + 1)‖ = (N : ℝ) + 1 := by
    have h : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [this, div_eq_mul_inv]

/-- The box `[-K, K]^4`. -/
noncomputable def box (K : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(K : ℤ)) K)

lemma card_box (K : ℕ) : (box K).card = (2 * K + 1) ^ 4 := by
  unfold box
  rw [Fintype.card_piFinset_const, Int.card_Icc]
  congr 1
  omega

/-- For every `N0` there is `N > N0` whose shell `|m|^2 = N + 1` has more than `N + 1` points. -/
lemma big_shell (N0 : ℕ) : ∃ N : ℕ, N0 < N ∧ N + 1 ≤ (D N).card := by
  set K : ℕ := (2 * N0 + 3) ^ 2 with hK
  have hKpos : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have hmaps : ∀ m ∈ (box K).erase 0, q m ∈ Finset.Icc (1 : ℤ) (4 * (K : ℤ) ^ 2) := by
    intro m hm
    rw [Finset.mem_erase] at hm
    rw [Finset.mem_Icc]
    refine ⟨q_pos hm.1, ?_⟩
    have hb : ∀ i, m i ^ 2 ≤ (K : ℤ) ^ 2 := by
      intro i
      have := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hm.2) i)
      nlinarith [this.1, this.2]
    simp only [q, Fin.sum_univ_four]
    linarith [hb 0, hb 1, hb 2, hb 3]
  have hcardt : (Finset.Icc (1 : ℤ) (4 * (K : ℤ) ^ 2)).card = 4 * K ^ 2 := by
    rw [Int.card_Icc]
    have : (4 * (K : ℤ) ^ 2 + 1 - 1) = ((4 * K ^ 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcards : ((box K).erase 0).card = (2 * K + 1) ^ 4 - 1 := by
    rw [Finset.card_erase_of_mem, card_box]
    unfold box
    rw [Fintype.mem_piFinset]
    intro i
    simp
  have hn : (Finset.Icc (1 : ℤ) (4 * (K : ℤ) ^ 2)).card * (4 * K ^ 2) < ((box K).erase 0).card := by
    rw [hcardt, hcards]
    apply Nat.lt_sub_of_add_lt
    have h3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hKpos
    nlinarith [h3]
  obtain ⟨y, hy, hlt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hn
  rw [Finset.mem_Icc] at hy
  obtain ⟨N, hN⟩ : ∃ N : ℕ, y = (N : ℤ) + 1 := ⟨(y - 1).toNat, by omega⟩
  have hfib : ((box K).erase 0).filter (fun m => q m = y) ⊆ D N := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rw [mem_D, hm.2, hN]
  have hcardD : 4 * K ^ 2 < (D N).card := lt_of_lt_of_le hlt (Finset.card_le_card hfib)
  have hNle : (N : ℤ) + 1 ≤ 4 * (K : ℤ) ^ 2 := by rw [← hN]; exact hy.2
  refine ⟨N, ?_, ?_⟩
  · -- the shell lies in the box of side N + 1, hence N must be large
    by_contra hcon
    have hNN : N ≤ N0 := not_lt.mp hcon
    have hDsub : D N ⊆ box (N + 1) := by
      intro m hm
      rw [mem_D] at hm
      unfold box
      rw [Fintype.mem_piFinset]
      intro i
      have h1 := sq_le_q m i
      rw [Finset.mem_Icc]
      push_cast
      constructor <;> nlinarith
    have h2 : (D N).card ≤ (2 * (N + 1) + 1) ^ 4 := by
      rw [← card_box]; exact Finset.card_le_card hDsub
    have h3 : (2 * (N + 1) + 1) ^ 4 ≤ (2 * N0 + 3) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    have h4 : (2 * N0 + 3) ^ 4 = K ^ 2 := by rw [hK]; ring
    nlinarith
  · have : (N : ℤ) + 1 ≤ ((D N).card : ℤ) := by
      have h5 : (4 * (K : ℤ) ^ 2) < ((D N).card : ℤ) := by exact_mod_cast hcardD
      linarith
    exact_mod_cast this

end OMA.MO414524

open OMA.MO414524 OMA.S_mo_414524 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  intro h
  obtain ⟨L, hL⟩ := (h 4 (by norm_num) x0 2 (by norm_num)).1 (by norm_num)
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨R0, hR0⟩ := hL (1 / 2) (by norm_num)
  obtain ⟨N, hN, hcard⟩ := big_shell (⌈R0⌉₊ ^ 2)
  have hge : R0 ≤ Real.sqrt N := by
    have h1 : R0 ≤ (⌈R0⌉₊ : ℝ) := Nat.le_ceil R0
    have h2 : ((⌈R0⌉₊ : ℝ)) ≤ Real.sqrt N := by
      apply Real.le_sqrt_of_sq_le
      have : (⌈R0⌉₊ ^ 2 : ℕ) ≤ N := hN.le
      exact_mod_cast this
    linarith
  have hge' : R0 ≤ Real.sqrt (N + 1 : ℕ) :=
    hge.trans (Real.sqrt_le_sqrt (by push_cast; linarith))
  have d1 := hR0 _ hge
  have d2 := hR0 _ hge'
  have hlt : ‖S 4 x0 2 (Real.sqrt (N + 1 : ℕ)) - S 4 x0 2 (Real.sqrt N)‖ < 1 := by
    rw [← dist_eq_norm]
    calc dist (S 4 x0 2 (Real.sqrt (N + 1 : ℕ))) (S 4 x0 2 (Real.sqrt N))
        ≤ dist (S 4 x0 2 (Real.sqrt (N + 1 : ℕ))) L + dist (S 4 x0 2 (Real.sqrt N)) L :=
          dist_triangle_right _ _ _
      _ < 1 := by linarith
  rw [jump_norm] at hlt
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [div_lt_one hpos] at hlt
  have : ((N : ℝ) + 1) ≤ ((D N).card : ℝ) := by exact_mod_cast hcard
  linarith
