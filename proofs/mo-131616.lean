import OMAStatements.S_mo_131616

/-!
# Proof of OMA.S_mo_131616.main

For `n = 0`, any `y : Fin 0 → ℝ` works trivially. For `n > 0`, dropping off-diagonal
nonnegative terms shows `energy A b y ≥ ∑ i, ((A i i / 2) * exp (2 * y i) - b i * y i)`.
Using `1 + u ≤ exp u` for positive arguments and `exp ≥ 0` for negative arguments gives linear
coercivity `αmin * |y i| - Ksum ≤ energy A b y`. Hence the global minimum on `ℝ^n` is achieved on
a compact closed box `[-R, R]^n` by Weierstrass extreme value theorem. Setting the partial
derivatives `d/dt energy A b (y + t e_i)` at `t = 0` to zero and using symmetry `A j i = A i j`
yields `∑ j, A i j * exp (y i) * exp (y j) = b i` for every `i`.
-/

namespace OMA.P_mo_131616

open scoped BigOperators

private noncomputable def diagTerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (A i i / 2) * Real.exp (2 * t) - b i * t

private lemma diagTerm_sum_le_energy {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b y : Fin n → ℝ)
    (hA : ∀ i j, 0 < A i j) :
    ∑ i, diagTerm A b i (y i) ≤ OMA.S_mo_131616.energy A b y := by
  have hrow : ∀ i : Fin n,
      A i i * Real.exp (2 * y i) ≤ ∑ j, A i j * Real.exp (y i + y j) := by
    intro i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ A i j * Real.exp (y i + y j) := by
      intro j _
      exact mul_nonneg (hA i j).le (Real.exp_nonneg _)
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ i)
    rwa [two_mul]
  have hsum : ∑ i, A i i * Real.exp (2 * y i) ≤ ∑ i, ∑ j, A i j * Real.exp (y i + y j) :=
    Finset.sum_le_sum fun i _ => hrow i
  simp only [diagTerm, OMA.S_mo_131616.energy, Finset.sum_sub_distrib]
  have hhalf :
      ∑ i, (A i i / 2) * Real.exp (2 * y i) =
        (∑ i, A i i * Real.exp (2 * y i)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hhalf]
  linarith

private lemma diagTerm_lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i) (i : Fin n) (t : ℝ) :
    min (1 : ℝ) (b i) * |t| -
        |(b i + 1) * (1 - Real.log (2 * (b i + 1) / A i i))| ≤
      diagTerm A b i t := by
  set c : ℝ := Real.log (2 * (b i + 1) / A i i)
  set K : ℝ := |(b i + 1) * (1 - c)|
  set α : ℝ := min (1 : ℝ) (b i)
  have hAi : 0 < A i i := hA i i
  have hbi : 0 < b i := hb i
  have harg : 0 < 2 * (b i + 1) / A i i := by positivity
  have hexp_c : Real.exp c = 2 * (b i + 1) / A i i := Real.exp_log harg
  by_cases ht : 0 ≤ t
  · have habs : |t| = t := abs_of_nonneg ht
    have h1 : 1 + (2 * t - c) ≤ Real.exp (2 * t - c) := by
      linarith [Real.add_one_le_exp (2 * t - c)]
    have h2 : (A i i / 2) * Real.exp (2 * t) = (b i + 1) * Real.exp (2 * t - c) := by
      have hadd : Real.exp (2 * t) = Real.exp c * Real.exp (2 * t - c) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hadd, hexp_c]
      field_simp [hAi.ne']
    have h3 : (b i + 1) * (1 + (2 * t - c)) ≤ (A i i / 2) * Real.exp (2 * t) := by
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    have hK : -K ≤ (b i + 1) * (1 - c) := neg_abs_le _
    have hα : α ≤ 1 := min_le_left _ _
    have hαt : α * t ≤ 1 * t := mul_le_mul_of_nonneg_right hα ht
    rw [habs]
    simp only [diagTerm]
    nlinarith
  · have htlt : t < 0 := lt_of_not_ge ht
    have habs : |t| = -t := abs_of_neg htlt
    have hexp_nonneg : 0 ≤ (A i i / 2) * Real.exp (2 * t) := by positivity
    have hK0 : 0 ≤ K := abs_nonneg _
    have hα : α ≤ b i := min_le_right _ _
    have habs0 : 0 ≤ |t| := abs_nonneg t
    have hαt : α * |t| ≤ b i * |t| := mul_le_mul_of_nonneg_right hα habs0
    rw [habs] at hαt ⊢
    simp only [diagTerm]
    linarith

private lemma energy_coercive {n : ℕ} (hn : Nonempty (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (hA : ∀ i j, 0 < A i j) (hb : ∀ i, 0 < b i) :
    ∃ α K : ℝ, 0 < α ∧ 0 ≤ K ∧
      ∀ (y : Fin n → ℝ) (i : Fin n), α * |y i| - K ≤ OMA.S_mo_131616.energy A b y := by
  let αf : Fin n → ℝ := fun i => min (1 : ℝ) (b i)
  let Kf : Fin n → ℝ := fun i => |(b i + 1) * (1 - Real.log (2 * (b i + 1) / A i i))|
  let α : ℝ := Finset.univ.inf' Finset.univ_nonempty αf
  let K : ℝ := ∑ i, Kf i
  have hαpos : 0 < α := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact lt_min zero_lt_one (hb i)
  have hKnonneg : 0 ≤ K := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨α, K, hαpos, hKnonneg, ?_⟩
  intro y i₀
  have hdiag := diagTerm_sum_le_energy A b y hA
  have hlow : ∀ i : Fin n, αf i * |y i| - Kf i ≤ diagTerm A b i (y i) :=
    fun i => diagTerm_lower A b hA hb i (y i)
  have hsum : (∑ i, αf i * |y i| - K) ≤ ∑ i, diagTerm A b i (y i) := by
    have h1 : ∑ i : Fin n, (αf i * |y i| - Kf i) ≤ ∑ i : Fin n, diagTerm A b i (y i) :=
      Finset.sum_le_sum fun i _ => hlow i
    simpa only [Finset.sum_sub_distrib, K] using h1
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ αf i * |y i| := by
    intro i _
    exact mul_nonneg (lt_min zero_lt_one (hb i)).le (abs_nonneg _)
  have hsingle : αf i₀ * |y i₀| ≤ ∑ i, αf i * |y i| :=
    Finset.single_le_sum hnonneg (Finset.mem_univ i₀)
  have hαle : α ≤ αf i₀ := Finset.inf'_le αf (Finset.mem_univ i₀)
  have hαmul : α * |y i₀| ≤ αf i₀ * |y i₀| :=
    mul_le_mul_of_nonneg_right hαle (abs_nonneg _)
  linarith

private lemma energy_hasDerivAt_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hAsym : ∀ i j, A i j = A j i) (b y : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => OMA.S_mo_131616.energy A b (fun k => y k + (if k = i then (1 : ℝ) else 0) * t))
      ((∑ j, A i j * Real.exp (y i) * Real.exp (y j)) - b i) 0 := by
  let δ : Fin n → ℝ := fun k => if k = i then 1 else 0
  have hterm : ∀ k l : Fin n,
      HasDerivAt
        (fun t : ℝ => A k l * Real.exp ((y k + δ k * t) + (y l + δ l * t)))
        (A k l * (Real.exp (y k + y l) * (δ k + δ l))) 0 := by
    intro k l
    have hk : HasDerivAt (fun t : ℝ => y k + δ k * t) (0 + δ k * 1) 0 := by
      have hid := (hasDerivAt_id (0 : ℝ)).const_mul (δ k)
      exact (hasDerivAt_const (0 : ℝ) (y k)).fun_add hid
    have hl : HasDerivAt (fun t : ℝ => y l + δ l * t) (0 + δ l * 1) 0 := by
      have hid := (hasDerivAt_id (0 : ℝ)).const_mul (δ l)
      exact (hasDerivAt_const (0 : ℝ) (y l)).fun_add hid
    have hadd : HasDerivAt (fun t : ℝ => (y k + δ k * t) + (y l + δ l * t)) (δ k + δ l) 0 := by
      simpa only [zero_add, mul_one] using hk.fun_add hl
    have hexp : HasDerivAt
        (fun t : ℝ => Real.exp ((y k + δ k * t) + (y l + δ l * t)))
        (Real.exp ((y k + δ k * 0) + (y l + δ l * 0)) * (δ k + δ l)) 0 :=
      hadd.exp
    simp only [mul_zero, add_zero] at hexp
    exact hexp.const_mul (A k l)
  have hinner : ∀ k : Fin n,
      HasDerivAt
        (fun t : ℝ => ∑ l, A k l * Real.exp ((y k + δ k * t) + (y l + δ l * t)))
        (∑ l, A k l * (Real.exp (y k + y l) * (δ k + δ l))) 0 :=
    fun k => HasDerivAt.fun_sum fun l _ => hterm k l
  have hdouble :
      HasDerivAt
        (fun t : ℝ => ∑ k, ∑ l, A k l * Real.exp ((y k + δ k * t) + (y l + δ l * t)))
        (∑ k, ∑ l, A k l * (Real.exp (y k + y l) * (δ k + δ l))) 0 :=
    HasDerivAt.fun_sum fun k _ => hinner k
  have hhalf := hdouble.div_const 2
  have hlin_term : ∀ k : Fin n,
      HasDerivAt (fun t : ℝ => b k * (y k + δ k * t)) (b k * δ k) 0 := by
    intro k
    have hid : HasDerivAt (fun t : ℝ => δ k * t) (δ k) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (δ k)
    have hadd : HasDerivAt (fun t : ℝ => y k + δ k * t) (δ k) 0 := by
      simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (y k)).fun_add hid
    exact hadd.const_mul (b k)
  have hlin :
      HasDerivAt (fun t : ℝ => ∑ k, b k * (y k + δ k * t)) (∑ k, b k * δ k) 0 :=
    HasDerivAt.fun_sum fun k _ => hlin_term k
  have hsub := hhalf.fun_sub hlin
  have hderiv_quad :
      (∑ k, ∑ l, A k l * (Real.exp (y k + y l) * (δ k + δ l))) / 2 =
        ∑ j, A i j * Real.exp (y i) * Real.exp (y j) := by
    have hsplit :
        ∑ k, ∑ l, A k l * (Real.exp (y k + y l) * (δ k + δ l)) =
          (∑ k, ∑ l, A k l * Real.exp (y k + y l) * δ k) +
          (∑ k, ∑ l, A k l * Real.exp (y k + y l) * δ l) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hleft :
        ∑ k, ∑ l, A k l * Real.exp (y k + y l) * δ k =
          ∑ l, A i l * Real.exp (y i + y l) := by
      calc
        ∑ k, ∑ l, A k l * Real.exp (y k + y l) * δ k
            = ∑ k, (∑ l, A k l * Real.exp (y k + y l)) * δ k := by
              refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ l, A i l * Real.exp (y i + y l) := by
              simp [δ]
    have hright :
        ∑ k, ∑ l, A k l * Real.exp (y k + y l) * δ l =
          ∑ k, A i k * Real.exp (y i + y k) := by
      calc
        ∑ k, ∑ l, A k l * Real.exp (y k + y l) * δ l
            = ∑ k, A k i * Real.exp (y k + y i) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [δ]
        _ = ∑ k, A i k * Real.exp (y i + y k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [hAsym k i, add_comm (y k) (y i)]
    rw [hsplit, hleft, hright]
    have hsum2 :
        ((∑ j, A i j * Real.exp (y i + y j)) + (∑ j, A i j * Real.exp (y i + y j))) / 2 =
          ∑ j, A i j * Real.exp (y i) * Real.exp (y j) := by
      have hfactor : ∀ j, A i j * Real.exp (y i + y j) = A i j * Real.exp (y i) * Real.exp (y j) := by
        intro j
        rw [Real.exp_add, mul_assoc]
      simp only [hfactor]
      ring
    exact hsum2
  have hderiv_lin : ∑ k, b k * δ k = b i := by
    simp [δ]
  rw [hderiv_quad, hderiv_lin] at hsub
  simpa only [OMA.S_mo_131616.energy] using hsub

end OMA.P_mo_131616

theorem OMA.solution : type_of% @OMA.S_mo_131616.main := by
  intro n A b hA hAsym hb
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_, ?_⟩
    · intro z
      rw [Subsingleton.elim z 0]
    · intro i
      exact Fin.elim0 i
  · have hn_ne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    rcases OMA.P_mo_131616.energy_coercive hn_ne A b hA hb with ⟨α, K, hαpos, hKnonneg, hcoer⟩
    let R : ℝ := (OMA.S_mo_131616.energy A b 0 + K + 1) / α
    have hE0 : 0 ≤ OMA.S_mo_131616.energy A b 0 := by
      simp only [OMA.S_mo_131616.energy, Pi.zero_apply, zero_add, mul_zero,
        Finset.sum_const_zero, sub_zero]
      exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hA i j).le (Real.exp_nonneg _)) (by norm_num)
    have hRpos : 0 < R := by
      dsimp only [R]
      positivity
    let B : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-R) R
    have h0B : (0 : Fin n → ℝ) ∈ B := by
      intro i _
      simp [hRpos.le]
    have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
    have hcont : Continuous (OMA.S_mo_131616.energy A b) := by
      unfold OMA.S_mo_131616.energy
      continuity
    rcases hB_compact.exists_isMinOn ⟨0, h0B⟩ hcont.continuousOn with ⟨y, _, hyB⟩
    have hy_global : ∀ z : Fin n → ℝ,
        OMA.S_mo_131616.energy A b y ≤ OMA.S_mo_131616.energy A b z := by
      intro z
      by_cases hz : z ∈ B
      · exact hyB hz
      · simp only [B, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, not_forall,
          not_and_or, not_le] at hz
        rcases hz with ⟨i₀, hi₀⟩
        have habs : R < |z i₀| := by
          rcases hi₀ with hlt | hgt
          · exact lt_abs.mpr (Or.inr (by linarith))
          · exact lt_abs.mpr (Or.inl hgt)
        have hαz : α * R < α * |z i₀| := mul_lt_mul_of_pos_left habs hαpos
        have hαR : α * R = OMA.S_mo_131616.energy A b 0 + K + 1 := by
          dsimp only [R]
          field_simp [hαpos.ne']
        have hz_big := hcoer z i₀
        have hy_le_0 : OMA.S_mo_131616.energy A b y ≤ OMA.S_mo_131616.energy A b 0 := hyB h0B
        linarith
    refine ⟨y, hy_global, ?_⟩
    intro i
    have hmin : IsLocalMin
        (fun t : ℝ => OMA.S_mo_131616.energy A b
          (fun k => y k + (if k = i then (1 : ℝ) else 0) * t)) 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      simpa only [mul_zero, add_zero] using
        hy_global (fun k => y k + (if k = i then (1 : ℝ) else 0) * t)
    have hderiv := OMA.P_mo_131616.energy_hasDerivAt_coord A hAsym b y i
    have hzero := hmin.hasDerivAt_eq_zero hderiv
    linarith
