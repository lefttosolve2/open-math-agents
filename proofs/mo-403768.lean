import OMAStatements.S_mo_403768

namespace OMA.X_mo_403768
open OMA.S_mo_403768 Finset
open scoped ContDiff

section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def IsPoly (n : ℕ) (P : ℝ → Y) : Prop :=
  ∃ c : ℕ → Y, ∀ t, P t = ∑ j ∈ range (n + 1), t ^ j • c j

theorem isPoly_const (n : ℕ) (v : Y) : IsPoly n (fun _ => v) := by
  refine ⟨fun j => if j = 0 then v else 0, fun t => ?_⟩
  rw [sum_range_succ']
  simp

theorem isPoly_mono {n : ℕ} {P : ℝ → Y} (h : IsPoly n P) : IsPoly (n + 1) P := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun j => if j < n + 1 then c j else 0, fun t => ?_⟩
  rw [hc t, sum_range_succ _ (n + 1)]
  simp only [lt_irrefl, if_false, smul_zero, add_zero]
  apply sum_congr rfl
  intro j hj
  rw [if_pos (mem_range.1 hj)]

theorem isPoly_mul_t {n : ℕ} {P : ℝ → Y} (h : IsPoly n P) :
    IsPoly (n + 1) (fun t => t • P t) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun j => if j = 0 then 0 else c (j - 1), fun t => ?_⟩
  show t • P t = _
  rw [hc t, sum_range_succ' _ (n + 1), smul_sum]
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, if_true, smul_zero, add_zero]
  apply sum_congr rfl
  intro j _
  rw [smul_smul, pow_succ, mul_comm]

theorem isPoly_add {n : ℕ} {P Q : ℝ → Y} (hP : IsPoly n P) (hQ : IsPoly n Q) :
    IsPoly n (fun t => P t + Q t) := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨d, hd⟩ := hQ
  exact ⟨fun j => c j + d j, fun t => by show P t + Q t = _; rw [hc, hd, ← sum_add_distrib]; simp only [smul_add]⟩

theorem isPoly_sub {n : ℕ} {P Q : ℝ → Y} (hP : IsPoly n P) (hQ : IsPoly n Q) :
    IsPoly n (fun t => P t - Q t) := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨d, hd⟩ := hQ
  exact ⟨fun j => c j - d j, fun t => by show P t - Q t = _; rw [hc, hd, ← sum_sub_distrib]; simp only [smul_sub]⟩

theorem seg_poly (n : ℕ) (b : Set.Icc (0 : ℝ) 1 → Y) (hb : b ∈ segmentCurves Y n) :
    ∃ P : ℝ → Y, IsPoly n P ∧ ∀ t : Set.Icc (0 : ℝ) 1, b t = P t := by
  induction n generalizing b with
  | zero =>
    obtain ⟨v, rfl⟩ := hb
    exact ⟨fun _ => v, isPoly_const 0 v, fun t => rfl⟩
  | succ n ih =>
    obtain ⟨l, hl, r, hr, rfl⟩ := hb
    obtain ⟨P, hP, hPl⟩ := ih l hl
    obtain ⟨Q, hQ, hQr⟩ := ih r hr
    refine ⟨fun t => P t + t • (Q t - P t),
      isPoly_add (isPoly_mono hP) (isPoly_mul_t (isPoly_sub hQ hP)), fun t => ?_⟩
    simp only [hPl, hQr]
    rw [sub_smul, one_smul, smul_sub]
    abel

theorem contDiff_poly (N : ℕ) (c : ℕ → Y) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun t : ℝ => ∑ j ∈ range N, t ^ j • c j) :=
  ContDiff.sum fun j _ => (contDiff_id.pow j).smul contDiff_const

theorem iter_poly (N i : ℕ) (c : ℕ → Y) :
    iteratedDeriv i (fun t : ℝ => ∑ j ∈ range N, t ^ j • c j) 0 =
      if i < N then (i.factorial : ℝ) • c i else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (fun t : ℝ => ∑ j ∈ range (N + 1), t ^ j • c j) =
        fun t => (∑ j ∈ range N, t ^ j • c j) + t ^ N • c N := by
      funext t; rw [sum_range_succ]
    have h1 : ContDiffAt ℝ i (fun t : ℝ => ∑ j ∈ range N, t ^ j • c j) 0 :=
      (contDiff_poly N c).contDiffAt
    have h2 : ContDiffAt ℝ i (fun t : ℝ => t ^ N • c N) 0 := by fun_prop
    have h3 : ContDiffAt ℝ i (fun t : ℝ => t ^ N) 0 := by fun_prop
    rw [e, iteratedDeriv_fun_add h1 h2, ih, iteratedDeriv_smul_const h3,
      iteratedDeriv_fun_pow_zero]
    by_cases h1 : i < N
    · have : i ≠ N := by omega
      simp [h1, this, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = N
      · subst h2; simp
      · have : ¬ i < N + 1 := by omega
        simp [h1, h2, this]

end


theorem main' : ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) (f : X → Y),
    ContDiff ℝ (n : ℕ∞ω) f →
    (∀ b ∈ segmentCurves X 1, f ∘ b ∈ segmentCurves Y n) →
    ∃ x : X, ∃ T : (i : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin i => X) Y,
      ∀ y : X, f y = ∑ i ∈ Finset.range (n + 1), T i (fun _ => y - x) := by
  intro X Y _ _ _ _ n f hf hseg
  refine ⟨0, fun i => ((i.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ i f 0, fun y => ?_⟩
  have hb : (fun t : Set.Icc (0 : ℝ) 1 => (1 - t.val) • (0 : X) + t.val • y) ∈
      segmentCurves X 1 :=
    ⟨fun _ => 0, ⟨0, rfl⟩, fun _ => y, ⟨y, rfl⟩, rfl⟩
  obtain ⟨P, ⟨c, hc⟩, hPb⟩ := seg_poly n _ (hseg _ hb)
  let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hL : ∀ t : ℝ, L t = t • y := fun t => rfl
  have hgP : Set.EqOn (f ∘ L) P (Set.Icc 0 1) := by
    intro t ht
    have := hPb ⟨t, ht⟩
    simpa [hL] using this
  have hg : ContDiff ℝ (n : ℕ∞ω) (f ∘ L) := hf.comp L.contDiff
  have hPe : P = fun t : ℝ => ∑ j ∈ range (n + 1), t ^ j • c j := funext hc
  have hd : ∀ i ≤ n, iteratedDeriv i (f ∘ L) 0 = (i.factorial : ℝ) • c i := by
    intro i hi
    have e1 := iteratedDerivWithin_congr (n := i) hgP (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
    have hPc : ContDiffAt ℝ i P 0 := by rw [hPe]; exact (contDiff_poly (n + 1) c).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hg.contDiffAt.of_le (by exact_mod_cast hi)) (by simp),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hPc (by simp)] at e1
    rw [e1, hPe, iter_poly, if_pos (Nat.lt_succ_of_le hi)]
  have hfd : ∀ i ≤ n, iteratedDeriv i (f ∘ L) 0 = iteratedFDeriv ℝ i f 0 (fun _ => y) := by
    intro i hi
    rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hf 0 (by exact_mod_cast hi)]
    simp [hL]
  have h1 : f y = P 1 := by
    have := hPb ⟨1, by simp⟩
    simpa using this
  rw [h1, hc]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  simp only [sub_zero, ContinuousMultilinearMap.smul_apply, one_pow, one_smul]
  rw [← hfd i hi', hd i hi', smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

end OMA.X_mo_403768

theorem OMA.solution : type_of% @OMA.S_mo_403768.main := by
  exact OMA.X_mo_403768.main'
