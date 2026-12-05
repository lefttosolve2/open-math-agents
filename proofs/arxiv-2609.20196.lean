import OMAStatements.S_arxiv_2609_20196
import Mathlib

/-!
Let g(h) = f(perturb x h). For j large (j at least N and j > i) the transposition of i and j fixes
x and moves two indices, and it carries perturb x (z coord i) to perturb x (z coord j); for z
small the first point lies in X, so permutation invariance gives g(z coord i) = g(z coord j) near
z = 0. Differentiating along the two lines gives D x (coord j) = D x (coord i) =: L. The sum v_m
of m such coordinate vectors has sup norm at most 1 and D x v_m = m L, so m |L| <= ‖D x‖ for all m,
and L = 0.
-/

open OMA.S_arxiv_2609_20196 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20196.main := by
  intro X f D hbox hperm hhol x hx c hc i hxi
  obtain ⟨N, hN⟩ := hc
  obtain ⟨-, hg⟩ := hhol x hx
  obtain ⟨r, hr, hball⟩ := hbox x hx
  have hcoord : ∀ k t : ℕ, (coord k).val t = if t = k then 1 else 0 := fun _ _ => rfl
  have hsm : ∀ (z : ℂ) (h : c00) (t : ℕ), (z • h).val t = z * h.val t := fun _ _ _ => rfl
  have hderiv : ∀ k : ℕ,
      HasDerivAt (fun z : ℂ => f (perturb x (z • coord k))) (D x (coord k)) 0 := by
    intro k
    have h0 : HasFDerivAt (fun h : c00 => f (perturb x h)) (D x) ((0 : ℂ) • coord k) := by
      rw [zero_smul]
      exact hg
    have hf : HasDerivAt (fun y : ℂ => id y • coord k) ((1 : ℂ) • coord k) 0 :=
      (hasDerivAt_id (0 : ℂ)).smul_const (coord k)
    have := HasFDerivAt.comp_hasDerivAt (x := (0 : ℂ)) (f := fun y : ℂ => id y • coord k)
      (hl := h0) (hf := hf)
    rw [one_smul] at this
    exact this
  have hstep : ∀ j : ℕ, N ≤ j → i < j → D x (coord j) = D x (coord i) := by
    intro j hjN hij
    have hji : j ≠ i := by omega
    have hij' : i ≠ j := by omega
    have hxj : x j = c := hN j hjN
    have hfin : Set.Finite {t | Equiv.swap i j t ≠ t} := by
      refine (Set.toFinite ({i, j} : Set ℕ)).subset ?_
      intro t ht
      by_contra hcon
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcon
      exact ht (Equiv.swap_apply_of_ne_of_ne hcon.1 hcon.2)
    have hcont : Filter.Tendsto (fun z : ℂ => z • coord i) (nhds 0) (nhds 0) := by
      have hcf : Continuous fun z : ℂ => z • coord i := by fun_prop
      exact hcf.tendsto' 0 0 (zero_smul _ _)
    have hev : (fun z : ℂ => f (perturb x (z • coord j))) =ᶠ[nhds 0]
        (fun z : ℂ => f (perturb x (z • coord i))) := by
      filter_upwards [hcont.eventually (Metric.ball_mem_nhds (0 : c00) hr)] with z hz
      rw [dist_zero_right] at hz
      have hmem := hball _ hz
      have hcomp : perturb x (z • coord i) ∘ Equiv.swap i j = perturb x (z • coord j) := by
        funext t
        show x (Equiv.swap i j t) + (z • coord i).val (Equiv.swap i j t) =
          x t + (z • coord j).val t
        rw [hsm, hsm, hcoord, hcoord]
        by_cases hti : t = i
        · rw [hti, Equiv.swap_apply_left]
          simp [hji, hij', hxj, hxi]
        · by_cases htj : t = j
          · rw [htj, Equiv.swap_apply_right]
            simp [hxj, hxi]
          · rw [Equiv.swap_apply_of_ne_of_ne hti htj]
            simp [hti, htj]
      show f (perturb x (z • coord j)) = f (perturb x (z • coord i))
      rw [← hcomp]
      exact (hperm _ hmem (Equiv.swap i j) hfin).2
    exact (hderiv j).unique ((hderiv i).congr_of_eventuallyEq hev)
  obtain ⟨M, hMN, hMi⟩ : ∃ M : ℕ, N ≤ M ∧ i + 1 ≤ M :=
    ⟨max N (i + 1), le_max_left _ _, le_max_right _ _⟩
  let v : ℕ → c00 := fun m =>
    Nat.rec (motive := fun _ => c00) 0 (fun k acc => acc + coord (M + k)) m
  have hvt : ∀ m t : ℕ, (v m).val t = if M ≤ t ∧ t < M + m then 1 else 0 := by
    intro m t
    induction m with
    | zero =>
      rw [if_neg (show ¬ (M ≤ t ∧ t < M + 0) by omega)]
      rfl
    | succ m ih =>
      show (v m).val t + (coord (M + m)).val t = _
      rw [ih, hcoord]
      by_cases h1 : t = M + m
      · rw [if_pos h1, if_neg (show ¬ (M ≤ t ∧ t < M + m) by omega),
          if_pos (show M ≤ t ∧ t < M + (m + 1) by omega)]
        simp
      · by_cases h2 : M ≤ t ∧ t < M + m
        · rw [if_neg h1, if_pos h2, if_pos (show M ≤ t ∧ t < M + (m + 1) by omega)]
          simp
        · rw [if_neg h1, if_neg h2, if_neg (show ¬ (M ≤ t ∧ t < M + (m + 1)) by omega)]
          simp
  have hv : ∀ m : ℕ, ‖v m‖ ≤ 1 := by
    intro m
    show ‖(v m).val‖ ≤ 1
    rw [BoundedContinuousFunction.norm_le zero_le_one]
    intro t
    rw [hvt]
    split_ifs <;> simp
  have hDv : ∀ m : ℕ, D x (v m) = (m : ℂ) * D x (coord i) := by
    intro m
    induction m with
    | zero =>
      show D x 0 = _
      simp
    | succ m ih =>
      show D x (v m + coord (M + m)) = _
      rw [map_add, ih, hstep (M + m) (by omega) (by omega), Nat.cast_succ]
      ring
  have hbound : ∀ m : ℕ, (m : ℝ) * ‖D x (coord i)‖ ≤ ‖D x‖ := by
    intro m
    calc (m : ℝ) * ‖D x (coord i)‖ = ‖D x (v m)‖ := by simp [hDv]
      _ ≤ ‖D x‖ * ‖v m‖ := (D x).le_opNorm _
      _ ≤ ‖D x‖ * 1 := mul_le_mul_of_nonneg_left (hv m) (D x).opNorm_nonneg
      _ = ‖D x‖ := mul_one _
  by_contra hL
  have hpos : 0 < ‖D x (coord i)‖ := norm_pos_iff.mpr hL
  obtain ⟨m, hm⟩ := exists_nat_gt (‖D x‖ / ‖D x (coord i)‖)
  have := hbound m
  rw [div_lt_iff₀ hpos] at hm
  linarith
