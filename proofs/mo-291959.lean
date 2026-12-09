import OMAStatements.S_mo_291959
open OMA.S_mo_291959 Matrix

lemma OMA.huber_le_aux {γ t p q : ℝ} (hγ : 0 < γ) (h1 : -p - q ≤ t) (h2 : t ≤ p + q)
    (hp0 : 0 ≤ p) (hpγ : p ≤ γ) (hq : 0 ≤ q) :
    huber γ t ≤ (1 / (2 * γ)) * (p * p) + q := by
  have hat : |t| ≤ p + q := abs_le.mpr ⟨by linarith, h2⟩
  have h2γ : 0 < 2 * γ := by linarith
  unfold huber
  split_ifs with h
  · rw [div_le_iff₀ h2γ]
    have : t ^ 2 = |t| * |t| := by rw [abs_mul_abs_self]; ring
    have ha0 : 0 ≤ |t| := abs_nonneg t
    have key : (1 / (2 * γ)) * (p * p) * (2 * γ) = p * p := by field_simp
    rw [add_mul, key, this]
    rcases le_total |t| p with hle | hle
    · nlinarith
    · nlinarith
  · have key : (1 / (2 * γ)) * (p * p) = p * p / (2 * γ) := by ring
    rw [key]
    have : γ / 2 ≤ p * p / (2 * γ) + (γ - p) := by
      rw [div_add' _ _ _ (ne_of_gt h2γ), le_div_iff₀ h2γ]
      nlinarith [sq_nonneg (p - γ)]
    linarith

lemma OMA.huber_eq_aux {γ t : ℝ} (hγ : 0 < γ) :
    huber γ t = (1 / (2 * γ)) * (min |t| γ * min |t| γ) + (max (|t| - γ) 0 - γ / 2) + γ / 2 := by
  unfold huber
  split_ifs with h
  · rw [min_eq_left h.le, max_eq_right (by linarith)]
    have : |t| * |t| = t ^ 2 := by rw [abs_mul_abs_self]; ring
    rw [this]; ring
  · replace h := not_lt.mp h
    rw [min_eq_right h, max_eq_left (by linarith)]
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_291959.main := by
  intro m n A b γ α hγ hα x
  -- lower bound: every feasible point costs at least the Huber objective minus m γ / 2
  have lower : ∀ xp xm p q, qpFeasible A b γ xp xm p q →
      huberObj A b γ α (xp - xm) - ∑ _i : Fin m, γ / 2 ≤ qpObj γ α xp xm p q := by
    intro xp xm p q ⟨hr, hp, hq, hxp, hxm⟩
    unfold huberObj qpObj
    have h1 : ∑ i, huber γ ((b - A *ᵥ (xp - xm)) i) ≤
        ∑ i, ((1 / (2 * γ)) * (p i * p i) + q i) :=
      Finset.sum_le_sum fun i _ =>
        OMA.huber_le_aux hγ (hr i).1 (hr i).2 (hp i).1 (hp i).2 (hq i)
    have h2 : ∑ j, |(xp - xm) j| ≤ ∑ j, (xp j + xm j) :=
      Finset.sum_le_sum fun j _ => by
        simp only [Pi.sub_apply]
        rw [abs_le]; constructor <;> linarith [hxp j, hxm j]
    have h3 := mul_le_mul_of_nonneg_left h2 hα
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    rw [Finset.sum_sub_distrib]
    linarith
  -- attainment: the canonical feasible point of y costs exactly that
  have attain : ∀ y : Fin n → ℝ, ∃ xp xm p q, y = xp - xm ∧ qpFeasible A b γ xp xm p q ∧
      qpObj γ α xp xm p q = huberObj A b γ α y - ∑ _i : Fin m, γ / 2 := by
    intro y
    refine ⟨fun j => max (y j) 0, fun j => max (-y j) 0,
      fun i => min |(b - A *ᵥ y) i| γ, fun i => max (|(b - A *ᵥ y) i| - γ) 0, ?_, ?_, ?_⟩
    · funext j
      simp only [Pi.sub_apply]
      rcases le_total (y j) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · have hy : (fun j => max (y j) 0) - (fun j => max (-y j) 0) = y := by
        funext j
        simp only [Pi.sub_apply]
        rcases le_total (y j) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      unfold qpFeasible
      rw [hy]
      refine ⟨fun i => ?_, fun i => ⟨le_min (abs_nonneg _) hγ.le, min_le_right _ _⟩,
        fun i => le_max_right _ _, fun j => le_max_right _ _, fun j => le_max_right _ _⟩
      set r := (b - A *ᵥ y) i
      have hpq : |r| ≤ min |r| γ + max (|r| - γ) 0 := by
        rcases le_total |r| γ with h | h
        · rw [min_eq_left h]; linarith [le_max_right (|r| - γ) 0]
        · rw [min_eq_right h]; linarith [le_max_left (|r| - γ) 0]
      have := abs_le.mp hpq
      constructor <;> linarith [neg_abs_le r, le_abs_self r]
    · unfold qpObj huberObj
      have e1 : ∑ i, huber γ ((b - A *ᵥ y) i) =
          ∑ i, ((1 / (2 * γ)) * (min |(b - A *ᵥ y) i| γ * min |(b - A *ᵥ y) i| γ) +
            (max (|(b - A *ᵥ y) i| - γ) 0 - γ / 2) + γ / 2) :=
        Finset.sum_congr rfl fun i _ => OMA.huber_eq_aux hγ
      have e2 : ∑ j, |y j| = ∑ j, (max (y j) 0 + max (-y j) 0) :=
        Finset.sum_congr rfl fun j _ => by
          rcases le_total (y j) 0 with h | h
          · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
          · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      rw [e1, e2]
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_sub_distrib]
      ring
  constructor
  · intro hmin
    obtain ⟨xp, xm, p, q, hx, hf, hobj⟩ := attain x
    refine ⟨xp, xm, p, q, hx, hf, fun xp' xm' p' q' hf' => ?_⟩
    have := lower xp' xm' p' q' hf'
    have := hmin (xp' - xm')
    linarith
  · rintro ⟨xp, xm, p, q, hx, hf, hopt⟩ y
    obtain ⟨yp, ym, py, qy, -, hfy, hobjy⟩ := attain y
    have h1 := lower xp xm p q hf
    have h2 := hopt yp ym py qy hfy
    rw [← hx] at h1
    linarith
