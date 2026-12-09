import OMAStatements.S_mo_377498

open MeasureTheory Set
open OMA.S_mo_377498

lemma OMA.stopped_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (B : WienerPair P d) (U V : Ω → ℝ) (sU : Stopping B.F U) (sV : Stopping B.F V)
    (iU : Integrable U P) (iV : Integrable V P) (a b : ℝ) (j : Fin d) :
    (∫ ω, |U ω - V ω| ∂P) ≤
      ∫ ω, (rot B.W B.Z a (U ω) ω j - rot B.W B.Z b (V ω) ω j)^2 ∂P := by
  let X := fun ω => rot B.W B.Z a (U ω) ω j
  let Y := fun ω => rot B.W B.Z b (V ω) ω j
  obtain ⟨iXX, eXX⟩ := B.isometry a a U U sU sU iU iU j
  obtain ⟨iYY, eYY⟩ := B.isometry b b V V sV sV iV iV j
  obtain ⟨iXY, eXY⟩ := B.isometry a b U V sU sV iU iV j
  change Integrable (fun ω => X ω * X ω) P at iXX
  change Integrable (fun ω => Y ω * Y ω) P at iYY
  change Integrable (fun ω => X ω * Y ω) P at iXY
  change (∫ ω, X ω * X ω ∂P) = _ at eXX
  change (∫ ω, Y ω * Y ω ∂P) = _ at eYY
  change (∫ ω, X ω * Y ω ∂P) = _ at eXY
  simp only [sub_self, Real.cos_zero, one_mul, min_self] at eXX eYY
  have iM : Integrable (fun ω => min (U ω) (V ω)) P := iU.inf iV
  have nM : 0 ≤ ∫ ω, min (U ω) (V ω) ∂P := integral_nonneg (fun ω => le_min (sU.1 ω) (sV.1 ω))
  have iA : Integrable (fun ω => U ω + V ω) P := iU.add iV
  have iQ : Integrable (fun ω => X ω * X ω + Y ω * Y ω) P := iXX.add iYY
  have eL : (∫ ω, |U ω - V ω| ∂P) =
      (∫ ω, U ω ∂P) + (∫ ω, V ω ∂P) - 2 * ∫ ω, min (U ω) (V ω) ∂P := by
    calc
      _ = ∫ ω, (U ω + V ω - 2 * min (U ω) (V ω)) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with ω
        rcases le_total (U ω) (V ω) with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
          ring
        · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
          ring
      _ = _ := by rw [integral_sub iA (iM.const_mul 2), integral_add iU iV, integral_const_mul]
  have eR : (∫ ω, (X ω - Y ω)^2 ∂P) =
      (∫ ω, U ω ∂P) + (∫ ω, V ω ∂P) - 2 * (Real.cos (a-b) * ∫ ω, min (U ω) (V ω) ∂P) := by
    calc
      _ = ∫ ω, (X ω * X ω + Y ω * Y ω - 2 * (X ω * Y ω)) ∂P := by
        apply integral_congr_ae
        filter_upwards [] with ω
        ring
      _ = _ := by
        rw [integral_sub iQ (iXY.const_mul 2), integral_add iXX iYY,
          integral_const_mul, eXX, eYY, eXY]
  change _ ≤ ∫ ω, (X ω - Y ω)^2 ∂P
  rw [eL, eR]
  have h := mul_le_mul_of_nonneg_right (Real.cos_le_one (a-b)) nM
  rw [one_mul] at h
  linarith

lemma OMA.stopped_same {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (T : ℝ → Ω → ℝ) (iT : ∀ a, Integrable (T a) P) (C : ℝ)
    (bound : ∀ a h : ℝ, 0 < h → h ≤ 1 → (∫ ω, |T (a+h) ω - T a ω| ∂P) ≤ C*h^2)
    (x : ℝ) (hx : 0 < x) : ∀ᵐ ω ∂P, T x ω = T 0 ω := by
  let D (a b : ℝ) := ∫ ω, |T a ω - T b ω| ∂P
  have iD (a b : ℝ) : Integrable (fun ω => |T a ω - T b ω|) P := ((iT a).sub (iT b)).abs
  have tri (a b c : ℝ) : D a c ≤ D a b + D b c := by
    unfold D
    rw [← integral_add (iD a b) (iD b c)]
    apply integral_mono (iD a c) ((iD a b).add (iD b c))
    intro ω
    change |T a ω - T c ω| ≤ |T a ω - T b ω| + |T b ω - T c ω|
    rw [← sub_add_sub_cancel (T a ω) (T b ω) (T c ω)]
    exact abs_add_le _ _
  have partition (h : ℝ) (hh : 0 < h) (h1 : h ≤ 1) (n : ℕ) :
      D ((n : ℝ)*h) 0 ≤ (n : ℝ)*(C*h^2) := by
    induction n with
    | zero => simp [D]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have step : D ((n : ℝ)*h+h) ((n : ℝ)*h) ≤ C*h^2 := bound _ h hh h1
      linarith [tri ((n : ℝ)*h+h) ((n : ℝ)*h) 0]
  have dn : 0 ≤ D x 0 := integral_nonneg (fun ω => abs_nonneg _)
  have dz : D x 0 = 0 := by
    by_contra! ne
    have dp := lt_of_le_of_ne dn (Ne.symm ne)
    obtain ⟨n, hn⟩ := exists_nat_gt (max x (C*x^2 / D x 0))
    have hnx : x < (n : ℝ) := (le_max_left _ _).trans_lt hn
    have hnd : C*x^2 / D x 0 < (n : ℝ) := (le_max_right _ _).trans_lt hn
    have np : 0 < (n : ℝ) := hx.trans hnx
    have h := partition (x/(n : ℝ)) (div_pos hx np) ((div_le_one np).mpr hnx.le) n
    have lhs : (n : ℝ)*(x/(n : ℝ)) = x := by field_simp [np.ne'] <;> ring
    have rhs : (n : ℝ)*(C*(x/(n : ℝ))^2) = C*x^2/(n : ℝ) := by field_simp [np.ne'] <;> ring
    rw [lhs, rhs] at h
    exact (not_lt_of_ge ((le_div_iff₀ np).mp h)) (by simpa [mul_comm] using (div_lt_iff₀ dp).mp hnd)
  have az := (integral_eq_zero_iff_of_nonneg (fun ω => abs_nonneg (T x ω - T 0 ω)) (iD x 0)).mp dz
  filter_upwards [az] with ω hω
  exact sub_eq_zero.mp (abs_eq_zero.mp hω)

lemma OMA.stopped_different {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (B : WienerPair P d) (T : ℝ → Ω → ℝ)
    (hit : ∀ a, ∀ᵐ ω ∂P, IsLeast {t | 0 ≤ t ∧ ‖rot B.W B.Z a t ω‖ = 1} (T a ω))
    (eq : ∀ᵐ ω ∂P, T (Real.pi / 2) ω = T 0 ω) : False := by
  have avoid : ∀ᵐ ω ∂P, ¬ (1 < ‖B.W 1 ω‖ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖B.Z t ω‖ < 1) := by
    filter_upwards [B.starts, B.paths, hit 0, hit (Real.pi / 2), eq] with ω start path h0 hp he hs
    have e0 (t : ℝ) : rot B.W B.Z 0 t ω = B.W t ω := by simp [rot]
    have ep (t : ℝ) : rot B.W B.Z (Real.pi / 2) t ω = B.Z t ω := by simp [rot]
    have hmem : (1 : ℝ) ∈ Icc (‖B.W 0 ω‖) (‖B.W 1 ω‖) := by
      rw [start, norm_zero]
      exact ⟨zero_le_one, hs.1.le⟩
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc zero_le_one path.norm hmem
    have hT : T 0 ω ≤ t := h0.2 (show 0 ≤ t ∧ ‖rot B.W B.Z 0 t ω‖ = 1 from ⟨ht.1, by rw [e0]; exact ht'⟩)
    have hpos : 0 ≤ T 0 ω := h0.1.1
    have hn : ‖rot B.W B.Z (Real.pi / 2) (T (Real.pi / 2) ω) ω‖ = 1 := hp.1.2
    rw [he, ep] at hn
    exact (hs.2 (T 0 ω) ⟨hpos, hT.trans ht.2⟩).ne hn
  apply B.supportEvent
  simpa only [ae_iff, not_not] using avoid

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377498.main) := by
  rintro ⟨Ω, mΩ, P, pP, d, B, T, hd, stop, int, hit, sob⟩
  let j : Fin d := ⟨0, hd⟩
  obtain ⟨C, _, hC⟩ := sob j
  apply OMA.stopped_different B T hit
  apply OMA.stopped_same T int C _ (Real.pi / 2) (by positivity)
  intro a h hh h1
  exact (OMA.stopped_le B _ _ (stop (a+h)) (stop a) (int (a+h)) (int a) (a+h) a j).trans (hC a h hh h1)
