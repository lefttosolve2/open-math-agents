import OMAStatements.S_mo_253876

/-!
Proof of MO 253876 (cf. https://mathoverflow.net/a/253877 by YCor and
https://mathoverflow.net/a/253879 by Jeff Strom, CC BY-SA 4.0).
Formal route: an embedded circle has empty interior, so both complementary components
contain antipodal pairs; joining them gives two antipodal paths that avoid each other
(and each other's antipodes), which an elementary winding (arg-sum) argument rules out.
-/

open OMA.S_mo_253876 Set ComplexConjugate Real

namespace OMAAux

instance factFinrank3 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

instance sphereLPC : LocallyPathConnectedSpace Sphere :=
  ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _

lemma re_pos_of_close {w w' : ℂ} (hw : w ≠ 0) (h : ‖w' - w‖ < ‖w‖) : 0 < (w' / w).re := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have e : w' / w = 1 + (w' - w) / w := by field_simp; ring
  have h1 : ‖(w' - w) / w‖ < 1 := by
    rw [norm_div, div_lt_one hn]; exact h
  have h2 := Complex.abs_re_le_norm ((w' - w) / w)
  rw [e, Complex.add_re, Complex.one_re]
  have := neg_abs_le ((w' - w) / w).re
  linarith

lemma winding (Z : ℝ × ℝ → ℂ) (hZ : Continuous Z) (h0 : ∀ p, Z p ≠ 0)
    (ha : ∀ s, Z (s, 1) = -Z (s, 0)) (hb : ∀ t, Z (1, t) = conj (Z (0, t))) : False := by
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0, 0), by simp [hK]⟩
  obtain ⟨p0, -, hp0⟩ := hKc.exists_isMinOn hKne (continuous_norm.comp hZ).continuousOn
  set m := ‖Z p0‖ with hm
  have hmpos : 0 < m := norm_pos_iff.mpr (h0 p0)
  have hmle : ∀ p ∈ K, m ≤ ‖Z p‖ := fun p hp => hp0 hp
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hZ.continuousOn) m hmpos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set n : ℕ := N + 1 with hn
  have hnpos : (0 : ℝ) < n := by positivity
  let t : ℕ → ℝ := fun k => k / n
  have ht : ∀ k, k ≤ n → t k ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    refine ⟨by positivity, ?_⟩
    show (k : ℝ) / n ≤ 1
    rw [div_le_one hnpos]; exact_mod_cast hk
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k < n, 0 < (Z (s, t (k + 1)) / Z (s, t k)).re := by
    intro s hs k hk
    apply re_pos_of_close (h0 _)
    have hd : dist (s, t (k + 1)) (s, t k) < δ := by
      rw [Prod.dist_eq, dist_self]
      simp only [t, Real.dist_eq]
      rw [max_eq_right (abs_nonneg _)]
      have : (↑(k + 1) : ℝ) / n - k / n = 1 / n := by push_cast; field_simp; ring
      rw [this, abs_of_pos (by positivity)]
      simpa [hn] using hN
    have := hU _ ⟨hs, ht (k + 1) hk⟩ _ ⟨hs, ht k hk.le⟩ hd
    rw [dist_eq_norm] at this
    exact lt_of_lt_of_le this (hmle _ ⟨hs, ht k hk.le⟩)
  let A : ℝ → ℝ := fun s => ∑ k ∈ Finset.range n, Complex.arg (Z (s, t (k + 1)) / Z (s, t k))
  -- angle fact
  have hang : ∀ s, (A s : Real.Angle) = π := by
    intro s
    have hind : ∀ j, j ≤ n → ((∑ k ∈ Finset.range j,
        Complex.arg (Z (s, t (k + 1)) / Z (s, t k)) : ℝ) : Real.Angle)
          = Complex.arg (Z (s, t j) / Z (s, 0)) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [t, div_self (h0 (s, 0))]
      | succ j ih =>
        intro hj
        rw [Finset.sum_range_succ, Real.Angle.coe_add, ih (by omega),
          ← Complex.arg_mul_coe_angle (div_ne_zero (h0 _) (h0 _)) (div_ne_zero (h0 _) (h0 _))]
        congr 2
        field_simp [h0 (s, t j), h0 (s, 0)]
    have := hind n le_rfl
    simp only [A]
    rw [this]
    have h1 : t n = 1 := by simp [t]
    rw [h1, ha s, neg_div, div_self (h0 _), Complex.arg_neg_one]
  -- symmetry
  have hsym : A 1 = -A 0 := by
    simp only [A]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hre := key 0 ⟨le_rfl, zero_le_one⟩ k hk
    rw [hb, hb, ← map_div₀, Complex.arg_conj]
    have : Complex.arg (Z (0, t (k + 1)) / Z (0, t k)) ≠ π := by
      rw [Ne, Complex.arg_eq_pi_iff]; intro h; linarith [h.1]
    rw [if_neg this]
  -- continuity
  have hcont : ContinuousOn A (Icc 0 1) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    refine tendsto_finsetSum (Finset.range n) (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    have hslit : Z (s, t (k + 1)) / Z (s, t k) ∈ Complex.slitPlane :=
      Or.inl (key s hs k hk)
    have h1 : ContinuousAt (fun s : ℝ => Z (s, t (k + 1)) / Z (s, t k)) s :=
      ContinuousAt.div (hZ.comp (Continuous.prodMk continuous_id continuous_const)).continuousAt
        (hZ.comp (Continuous.prodMk continuous_id continuous_const)).continuousAt (h0 _)
    exact ContinuousAt.comp (f := fun s : ℝ => Z (s, t (k + 1)) / Z (s, t k)) (Complex.continuousAt_arg hslit) h1
  have hiv := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (f := A)
    (by rwa [uIcc_of_le zero_le_one])
  have h0mem : (0 : ℝ) ∈ uIcc (A 0) (A 1) := by
    rw [hsym, mem_uIcc]
    rcases le_total 0 (A 0) with h | h
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨s, -, hs⟩ := hiv h0mem
  have := hang s
  rw [hs] at this
  exact Real.Angle.pi_ne_zero (by simpa using this.symm)

def dot3 (u w : Fin 3 → ℝ) : ℝ := u 0 * w 0 + u 1 * w 1 + u 2 * w 2

def det3 (g r d : Fin 3 → ℝ) : ℝ :=
  g 0 * (r 1 * d 2 - r 2 * d 1) - g 1 * (r 0 * d 2 - r 2 * d 0) + g 2 * (r 0 * d 1 - r 1 * d 0)

lemma par_of_dot (g d : Fin 3 → ℝ) (hg : dot3 g g = 1) (hd : dot3 d d = 1)
    (h : dot3 d g ^ 2 = 1) : d = g ∨ d = -g := by
  unfold dot3 at *
  set c := d 0 * g 0 + d 1 * g 1 + d 2 * g 2 with hc
  have hs : (d 0 - c * g 0) ^ 2 + (d 1 - c * g 1) ^ 2 + (d 2 - c * g 2) ^ 2 = 0 := by
    nlinarith
  have e0 : d 0 = c * g 0 := by nlinarith [sq_nonneg (d 0 - c * g 0), sq_nonneg (d 1 - c * g 1), sq_nonneg (d 2 - c * g 2)]
  have e1 : d 1 = c * g 1 := by nlinarith [sq_nonneg (d 0 - c * g 0), sq_nonneg (d 1 - c * g 1), sq_nonneg (d 2 - c * g 2)]
  have e2 : d 2 = c * g 2 := by nlinarith [sq_nonneg (d 0 - c * g 0), sq_nonneg (d 1 - c * g 1), sq_nonneg (d 2 - c * g 2)]
  have hc2 : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases hc2 with h1 | h1
  · left; funext i; fin_cases i <;> simp [e0, e1, e2, h1]
  · right; funext i; fin_cases i <;> simp [e0, e1, e2, h1]

lemma gram (g r d : Fin 3 → ℝ) (hg : dot3 g g = 1) (hr : dot3 r r = 1) (hd : dot3 d d = 1) :
    (dot3 d r - dot3 d g * dot3 r g) ^ 2 + det3 g r d ^ 2
      = (1 - dot3 r g ^ 2) * (1 - dot3 d g ^ 2) := by
  unfold dot3 det3 at *
  linear_combination
    ((r 0 * r 0 + r 1 * r 1 + r 2 * r 2) * (d 0 * d 0 + d 1 * d 1 + d 2 * d 2)
      - (d 0 * r 0 + d 1 * r 1 + d 2 * r 2) ^ 2) * hg
    + ((d 0 * d 0 + d 1 * d 1 + d 2 * d 2) - (d 0 * g 0 + d 1 * g 1 + d 2 * g 2) ^ 2) * hr
    + (1 - (r 0 * g 0 + r 1 * g 1 + r 2 * g 2) ^ 2) * hd

lemma paths_meet (G D : ℝ → Fin 3 → ℝ) (hG : Continuous G) (hD : Continuous D)
    (hGu : ∀ s, dot3 (G s) (G s) = 1) (hDu : ∀ t, dot3 (D t) (D t) = 1)
    (hG1 : G 1 = -G 0) (hD1 : D 1 = -D 0)
    (hne : ∀ s t, D t ≠ G s ∧ D t ≠ -G s) : False := by
  let Z : ℝ × ℝ → ℂ := fun p =>
    ((dot3 (D p.2) (D 0) - dot3 (D p.2) (G p.1) * dot3 (D 0) (G p.1) : ℝ) : ℂ)
      + ((det3 (G p.1) (D 0) (D p.2) : ℝ) : ℂ) * Complex.I
  apply winding Z
  · have c1 : ∀ i, Continuous fun p : ℝ × ℝ => G p.1 i :=
      fun i => (continuous_apply i).comp (hG.comp continuous_fst)
    have c2 : ∀ i, Continuous fun p : ℝ × ℝ => D p.2 i :=
      fun i => (continuous_apply i).comp (hD.comp continuous_snd)
    simp only [Z, dot3, det3]
    have := c1 0; have := c1 1; have := c1 2; have := c2 0; have := c2 1; have := c2 2
    fun_prop
  · intro p hp
    have hre : dot3 (D p.2) (D 0) - dot3 (D p.2) (G p.1) * dot3 (D 0) (G p.1) = 0 := by
      have := congrArg Complex.re hp; simpa [Z] using this
    have him : det3 (G p.1) (D 0) (D p.2) = 0 := by
      have := congrArg Complex.im hp; simpa [Z] using this
    have hgr := gram (G p.1) (D 0) (D p.2) (hGu _) (hDu _) (hDu _)
    rw [hre, him] at hgr
    have : (1 - dot3 (D 0) (G p.1) ^ 2) = 0 ∨ (1 - dot3 (D p.2) (G p.1) ^ 2) = 0 := by
      apply mul_eq_zero.mp; linarith
    rcases this with h | h
    · rcases par_of_dot (G p.1) (D 0) (hGu _) (hDu _) (by linarith) with h' | h'
      · exact (hne p.1 0).1 h'
      · exact (hne p.1 0).2 h'
    · rcases par_of_dot (G p.1) (D p.2) (hGu _) (hDu _) (by linarith) with h' | h'
      · exact (hne p.1 p.2).1 h'
      · exact (hne p.1 p.2).2 h'
  · intro s
    simp only [Z, hD1, dot3, det3, Pi.neg_apply]
    push_cast
    ring
  · intro t
    simp only [Z, hG1, dot3, det3, Pi.neg_apply]
    apply Complex.ext <;> simp <;> ring

lemma unit_eq_of_arg {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) (h : Complex.arg w = Complex.arg w') :
    w = w' := by
  rw [← Complex.norm_mul_exp_arg_mul_I w, ← Complex.norm_mul_exp_arg_mul_I w', hw, hw', h]

lemma slit_of_unit {w : ℂ} (hw : ‖w‖ = 1) (hne : w ≠ -1) : w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    have h2 : w.re ^ 2 = 1 := by
      have := Complex.sq_norm w
      rw [hw, Complex.normSq_apply, him] at this
      nlinarith
    have : w.re = 1 ∨ w.re = -1 := by
      have : (w.re - 1) * (w.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases this with h | h
    · linarith
    · exact absurd (Complex.ext (by simp [h]) (by simp [him])) hne
  · right; exact him

lemma no_square_in_circle (φ : ℝ × ℝ → Circle) (hφ : Continuous φ) (ε : ℝ) (hε : 0 < ε)
    (hinj : ∀ p q : ℝ × ℝ, |p.1| ≤ ε → |p.2| ≤ ε → |q.1| ≤ ε → |q.2| ≤ ε → φ p = φ q → p = q) :
    False := by
  set q0 : ℝ × ℝ := (0, -(ε / 2)) with hq0
  set ζ : ℂ := ((φ q0 : Circle) : ℂ) with hζ
  have hζn : ‖ζ‖ = 1 := by rw [hζ]; exact Circle.norm_coe _
  have hζ0 : -ζ ≠ 0 := by
    intro h; rw [neg_eq_zero] at h; rw [h] at hζn; simp at hζn
  let h : ℝ × ℝ → ℝ := fun p => Complex.arg ((φ p : ℂ) / -ζ)
  have hnorm : ∀ p, ‖(φ p : ℂ) / -ζ‖ = 1 := by
    intro p; rw [norm_div, norm_neg, hζn, Circle.norm_coe]; simp
  have hcont : ∀ p, p ≠ q0 → |p.1| ≤ ε → |p.2| ≤ ε → ContinuousAt h p := by
    intro p hp h1 h2
    have hne : (φ p : ℂ) / -ζ ≠ -1 := by
      intro he
      rw [div_eq_iff hζ0] at he
      have : (φ p : ℂ) = φ q0 := by rw [he, hζ]; ring
      exact hp (hinj p q0 h1 h2 (by simp [hq0]; linarith) (by simp only [hq0, abs_neg]; rw [abs_of_pos (by positivity : (0:ℝ) < ε / 2)]; linarith)
        (Subtype.ext this))
    have hs := slit_of_unit (hnorm p) hne
    have hc : Continuous fun p => (φ p : ℂ) / -ζ :=
      (continuous_subtype_val.comp hφ).div_const _
    exact ContinuousAt.comp (f := fun p => (φ p : ℂ) / -ζ) (Complex.continuousAt_arg hs)
      hc.continuousAt
  have hhinj : ∀ p q : ℝ × ℝ, |p.1| ≤ ε → |p.2| ≤ ε → |q.1| ≤ ε → |q.2| ≤ ε → h p = h q → p = q := by
    intro p q h1 h2 h3 h4 he
    apply hinj p q h1 h2 h3 h4
    have := unit_eq_of_arg (hnorm p) (hnorm q) he
    rw [div_left_inj' hζ0] at this
    exact Subtype.ext this
  let P1 : ℝ → ℝ × ℝ := fun t => (ε * (2 * t - 1), 0)
  let P2 : ℝ → ℝ × ℝ := fun t => (ε * (2 * t - 1), ε * (t * (1 - t)))
  have b1 : ∀ t ∈ Icc (0:ℝ) 1, |ε * (2 * t - 1)| ≤ ε := by
    intro t ht
    rw [abs_le]; constructor <;> nlinarith [ht.1, ht.2]
  have b2 : ∀ t ∈ Icc (0:ℝ) 1, |ε * (t * (1 - t))| ≤ ε := by
    intro t ht
    have h1 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have h2 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    rw [abs_le]; constructor <;> nlinarith
  have nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ ε * (t * (1 - t)) := fun t ht =>
    mul_nonneg hε.le (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  have hP1 : ContinuousOn (h ∘ P1) (Icc 0 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.comp (hcont _ ?_ (b1 t ht) (by simp [P1, hε.le]))
    · exact (Continuous.prodMk (by fun_prop) continuous_const).continuousAt
    · intro he; have := congrArg Prod.snd he; simp [P1, hq0] at this; linarith
  have hP2 : ContinuousOn (h ∘ P2) (Icc 0 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.comp (hcont _ ?_ (b1 t ht) (b2 t ht))
    · exact (Continuous.prodMk (by fun_prop) (by fun_prop)).continuousAt
    · intro he; have := congrArg Prod.snd he; simp only [P2, hq0] at this
      have := nn t ht; linarith
  have e10 : (h ∘ P1) 0 = (h ∘ P2) 0 := by simp [P1, P2]
  have e11 : (h ∘ P1) 1 = (h ∘ P2) 1 := by simp [P1, P2]
  have hab : (h ∘ P1) 0 ≠ (h ∘ P1) 1 := by
    intro he
    have := hhinj _ _ (b1 0 ⟨le_rfl, zero_le_one⟩) (by simp [P1, hε.le])
      (b1 1 ⟨zero_le_one, le_rfl⟩) (by simp [P1, hε.le]) he
    have := congrArg Prod.fst this; simp [P1] at this; linarith
  set α := (h ∘ P1) 0
  set β := (h ∘ P1) 1
  have hm : (α + β) / 2 ∈ uIcc α β := by
    rw [mem_uIcc]
    rcases le_total α β with hh | hh
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨t1, ht1, ht1e⟩ := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) (f := h ∘ P1)
    (by rwa [uIcc_of_le zero_le_one]) hm
  obtain ⟨t2, ht2, ht2e⟩ := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) (f := h ∘ P2)
    (by rwa [uIcc_of_le zero_le_one]) (by rw [← e10, ← e11]; exact hm)
  rw [uIcc_of_le zero_le_one] at ht1 ht2
  have heq := hhinj (P2 t2) (P1 t1) (b1 t2 ht2) (b2 t2 ht2) (b1 t1 ht1) (by simp [P1, hε.le])
    (by simp only [Function.comp] at ht1e ht2e; rw [ht1e, ht2e])
  have hz : ε * (t2 * (1 - t2)) = 0 := by
    have := congrArg Prod.snd heq; simpa [P1, P2] using this
  have : t2 = 0 ∨ t2 = 1 := by
    rcases mul_eq_zero.mp hz with h' | h'
    · exact absurd h' hε.ne'
    rcases mul_eq_zero.mp h' with h' | h'
    · left; exact h'
    · right; linarith
  have hne1 : (α + β) / 2 ≠ α := by intro h'; apply hab; linarith
  have hne2 : (α + β) / 2 ≠ β := by intro h'; apply hab; linarith
  rcases this with h' | h'
  · rw [h', ← e10] at ht2e; exact hne1 ht2e.symm
  · rw [h', ← e11] at ht2e; exact hne2 ht2e.symm

lemma chart_aux (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ = 1) (i j k : Fin 3) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hk : x k ≠ 0) :
    ∃ Ψ : ℝ × ℝ → Sphere, Continuous Ψ ∧ Function.Injective Ψ ∧ ((Ψ (0, 0) : Sphere) :
      EuclideanSpace ℝ (Fin 3)) = x := by
  let w : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    x + p.1 • EuclideanSpace.single i (1:ℝ) + p.2 • EuclideanSpace.single j (1:ℝ)
  have wk : ∀ p, w p k = x k := by intro p; simp [w, hik.symm, hjk.symm]
  have wi : ∀ p, w p i = x i + p.1 := by intro p; simp [w, hij.symm]
  have wj : ∀ p, w p j = x j + p.2 := by intro p; simp [w, hij]
  have wne : ∀ p, w p ≠ 0 := by
    intro p h; apply hk; rw [← wk p, h]; rfl
  have wn : ∀ p, ‖w p‖ ≠ 0 := fun p => norm_ne_zero_iff.mpr (wne p)
  have hwc : Continuous w := by fun_prop
  let Ψ0 : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => ‖w p‖⁻¹ • w p
  have hΨ0 : ∀ p, Ψ0 p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro p
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (wn p)]
  refine ⟨fun p => ⟨Ψ0 p, hΨ0 p⟩, ?_, ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact Continuous.smul ((hwc.norm).inv₀ wn) hwc
  · intro p q hpq
    have h := congrArg Subtype.val hpq
    simp only at h
    have hk' := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z k) h
    simp only [Ψ0, PiLp.smul_apply, wk, smul_eq_mul] at hk'
    have hn : ‖w p‖⁻¹ = ‖w q‖⁻¹ := mul_right_cancel₀ hk hk'
    have hi' := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) h
    have hj' := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z j) h
    simp only [Ψ0, PiLp.smul_apply, wi, wj, smul_eq_mul, hn] at hi' hj'
    have hq0 : ‖w q‖⁻¹ ≠ 0 := inv_ne_zero (wn q)
    have e1 := mul_left_cancel₀ hq0 hi'
    have e2 := mul_left_cancel₀ hq0 hj'
    exact Prod.ext (by linarith) (by linarith)
  · show ‖w (0,0)‖⁻¹ • w (0,0) = x
    have : w (0,0) = x := by simp [w]
    rw [this, hx]; simp

lemma chart (v : Sphere) :
    ∃ Ψ : ℝ × ℝ → Sphere, Continuous Ψ ∧ Function.Injective Ψ ∧ Ψ (0, 0) = v := by
  have hx : ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have : (v : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 ∨ (v : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 ∨
      (v : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 := by
    by_contra h
    push_neg at h
    have h2 : ‖(v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [h.1, h.2.1, h.2.2]
    rw [hx] at h2; norm_num at h2
  rcases this with h | h | h
  · obtain ⟨Ψ, h1, h2, h3⟩ := chart_aux _ hx 1 2 0 (by decide) (by decide) (by decide) h
    exact ⟨Ψ, h1, h2, Subtype.ext h3⟩
  · obtain ⟨Ψ, h1, h2, h3⟩ := chart_aux _ hx 0 2 1 (by decide) (by decide) (by decide) h
    exact ⟨Ψ, h1, h2, Subtype.ext h3⟩
  · obtain ⟨Ψ, h1, h2, h3⟩ := chart_aux _ hx 0 1 2 (by decide) (by decide) (by decide) h
    exact ⟨Ψ, h1, h2, Subtype.ext h3⟩


lemma empty_interior (c : Circle → Sphere) (hc : Topology.IsEmbedding c) (V : Set Sphere)
    (hVo : IsOpen V) (v : Sphere) (hv : v ∈ V) (hV : V ⊆ range c) : False := by
  obtain ⟨Ψ, hΨc, hΨi, hΨ0⟩ := chart v
  have hpre : IsOpen (Ψ ⁻¹' V) := hVo.preimage hΨc
  have h0 : ((0:ℝ), (0:ℝ)) ∈ Ψ ⁻¹' V := by simp [hΨ0, hv]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre _ h0
  set ε := r / 2 with hε
  have hεpos : 0 < ε := by positivity
  let cl : ℝ → ℝ := fun a => max (-ε) (min ε a)
  have clb : ∀ a, |cl a| ≤ ε := by
    intro a; rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have clid : ∀ a, |a| ≤ ε → cl a = a := by
    intro a ha; rw [abs_le] at ha
    simp only [cl]; rw [min_eq_right ha.2, max_eq_right ha.1]
  have clc : Continuous cl := by fun_prop
  let CL : ℝ × ℝ → ℝ × ℝ := fun p => (cl p.1, cl p.2)
  have inV : ∀ p, Ψ (CL p) ∈ V := by
    intro p
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, CL]
    constructor <;> linarith [clb p.1, clb p.2]
  let e := hc.toHomeomorph
  let φ : ℝ × ℝ → Circle := fun p => e.symm ⟨Ψ (CL p), hV (inV p)⟩
  apply no_square_in_circle φ _ ε hεpos
  · intro p q h1 h2 h3 h4 hpq
    have := congrArg e hpq
    simp only [φ, Homeomorph.apply_symm_apply, Subtype.mk.injEq] at this
    have := hΨi this
    simp only [CL, Prod.mk.injEq, clid _ h1, clid _ h2, clid _ h3, clid _ h4] at this
    exact Prod.ext this.1 this.2
  · apply e.symm.continuous.comp
    apply Continuous.subtype_mk
    exact hΨc.comp (by fun_prop)

def toF (x : Sphere) : Fin 3 → ℝ := fun i => (x : EuclideanSpace ℝ (Fin 3)) i

lemma toF_inj {x y : Sphere} (h : toF x = toF y) : x = y := by
  apply Subtype.ext; ext i; exact congrFun h i

lemma toF_neg (x : Sphere) : toF (-x) = -toF x := by
  funext i; simp [toF, coe_neg_sphere]

lemma toF_unit (x : Sphere) : dot3 (toF x) (toF x) = 1 := by
  have h1 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have h2 : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  simp only [dot3, toF]; linarith

lemma toF_cont : Continuous toF := by
  apply continuous_pi; intro i
  exact (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

end OMAAux


open OMAAux in
theorem OMA.solution : type_of% @OMA.S_mo_253876.main := by
  intro c hc p hp q hq A B hAB hUn
  by_contra hneg
  push_neg at hneg
  have hCc : IsClosed (range c) := (isCompact_range hc.continuous).isClosed
  have hUo : IsOpen (range c)ᶜ := hCc.isOpen_compl
  have hAo : IsOpen A := hUo.connectedComponentIn
  have hBo : IsOpen B := hUo.connectedComponentIn
  have hpA : p ∈ A := mem_connectedComponentIn hp
  have hqB : q ∈ B := mem_connectedComponentIn hq
  have hdisj : ∀ x, x ∈ A → x ∈ B → False := by
    intro x hxA hxB
    apply hAB
    show connectedComponentIn (range c)ᶜ p = connectedComponentIn (range c)ᶜ q
    rw [connectedComponentIn_eq hxA, connectedComponentIn_eq hxB]
  have hmemU : ∀ x, x ∉ range c → x ∈ A ∨ x ∈ B := by
    intro x hx
    have : x ∈ A ∪ B := by rw [hUn]; exact hx
    exact this
  -- Step 1
  have h1 : ∃ a ∈ A, -a ∈ A := by
    by_contra h
    push_neg at h
    apply empty_interior c hc (Neg.neg ⁻¹' A) (hAo.preimage continuous_neg) (-p)
      (by simp [hpA])
    intro x hx
    simp only [mem_preimage] at hx
    by_contra hxc
    rcases hmemU x hxc with h' | h'
    · exact h (-x) hx (by simpa using h')
    · exact hneg (-x) hx (by simpa using h')
  have h2 : ∃ b ∈ B, -b ∈ B := by
    by_contra h
    push_neg at h
    apply empty_interior c hc (Neg.neg ⁻¹' B) (hBo.preimage continuous_neg) (-q)
      (by simp [hqB])
    intro x hx
    simp only [mem_preimage] at hx
    by_contra hxc
    rcases hmemU x hxc with h' | h'
    · exact hneg x h' hx
    · exact h (-x) hx (by simpa using h')
  obtain ⟨a, haA, haA'⟩ := h1
  obtain ⟨b, hbB, hbB'⟩ := h2
  have hApc : IsPathConnected A :=
    (hAo.isConnected_iff_isPathConnected).mp
      ⟨⟨p, hpA⟩, isPreconnected_connectedComponentIn⟩
  have hBpc : IsPathConnected B :=
    (hBo.isConnected_iff_isPathConnected).mp
      ⟨⟨q, hqB⟩, isPreconnected_connectedComponentIn⟩
  have jA := hApc.joinedIn a haA (-a) haA'
  have jB := hBpc.joinedIn b hbB (-b) hbB'
  set γ := jA.somePath
  set δ := jB.somePath
  have γmem : ∀ s, γ.extend s ∈ A := by
    intro s
    exact jA.somePath_mem _
  have δmem : ∀ s, δ.extend s ∈ B := by
    intro s
    exact jB.somePath_mem _
  apply paths_meet (fun s => toF (γ.extend s)) (fun s => toF (δ.extend s))
    (toF_cont.comp γ.continuous_extend) (toF_cont.comp δ.continuous_extend)
    (fun s => toF_unit _) (fun s => toF_unit _)
  · simp [toF_neg]
  · simp [toF_neg]
  · intro s t
    constructor
    · intro h
      exact hdisj _ (γmem s) (by rw [← toF_inj h]; exact δmem t)
    · intro h
      rw [← toF_neg] at h
      exact hneg _ (γmem s) (by rw [← toF_inj h]; exact δmem t)
