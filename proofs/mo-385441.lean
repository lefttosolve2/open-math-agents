import OMAStatements.S_mo_385441

open Set Metric MeasureTheory

namespace OMA.S_mo_385441

lemma avg_lemma {n : ℕ} (T U : Set (EuclideanSpace ℝ (Fin n)))
    (hT : MeasurableSet T) (hU : MeasurableSet U) (hTU' : T ⊆ U) (s : ℝ) (E : ENNReal)
    (hTU : ∀ y z, z ∈ T → dist z y < s → y ∈ U)
    (hq : ∀ y ∈ T, volume (T ∩ ball y s) + E ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) s)) :
    volume T * volume (ball (0 : EuclideanSpace ℝ (Fin n)) s) + E * volume T
      ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) s) * volume U := by
  set B := volume (ball (0 : EuclideanSpace ℝ (Fin n)) s)
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    {p | p.2 ∈ T ∧ dist p.2 p.1 < s}
  have hS : MeasurableSet S :=
    (hT.preimage measurable_snd).inter
      (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have h1 : (volume.prod volume) S = ∫⁻ y, volume (T ∩ ball y s) := by
    rw [Measure.prod_apply hS]; rfl
  have h2 : (volume.prod volume) S = ∫⁻ z, T.indicator (fun _ => B) z := by
    rw [Measure.prod_apply_symm hS]
    congr 1
    funext z
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]
      have : ((fun x => (x, z)) ⁻¹' S) = ball z s := by
        ext y; simp [S, hz, mem_ball, dist_comm]
      rw [this, Measure.addHaar_ball_center]
    · rw [indicator_of_notMem hz]
      have : ((fun x => (x, z)) ⁻¹' S) = ∅ := by
        ext y; simp [S, hz]
      rw [this, measure_empty]
  rw [lintegral_indicator_const hT] at h2
  have h3 : ∫⁻ y, (volume (T ∩ ball y s) + T.indicator (fun _ => E) y)
      ≤ ∫⁻ y, U.indicator (fun _ => B) y := by
    apply lintegral_mono
    intro y
    beta_reduce
    by_cases hy : y ∈ T
    · rw [indicator_of_mem hy, indicator_of_mem (hTU' hy)]
      exact hq y hy
    · rw [indicator_of_notMem hy, add_zero]
      by_cases hyU : y ∈ U
      · rw [indicator_of_mem hyU]
        calc volume (T ∩ ball y s) ≤ volume (ball y s) := measure_mono inter_subset_right
          _ = B := Measure.addHaar_ball_center _ _ _
      · rw [indicator_of_notMem hyU]
        have : T ∩ ball y s = ∅ := by
          ext z
          simp only [mem_inter_iff, mem_ball, mem_empty_iff_false, iff_false, not_and]
          intro hz hd
          exact hyU (hTU y z hz hd)
        rw [this, measure_empty]
  rw [lintegral_add_right _ ((measurable_const).indicator hT), lintegral_indicator_const hT,
    lintegral_indicator_const hU, ← h1, h2] at h3
  calc volume T * B + E * volume T = B * volume T + E * volume T := by rw [mul_comm]
    _ ≤ B * volume U := h3

lemma ball_sub_compl {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (hD : IsOpen D)
    (y : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (hy : y ∉ D) (hρ : 0 < ρ)
    (hF : ∀ z ∈ ball y ρ, z ∉ frontier D) : ball y ρ ⊆ Dᶜ := by
  intro w hw hwD
  have hpre : IsPreconnected (ball y ρ) := (convex_ball y ρ).isPreconnected
  have hyI : y ∈ interior Dᶜ := by
    have h := hF y (mem_ball_self hρ)
    have : y ∈ (frontier D)ᶜ := h
    rw [compl_frontier_eq_union_interior] at this
    rcases this with h1 | h1
    · exact absurd (interior_subset h1) hy
    · exact h1
  have hsub : ball y ρ ⊆ D ∪ interior Dᶜ := by
    intro u hu
    have : u ∈ (frontier D)ᶜ := hF u hu
    rw [compl_frontier_eq_union_interior, hD.interior_eq] at this
    exact this
  obtain ⟨u, _, hu1, hu2⟩ := hpre D (interior Dᶜ) hD isOpen_interior hsub ⟨w, hw, hwD⟩ ⟨y, mem_ball_self hρ, hyI⟩
  exact (interior_subset hu2) hu1


def Nb {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ z ∈ F, ball z t

lemma mem_Nb {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} {t : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ Nb F t ↔ ∃ z ∈ F, dist y z < t := by
  simp [Nb, mem_ball]

lemma Nb_open {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ) : IsOpen (Nb F t) :=
  isOpen_biUnion (fun _ _ => isOpen_ball)

lemma Nb_mono {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) {t t' : ℝ} (h : t ≤ t') :
    Nb F t ⊆ Nb F t' := by
  intro y hy
  obtain ⟨z, hz, hd⟩ := mem_Nb.1 hy
  exact mem_Nb.2 ⟨z, hz, lt_of_lt_of_le hd h⟩

lemma Nb_sub {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (x0 : EuclideanSpace ℝ (Fin n))
    (r0 : ℝ) (hF : F ⊆ ball x0 r0) (t : ℝ) : Nb F t ⊆ ball x0 (r0 + t) := by
  intro y hy
  obtain ⟨z, hz, hd⟩ := mem_Nb.1 hy
  have := hF hz
  rw [mem_ball] at this ⊢
  linarith [dist_triangle y z x0]

lemma Nb_fin {n : ℕ} (F : Set (EuclideanSpace ℝ (Fin n))) (x0 : EuclideanSpace ℝ (Fin n))
    (r0 : ℝ) (hF : F ⊆ ball x0 r0) (t : ℝ) : volume (Nb F t) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (Nb_sub F x0 r0 hF t))

lemma step_lemma {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (hD : IsOpen D) (a R : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (hcork : ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → r ≤ R → ∃ y, ball y (a * r) ⊆ ball x r ∩ D)
    (F : Set (EuclideanSpace ℝ (Fin n))) (hF : F ⊆ frontier D)
    (x0 : EuclideanSpace ℝ (Fin n)) (r0 : ℝ) (hFb : F ⊆ ball x0 r0)
    (t : ℝ) (ht : 0 < t) (htR : t / 3 ≤ R) :
    (1 + (a / 4) ^ n) * volume.real (Nb F (a * (t / 3) / 2)) ≤ volume.real (Nb F t) := by
  set s := t / 3 with hs_def
  have hs : 0 < s := by positivity
  set T := Nb F (a * s / 2)
  set U := Nb F (a * s / 2 + 2 * s)
  set E := volume (ball (0 : EuclideanSpace ℝ (Fin n)) (a * s / 2))
  set B := volume (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s))
  have hTU' : T ⊆ U := Nb_mono F (by nlinarith)
  have hTU : ∀ y z, z ∈ T → dist z y < 2 * s → y ∈ U := by
    intro y z hz hd
    obtain ⟨z', hz', hd'⟩ := mem_Nb.1 hz
    refine mem_Nb.2 ⟨z', hz', ?_⟩
    have := dist_triangle y z z'
    rw [dist_comm] at hd
    linarith
  have hq : ∀ y ∈ T, volume (T ∩ ball y (2 * s)) + E ≤ B := by
    intro y hy
    obtain ⟨z, hz, hd⟩ := mem_Nb.1 hy
    obtain ⟨w, hw⟩ := hcork z (hF hz) s hs htR
    have hdisj : Disjoint (T ∩ ball y (2 * s)) (ball w (a * s / 2)) := by
      rw [Set.disjoint_left]
      intro u hu hu2
      obtain ⟨z'', hz'', hd''⟩ := mem_Nb.1 hu.1
      have h1 : z'' ∈ ball w (a * s) := by
        rw [mem_ball] at hu2 ⊢
        have := dist_triangle z'' u w
        rw [dist_comm] at hd''
        linarith
      have h2 : z'' ∈ D := (hw h1).2
      have h3 := (hF hz'').2
      rw [hD.interior_eq] at h3
      exact h3 h2
    have hsub : (T ∩ ball y (2 * s)) ∪ ball w (a * s / 2) ⊆ ball y (2 * s) := by
      apply union_subset inter_subset_right
      intro u hu
      have h1 : u ∈ ball w (a * s) := by
        rw [mem_ball] at hu ⊢; nlinarith
      have h2 := (hw h1).1
      rw [mem_ball] at h2 ⊢
      have := dist_triangle u z y
      rw [dist_comm] at hd
      nlinarith
    calc volume (T ∩ ball y (2 * s)) + E
        = volume (T ∩ ball y (2 * s)) + volume (ball w (a * s / 2)) := by
          rw [Measure.addHaar_ball_center volume w]
      _ = volume ((T ∩ ball y (2 * s)) ∪ ball w (a * s / 2)) :=
          (measure_union hdisj measurableSet_ball).symm
      _ ≤ volume (ball y (2 * s)) := measure_mono hsub
      _ = B := Measure.addHaar_ball_center _ _ _
  have key := avg_lemma T U (Nb_open F _).measurableSet (Nb_open F _).measurableSet hTU'
    (2 * s) E hTU hq
  have hE : E = ENNReal.ofReal ((a / 4) ^ n) * B := by
    have h := Measure.addHaar_ball_mul_of_pos (μ := volume) (0 : EuclideanSpace ℝ (Fin n))
      (r := a / 4) (by positivity) (2 * s)
    rw [finrank_euclideanSpace_fin] at h
    have : a / 4 * (2 * s) = a * s / 2 := by ring
    rw [this] at h
    exact h
  have hTf : volume T ≠ ⊤ := Nb_fin F x0 r0 hFb _
  have hUf : volume U ≠ ⊤ := Nb_fin F x0 r0 hFb _
  have hBf : B ≠ ⊤ := measure_ball_lt_top.ne
  have hBpos : 0 < B.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne' hBf
  rw [hE] at key
  have key2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hBf hUf) key
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hTf hBf)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBf) hTf),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at key2
  have hUle : volume.real U ≤ volume.real (Nb F t) :=
    measureReal_mono (Nb_mono F (by nlinarith)) (Nb_fin F x0 r0 hFb _)
  have : (1 + (a / 4) ^ n) * volume.real T ≤ volume.real U := by
    simp only [measureReal_def]
    by_contra hcon
    push_neg at hcon
    nlinarith
  linarith


lemma ball_real {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (ball y ρ) = ρ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  simp only [measureReal_def]
  rw [Measure.addHaar_ball_of_pos volume y hρ, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem key_equiv_thm : ∀ (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))),
    IsOpen D → Corkscrew D D → (Corkscrew D Dᶜ ↔ ExteriorDensity D) := by
  intro n D hD hC
  constructor
  · rintro ⟨a, R, ha, hR, h⟩
    refine ⟨a ^ n, R, pow_pos ha n, hR, fun x hx r hr hrR => ?_⟩
    obtain ⟨y, hy⟩ := h x hx r hr hrR
    calc ENNReal.ofReal (a ^ n) * volume (ball x r) = volume (ball y (a * r)) := by
          rw [Measure.addHaar_ball_mul_of_pos volume y ha, finrank_euclideanSpace_fin,
            Measure.addHaar_ball_center volume x]
      _ ≤ volume (ball x r \ D) := measure_mono hy
  · rintro ⟨c, R', hc, hR', hden⟩
    obtain ⟨a, R, ha, hR, hcork⟩ := hC
    set a1 := min a 1 with ha1_def
    have ha1 : 0 < a1 := lt_min ha one_pos
    have ha11 : a1 ≤ 1 := min_le_right _ _
    have hcork1 : ∀ x ∈ frontier D, ∀ r : ℝ, 0 < r → r ≤ R →
        ∃ y, ball y (a1 * r) ⊆ ball x r ∩ D := by
      intro x hx r hr hrR
      obtain ⟨y, hy⟩ := hcork x hx r hr hrR
      exact ⟨y, (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)).trans hy⟩
    set η := (a1 / 4) ^ n with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (4 ^ n / c) (by linarith : (1 : ℝ) < 1 + η)
    set ρ := a1 / 6 with hρ
    have hρpos : 0 < ρ := by positivity
    have hρ1 : ρ ≤ 1 / 6 := by rw [hρ]; linarith
    set K := k + 1
    have hρK : ρ ^ K ≤ ρ := pow_le_of_le_one hρpos.le (by linarith) (by omega)
    have hρKpos : 0 < ρ ^ K := pow_pos hρpos K
    refine ⟨ρ ^ K, min R R', hρKpos, lt_min hR hR', fun x hx r hr hrR => ?_⟩
    have hrR1 : r ≤ R := hrR.trans (min_le_left _ _)
    have hrR2 : r ≤ R' := hrR.trans (min_le_right _ _)
    by_contra hno
    push_neg at hno
    set F := frontier D ∩ ball x r
    have hFb : F ⊆ ball x r := inter_subset_right
    have hFD : F ⊆ frontier D := inter_subset_left
    have chain : ∀ j : ℕ, (1 + η) ^ j * volume.real (Nb F (ρ ^ j * r)) ≤ volume.real (Nb F r) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hρj : ρ ^ j ≤ 1 := pow_le_one₀ hρpos.le (by linarith)
        have hst := step_lemma D hD a1 R ha1 ha11 hcork1 F hFD x r hFb (ρ ^ j * r)
          (by positivity) (by nlinarith)
        have he : a1 * (ρ ^ j * r / 3) / 2 = ρ ^ (j + 1) * r := by rw [hρ]; ring
        rw [he] at hst
        have hpos : 0 ≤ (1 + η) ^ j := by positivity
        calc (1 + η) ^ (j + 1) * volume.real (Nb F (ρ ^ (j + 1) * r))
            = (1 + η) ^ j * ((1 + η) * volume.real (Nb F (ρ ^ (j + 1) * r))) := by ring
          _ ≤ (1 + η) ^ j * volume.real (Nb F (ρ ^ j * r)) :=
            mul_le_mul_of_nonneg_left hst hpos
          _ ≤ _ := ih
    have h0 : volume.real (Nb F r) ≤ volume.real (ball x (2 * r)) := by
      apply measureReal_mono _ measure_ball_lt_top.ne
      have := Nb_sub F x r hFb r
      rwa [show r + r = 2 * r by ring] at this
    have hcov : ball x (r / 2) \ D ⊆ Nb F (ρ ^ K * r) := by
      intro y ⟨hy, hyD⟩
      by_contra hyN
      apply hno y
      intro u hu
      have hur : u ∈ ball x r := by
        rw [mem_ball] at hu hy ⊢
        have := dist_triangle u y x
        nlinarith
      refine ⟨hur, ?_⟩
      refine ball_sub_compl D hD y (ρ ^ K * r) hyD (by positivity) (fun z hz hzF => ?_) hu
      apply hyN
      refine mem_Nb.2 ⟨z, ⟨hzF, ?_⟩, ?_⟩
      · rw [mem_ball] at hz hy ⊢
        have := dist_triangle z y x
        nlinarith
      · rw [mem_ball] at hz; rwa [dist_comm]
    have hd := hden x hx (r / 2) (by positivity) (by linarith)
    have hd2 : ENNReal.ofReal c * volume (ball x (r / 2)) ≤ volume (Nb F (ρ ^ K * r)) :=
      hd.trans (measure_mono hcov)
    have hd3 := ENNReal.toReal_mono (Nb_fin F x r hFb _) hd2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hd3
    change c * volume.real (ball x (r / 2)) ≤ volume.real (Nb F (ρ ^ K * r)) at hd3
    rw [ball_real x (by positivity)] at hd3
    rw [ball_real x (by positivity)] at h0
    have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
    set ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    have hK := chain K
    have hpowK : (1 + η) ^ k ≤ (1 + η) ^ K := pow_le_pow_right₀ (by linarith) (by omega)
    have hc4 : 4 ^ n < c * (1 + η) ^ K := by
      have := (div_lt_iff₀ hc).1 (lt_of_lt_of_le hk hpowK)
      linarith
    have hpK : 0 < (1 + η) ^ K := by positivity
    have hA : c * (1 + η) ^ K * ((r / 2) ^ n * ω) ≤ (2 * r) ^ n * ω := by
      calc c * (1 + η) ^ K * ((r / 2) ^ n * ω) = (1 + η) ^ K * (c * ((r / 2) ^ n * ω)) := by ring
        _ ≤ (1 + η) ^ K * volume.real (Nb F (ρ ^ K * r)) :=
          mul_le_mul_of_nonneg_left hd3 hpK.le
        _ ≤ _ := hK.trans h0
    have hB : (2 * r) ^ n * ω = 4 ^ n * ((r / 2) ^ n * ω) := by
      rw [← mul_assoc, ← mul_pow]; ring_nf
    have hpos : 0 < (r / 2) ^ n * ω := by positivity
    rw [hB] at hA
    have := mul_lt_mul_of_pos_right hc4 hpos
    linarith

end OMA.S_mo_385441

theorem OMA.solution : type_of% @OMA.S_mo_385441.main := OMA.S_mo_385441.key_equiv_thm
