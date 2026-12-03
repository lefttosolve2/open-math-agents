import OMAStatements.S_mo_330657
import Mathlib

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace H330657

lemma dimH_le_of_covers {X : Type*} [MetricSpace X] (d : ℝ≥0) (B : ℝ≥0∞) (hB : B ≠ ∞)
    (N : ℕ → ℕ) (t : ∀ k, Fin (N k) → Set X) (r : ℕ → ℝ≥0∞)
    (hr : Tendsto r atTop (𝓝 0)) (ht : ∀ k i, Metric.ediam (t k i) ≤ r k)
    (hcov : ∀ k, (univ : Set X) ⊆ ⋃ i, t k i)
    (hsum : ∀ k, (N k : ℝ≥0∞) * r k ^ (d : ℝ) ≤ B) : dimH (univ : Set X) ≤ d := by
  borelize X
  apply dimH_le_of_hausdorffMeasure_ne_top
  have h := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) (univ : Set X) r hr t
    (Eventually.of_forall ht) (Eventually.of_forall hcov)
  refine ne_top_of_le_ne_top hB (h.trans ?_)
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
  calc ∑ i, Metric.ediam (t k i) ^ (d : ℝ) ≤ ∑ _i : Fin (N k), r k ^ (d : ℝ) :=
        Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (ht k i) d.coe_nonneg
    _ = (N k : ℝ≥0∞) * r k ^ (d : ℝ) := by simp
    _ ≤ B := hsum k

/-- union of right intervals of length `σ / 2 ^ L` at the points `g x`, `x ∈ F`. -/
noncomputable def U {X : Type*} (g : X → ℝ) (σ : ℝ) (F : Finset X) (L : ℕ) : Set ℝ :=
  ⋃ x ∈ F, Ico (g x) (g x + σ * (1 / 2) ^ L)

lemma meas_U {X : Type*} (g : X → ℝ) (σ : ℝ) (F : Finset X) (L : ℕ) : MeasurableSet (U g σ F L) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico

lemma U_mono {X : Type*} (g : X → ℝ) {σ : ℝ} (hσ : 0 ≤ σ) (F : Finset X) (L : ℕ) :
    U g σ F (L + 1) ⊆ U g σ F L := by
  intro t ht
  simp only [U, mem_iUnion, mem_Ico] at ht ⊢
  obtain ⟨x, hx, h1, h2⟩ := ht
  refine ⟨x, hx, h1, lt_of_lt_of_le h2 ?_⟩
  have : (1 / 2 : ℝ) ^ (L + 1) ≤ (1 / 2) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  nlinarith

/-- the extra piece at the top. -/
lemma split_top {X : Type*} (g : X → ℝ) {σ : ℝ} (hσ : 0 < σ) (F : Finset X) (hF : F.Nonempty)
    (L : ℕ) : volume (U g σ F (L + 1)) + ENNReal.ofReal (σ * (1 / 2) ^ (L + 1)) ≤
      volume (U g σ F L) := by
  obtain ⟨m, hm, hmax⟩ := F.exists_max_image g hF
  set e := Ico (g m + σ * (1 / 2) ^ (L + 1)) (g m + σ * (1 / 2) ^ L)
  have hpow : (1 / 2 : ℝ) ^ L = 2 * (1 / 2) ^ (L + 1) := by rw [pow_succ]; ring
  have hdisj : Disjoint (U g σ F (L + 1)) e := by
    rw [Set.disjoint_left]
    intro t ht he
    simp only [U, mem_iUnion, mem_Ico] at ht
    obtain ⟨x, hx, h1, h2⟩ := ht
    have := hmax x hx
    have := he.1
    linarith
  have hsub : U g σ F (L + 1) ∪ e ⊆ U g σ F L := by
    refine union_subset (U_mono g hσ.le F L) ?_
    intro t ht
    simp only [U, mem_iUnion, mem_Ico]
    refine ⟨m, hm, ?_, ht.2⟩
    have := ht.1
    have : 0 < σ * (1 / 2) ^ (L + 1) := by positivity
    linarith
  calc volume (U g σ F (L + 1)) + ENNReal.ofReal (σ * (1 / 2) ^ (L + 1))
      = volume (U g σ F (L + 1) ∪ e) := by
        rw [measure_union hdisj measurableSet_Ico, Real.volume_Ico]
        congr 2; rw [hpow]; ring
    _ ≤ _ := measure_mono hsub

/-- number of level-`m` words used by `F`. -/
noncomputable def Nc {X : Type*} (h : X → ℕ → Bool) (F : Finset X) (m : ℕ) : ℕ :=
  (F.image (fun x => fun i : Fin m => h x i)).card

open Classical in
lemma Nc_split {X : Type*} (h : X → ℕ → Bool) (F : Finset X) (L k : ℕ) :
    Nc h F (L + 1 + k) = Nc h (F.filter (fun x => h x L = true)) (L + 1 + k) +
      Nc h (F.filter (fun x => ¬ h x L = true)) (L + 1 + k) := by
  unfold Nc
  rw [← Finset.card_union_of_disjoint, ← Finset.image_union, Finset.filter_union_filter_not_eq]
  rw [Finset.disjoint_left]
  intro f hf1 hf2
  simp only [Finset.mem_image, Finset.mem_filter] at hf1 hf2
  obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hf1
  obtain ⟨y, ⟨_, hy⟩, hxy⟩ := hf2
  have := congrFun hxy ⟨L, by omega⟩
  simp only at this
  rw [this] at hy
  exact hy hx

lemma Nc_le {X : Type*} (h : X → ℕ → Bool) (F : Finset X) (L k : ℕ)
    (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ i < L, h x i = h y i) : Nc h F (L + k) ≤ 2 ^ k := by
  unfold Nc
  have : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
  rw [← this]
  apply Finset.card_le_card_of_injOn (fun f => fun i : Fin k => f ⟨L + i, by omega⟩)
  · intro f _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · intro f hf f' hf' hff
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hf hf'
    obtain ⟨x, hx, rfl⟩ := hf
    obtain ⟨y, hy, rfl⟩ := hf'
    funext i
    by_cases hi : (i : ℕ) < L
    · exact hF x hx y hy i hi
    · have := congrFun hff ⟨i - L, by omega⟩
      simp only at this
      have e : L + (i - L) = i := by omega
      simp only [e] at this
      exact this

open Classical in
lemma U_split {X : Type*} (g : X → ℝ) (h : X → ℕ → Bool) {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → h x L ≠ h y L →
      σ * (1 / 2) ^ L ≤ |g x - g y|)
    (F : Finset X) (L : ℕ) (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ i < L, h x i = h y i) :
    volume (U g σ F (L + 1)) = volume (U g σ (F.filter (fun x => h x L = true)) (L + 1)) +
      volume (U g σ (F.filter (fun x => ¬ h x L = true)) (L + 1)) := by
  have hU : U g σ F (L + 1) = U g σ (F.filter (fun x => h x L = true)) (L + 1) ∪
      U g σ (F.filter (fun x => ¬ h x L = true)) (L + 1) := by
    unfold U
    conv_lhs => rw [← Finset.filter_union_filter_not_eq (fun x => h x L = true) F]
    rw [Finset.set_biUnion_union]
  rw [hU, measure_union _ (meas_U _ _ _ _)]
  rw [Set.disjoint_left]
  intro t ht1 ht2
  simp only [U, mem_iUnion, mem_Ico, Finset.mem_filter] at ht1 ht2
  obtain ⟨x, ⟨hx, hxL⟩, h1, h2⟩ := ht1
  obtain ⟨y, ⟨hy, hyL⟩, h3, h4⟩ := ht2
  have hne : h x L ≠ h y L := by rw [hxL]; exact fun e => hyL e.symm
  have := hsep x y L (hF x hx y hy) hne
  have hpow : (1 / 2 : ℝ) ^ L = 2 * (1 / 2) ^ (L + 1) := by rw [pow_succ]; ring
  have : 0 < σ * (1 / 2) ^ (L + 1) := by positivity
  have hlt : |g x - g y| < σ * (1 / 2) ^ L := by
    rw [abs_lt, hpow]; constructor <;> linarith
  linarith

open Classical in
lemma main_ind {X : Type*} (g : X → ℝ) (h : X → ℕ → Bool) {σ : ℝ} (hσ : 0 < σ)
    (hsep : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → h x L ≠ h y L →
      σ * (1 / 2) ^ L ≤ |g x - g y|) (j : ℕ) :
    ∀ (L : ℕ) (F : Finset X), (∀ x ∈ F, ∀ y ∈ F, ∀ i < L, h x i = h y i) →
      ENNReal.ofReal (j * σ * (1 / 2) ^ (L + j + 1) * Nc h F (L + j)) ≤
        volume (U g σ F L) := by
  induction j with
  | zero => intro L F _; simp
  | succ j ih =>
    intro L F hF
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · subst hFe; simp [Nc]
    set F1 := F.filter (fun x => h x L = true)
    set F0 := F.filter (fun x => ¬ h x L = true)
    have hagree : ∀ G : Finset X, G ⊆ F → (∀ x ∈ G, ∀ y ∈ G, h x L = h y L) →
        ∀ x ∈ G, ∀ y ∈ G, ∀ i < L + 1, h x i = h y i := by
      intro G hG hb x hx y hy i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hF x (hG hx) y (hG hy) i hi
      · exact hb x hx y hy
    have h1 := ih (L + 1) F1 (hagree F1 (Finset.filter_subset _ _) (by
      intro x hx y hy; simp only [F1, Finset.mem_filter] at hx hy; rw [hx.2, hy.2]))
    have h0 := ih (L + 1) F0 (hagree F0 (Finset.filter_subset _ _) (by
      intro x hx y hy; simp only [F0, Finset.mem_filter] at hx hy
      simp only [Bool.not_eq_true] at hx hy; rw [hx.2, hy.2]))
    have hsplit := Nc_split h F L j
    have hle := Nc_le h F L (j + 1) hF
    have htop := split_top g hσ F hFne L
    have hU := U_split g h hσ hsep F L hF
    have e1 : L + (j + 1) = L + 1 + j := by ring
    rw [e1, hsplit]
    rw [e1, hsplit] at hle
    set N1 := Nc h F1 (L + 1 + j)
    set N0 := Nc h F0 (L + 1 + j)
    have e2 : L + 1 + j + 1 = L + (j + 1) + 1 := by ring
    rw [e2] at h1 h0
    rw [e2]
    have hp : 0 ≤ σ * (1 / 2) ^ (L + (j + 1) + 1) := by positivity
    have key : ((j + 1 : ℕ) : ℝ) * σ * (1 / 2) ^ (L + (j + 1) + 1) * ((N1 + N0 : ℕ) : ℝ) ≤
        (j : ℝ) * σ * (1 / 2) ^ (L + (j + 1) + 1) * N1 +
        (j : ℝ) * σ * (1 / 2) ^ (L + (j + 1) + 1) * N0 + σ * (1 / 2) ^ (L + 1) := by
      have hN : ((N1 + N0 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast hle
      have hq : σ * (1 / 2) ^ (L + (j + 1) + 1) * 2 ^ (j + 1) = σ * (1 / 2) ^ (L + 1) := by
        rw [show L + (j + 1) + 1 = (L + 1) + (j + 1) by ring, pow_add, mul_assoc, mul_assoc,
          ← mul_pow]
        norm_num
      have hN' : σ * (1 / 2) ^ (L + (j + 1) + 1) * ((N1 : ℝ) + N0) ≤ σ * (1 / 2) ^ (L + 1) := by
        rw [← hq]; push_cast at hN; exact mul_le_mul_of_nonneg_left hN hp
      push_cast
      nlinarith [hN']
    calc ENNReal.ofReal (((j + 1 : ℕ) : ℝ) * σ * (1 / 2) ^ (L + (j + 1) + 1) * ((N1 + N0 : ℕ) : ℝ))
        ≤ ENNReal.ofReal ((j : ℝ) * σ * (1 / 2) ^ (L + (j + 1) + 1) * N1) +
          ENNReal.ofReal ((j : ℝ) * σ * (1 / 2) ^ (L + (j + 1) + 1) * N0) +
          ENNReal.ofReal (σ * (1 / 2) ^ (L + 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal key
      _ ≤ volume (U g σ F1 (L + 1)) + volume (U g σ F0 (L + 1)) +
          ENNReal.ofReal (σ * (1 / 2) ^ (L + 1)) := by gcongr
      _ = volume (U g σ F (L + 1)) + ENNReal.ofReal (σ * (1 / 2) ^ (L + 1)) := by rw [hU]
      _ ≤ volume (U g σ F L) := htop

lemma U_le {X : Type*} (g : X → ℝ) {σ D : ℝ} (hσ : 0 < σ) (F : Finset X) (L : ℕ)
    (hD : ∀ x ∈ F, ∀ y ∈ F, |g x - g y| ≤ D * (1 / 2) ^ L) :
    volume (U g σ F L) ≤ ENNReal.ofReal ((D + σ) * (1 / 2) ^ L) := by
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · subst hFe; simp [U]
  obtain ⟨m, hm, hmin⟩ := F.exists_min_image g hFne
  have hsub : U g σ F L ⊆ Icc (g m) (g m + (D + σ) * (1 / 2) ^ L) := by
    intro t ht
    simp only [U, mem_iUnion, mem_Ico] at ht
    obtain ⟨x, hx, h1, h2⟩ := ht
    have := hmin x hx
    have := (abs_le.mp (hD x hx m hm)).2
    constructor <;> nlinarith
  calc volume (U g σ F L) ≤ volume (Icc (g m) (g m + (D + σ) * (1 / 2) ^ L)) := measure_mono hsub
    _ = _ := by rw [Real.volume_Icc]; congr 1; ring

lemma count_bound {X : Type*} (g : X → ℝ) (h : X → ℕ → Bool) {σ D : ℝ} (hσ : 0 < σ)
    (hsep : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → h x L ≠ h y L →
      σ * (1 / 2) ^ L ≤ |g x - g y|)
    (hD : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → |g x - g y| ≤ D * (1 / 2) ^ L)
    (hDpos : 0 ≤ D) (j L : ℕ) (F : Finset X) (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ i < L, h x i = h y i) :
    (j : ℝ) * σ * Nc h F (L + j) ≤ (D + σ) * 2 ^ (j + 1) := by
  have h1 := (main_ind g h hσ hsep j L F hF).trans (U_le g hσ F L (fun x hx y hy => hD x y L (hF x hx y hy)))
  have hD0 : 0 ≤ D + σ := by linarith
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have e : (1 / 2 : ℝ) ^ (L + j + 1) * 2 ^ (j + 1) = (1 / 2) ^ L := by
    rw [show L + j + 1 = L + (j + 1) by ring, pow_add, mul_assoc, ← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (1 / 2) ^ (L + j + 1) := by positivity
  have : (j : ℝ) * σ * Nc h F (L + j) * (1 / 2) ^ (L + j + 1) ≤
      (D + σ) * 2 ^ (j + 1) * (1 / 2) ^ (L + j + 1) := by
    calc (j : ℝ) * σ * Nc h F (L + j) * (1 / 2) ^ (L + j + 1)
        = j * σ * (1 / 2) ^ (L + j + 1) * Nc h F (L + j) := by ring
      _ ≤ (D + σ) * (1 / 2) ^ L := h1
      _ = _ := by rw [← e]; ring
  exact le_of_mul_le_mul_right this hpos

lemma count_bound2 {X : Type*} (g : X → ℝ) (h : X → ℕ → Bool) {σ D : ℝ} (hσ : 0 < σ)
    (hsep : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → h x L ≠ h y L →
      σ * (1 / 2) ^ L ≤ |g x - g y|)
    (hD : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → |g x - g y| ≤ D * (1 / 2) ^ L)
    (hDpos : 0 ≤ D) (j : ℕ) (hj : 4 * (D + σ) ≤ j * σ) (L : ℕ) (F : Finset X)
    (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ i < L, h x i = h y i) :
    Nc h F (L + (j + 1)) ≤ 2 ^ j := by
  have h1 := count_bound g h hσ hsep hD hDpos (j + 1) L F hF
  have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * σ := by positivity
  have h2 : ((j + 1 : ℕ) : ℝ) * σ * Nc h F (L + (j + 1)) ≤ ((j + 1 : ℕ) : ℝ) * σ * 2 ^ j := by
    calc _ ≤ (D + σ) * 2 ^ (j + 1 + 1) := h1
      _ = 4 * (D + σ) * 2 ^ j := by ring
      _ ≤ (j * σ) * 2 ^ j := by gcongr
      _ ≤ _ := by gcongr; push_cast; linarith
  have := le_of_mul_le_mul_left h2 hjpos
  exact_mod_cast this

open Classical in
/-- the level  words used by . -/
noncomputable def W {X : Type*} (h : X → ℕ → Bool) (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun v => ∃ x, (fun i : Fin m => h x i) = v)

open Classical in
lemma W_step {X : Type*} [Nonempty X] (h : X → ℕ → Bool) (L k q : ℕ)
    (hq : ∀ F : Finset X, (∀ x ∈ F, ∀ y ∈ F, ∀ i < L, h x i = h y i) → Nc h F (L + k) ≤ q) :
    (W h (L + k)).card ≤ (W h L).card * q := by
  let r : (Fin (L + k) → Bool) → (Fin L → Bool) := fun v i => v ⟨i, by omega⟩
  have hmaps : ∀ v ∈ W h (L + k), r v ∈ W h L := by
    intro v hv
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨x, rfl⟩ := hv
    exact ⟨x, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine (Finset.sum_le_sum (g := fun _ => q) ?_).trans (by simp [mul_comm])
  intro w _
  set fib := (W h (L + k)).filter (fun v => r v = w)
  let rep : (Fin (L + k) → Bool) → X := fun v =>
    if hv : ∃ x, (fun i : Fin (L + k) => h x i) = v then hv.choose else Classical.arbitrary X
  have hrep : ∀ v ∈ fib, (fun i : Fin (L + k) => h (rep v) i) = v := by
    intro v hv
    simp only [fib, W, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [rep, dif_pos hv.1]
    exact hv.1.choose_spec
  have hcard : Nc h (fib.image rep) (L + k) = fib.card := by
    unfold Nc
    rw [Finset.image_image]
    congr 1
    rw [Finset.image_congr (g := id) (fun v hv => by simpa using hrep v hv), Finset.image_id]
  rw [← hcard]
  apply hq
  intro x hx y hy i hi
  simp only [Finset.mem_image] at hx hy
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨u, hu, rfl⟩ := hy
  have e1 := congrFun (hrep v hv) ⟨i, by omega⟩
  have e2 := congrFun (hrep u hu) ⟨i, by omega⟩
  simp only at e1 e2
  rw [e1, e2]
  have hv' := (Finset.mem_filter.mp hv).2
  have hu' := (Finset.mem_filter.mp hu).2
  have := congrFun (hv'.trans hu'.symm) ⟨i, hi⟩
  simpa [r] using this

open Classical in
lemma dimH_le_frac {X : Type*} [MetricSpace X] [Nonempty X] (g : X → ℝ) (h : X → ℕ → Bool)
    {σ D K : ℝ} (hσ : 0 < σ)
    (hsep : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → h x L ≠ h y L →
      σ * (1 / 2) ^ L ≤ |g x - g y|)
    (hD : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → |g x - g y| ≤ D * (1 / 2) ^ L)
    (hDpos : 0 ≤ D) (hKpos : 0 ≤ K)
    (hdiam : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → dist x y ≤ K * (1 / 2) ^ L)
    (j : ℕ) (hj : 4 * (D + σ) ≤ j * σ) :
    dimH (univ : Set X) ≤ ((j : ℝ≥0) / (j + 1 : ℝ≥0) : ℝ≥0) := by
  have hstep : ∀ m, (W h (m * (j + 1))).card ≤ 2 ^ (j * m) := by
    intro m
    induction m with
    | zero =>
      rw [zero_mul, mul_zero, pow_zero]
      calc (W h 0).card ≤ (Finset.univ : Finset (Fin 0 → Bool)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = 1 := by simp
    | succ m ih =>
      have e : (m + 1) * (j + 1) = m * (j + 1) + (j + 1) := by ring
      rw [e]
      calc (W h (m * (j + 1) + (j + 1))).card ≤ (W h (m * (j + 1))).card * 2 ^ j :=
            W_step h _ _ _ (fun F hF => count_bound2 g h hσ hsep hD hDpos j hj _ F hF)
        _ ≤ 2 ^ (j * m) * 2 ^ j := by gcongr
        _ = 2 ^ (j * (m + 1)) := by rw [← pow_add]; ring_nf
  set d : ℝ≥0 := (j : ℝ≥0) / (j + 1 : ℝ≥0)
  have hd : (d : ℝ) = (j : ℝ) / (j + 1) := by simp [d]
  let N : ℕ → ℕ := fun m => (W h (m * (j + 1))).card
  let t : ∀ m, Fin (N m) → Set X := fun m i =>
    {x | (fun l : Fin (m * (j + 1)) => h x l) = ((W h (m * (j + 1))).equivFin.symm i).1}
  let r : ℕ → ℝ≥0∞ := fun m => ENNReal.ofReal (K * (1 / 2) ^ (m * (j + 1)))
  apply dimH_le_of_covers d (ENNReal.ofReal (K ^ (d : ℝ))) ENNReal.ofReal_ne_top N t r
  · have h1 : Tendsto (fun m : ℕ => K * (1 / 2 : ℝ) ^ (m * (j + 1))) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (tendsto_id.atTop_mul_const' (by omega : 0 < j + 1) :
          Tendsto (fun m : ℕ => m * (j + 1)) atTop atTop)
      simpa using this.const_mul K
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    exact h2
  · intro m i
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    apply hdiam
    intro l hl
    have := congrFun (hx.trans hy.symm) ⟨l, hl⟩
    simpa using this
  · intro m x _
    have hmem : (fun l : Fin (m * (j + 1)) => h x l) ∈ W h (m * (j + 1)) := by
      simp [W]
    simp only [mem_iUnion]
    refine ⟨(W h (m * (j + 1))).equivFin ⟨_, hmem⟩, ?_⟩
    simp [t]
  · intro m
    have hK : 0 ≤ K * (1 / 2 : ℝ) ^ (m * (j + 1)) := by positivity
    simp only [r]
    rw [ENNReal.ofReal_rpow_of_nonneg hK d.coe_nonneg, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hKpos (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      hd]
    have e : ((m * (j + 1) : ℕ) : ℝ) * ((j : ℝ) / (j + 1)) = ((j * m : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [e, Real.rpow_natCast]
    have hN : (N m : ℝ) ≤ 2 ^ (j * m) := by exact_mod_cast hstep m
    have hKd : 0 ≤ K ^ (d : ℝ) := by positivity
    calc (N m : ℝ) * (K ^ (d : ℝ) * (1 / 2) ^ (j * m)) = K ^ (d : ℝ) * ((N m : ℝ) * (1 / 2) ^ (j * m)) := by ring
      _ ≤ K ^ (d : ℝ) * (2 ^ (j * m) * (1 / 2) ^ (j * m)) := by gcongr
      _ = K ^ (d : ℝ) := by rw [← mul_pow]; norm_num

def Cantor : Type := ℕ → Bool

noncomputable instance : MetricSpace Cantor := PiNat.metricSpace (E := fun _ => Bool)

instance : CompactSpace Cantor := inferInstanceAs (CompactSpace (ℕ → Bool))

lemma cantor_dist_le (a b : Cantor) (L : ℕ) (hab : ∀ i < L, a i = b i) :
    dist a b ≤ (1 / 2) ^ L := by
  have : a ∈ PiNat.cylinder b L := fun i hi => hab i hi
  exact (PiNat.mem_cylinder_iff_dist_le (E := fun _ => Bool)).1 this

lemma cantor_dist_eq (a b : Cantor) (L : ℕ) (hab : ∀ i < L, a i = b i) (hL : a L ≠ b L) :
    dist a b = (1 / 2) ^ L := by
  have hne : a ≠ b := fun e => hL (e ▸ rfl)
  have : PiNat.firstDiff a b = L := by
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      exact hL (PiNat.apply_eq_of_lt_firstDiff hlt)
    · by_contra hlt; push Not at hlt
      exact PiNat.apply_firstDiff_ne hne (hab _ hlt)
  rw [← this]
  exact PiNat.dist_eq_of_ne (E := fun _ => Bool) hne

lemma cantor_dimH_le : dimH (univ : Set Cantor) ≤ 1 := by
  let e : ∀ m : ℕ, Fin (2 ^ m) ≃ (Fin m → Bool) := fun m =>
    (Fintype.equivFinOfCardEq (by simp)).symm
  let t : ∀ m, Fin (2 ^ m) → Set Cantor := fun m i => {a | (fun l : Fin m => a l) = e m i}
  have h := dimH_le_of_covers (X := Cantor) 1 1 ENNReal.one_ne_top (fun m => 2 ^ m) t
    (fun m => ENNReal.ofReal ((1 / 2) ^ m)) ?_ ?_ ?_ ?_
  · simpa using h
  · have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rw [ENNReal.ofReal_zero] at h1
    exact h1
  · intro m i
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    apply cantor_dist_le
    intro l hl
    have := congrFun (hx.trans hy.symm) ⟨l, hl⟩
    simpa using this
  · intro m x _
    simp only [mem_iUnion]
    exact ⟨(e m).symm (fun l => x l), by simp [t]⟩
  · intro m
    simp only [NNReal.coe_one, ENNReal.rpow_one]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    rw [ENNReal.ofReal_le_one]
    push_cast
    rw [← mul_pow]; norm_num

noncomputable def phi (a : Cantor) : ℝ := ∑' n, (if a n then (1 / 2 : ℝ) ^ (n + 1) else 0)

lemma summ (a : Cantor) : Summable (fun n => if a n then (1 / 2 : ℝ) ^ (n + 1) else 0) := by
  refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
    ((summable_geometric_two).mul_left (1 / 2))
  split_ifs
  · rw [pow_succ]; apply le_of_eq; ring
  · positivity

lemma term_bound (a b : Cantor) (n : ℕ) :
    |(if a n then (1 / 2 : ℝ) ^ (n + 1) else 0) - (if b n then (1 / 2 : ℝ) ^ (n + 1) else 0)|
      ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hp : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

lemma phi_lip : LipschitzWith 1 phi := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one, one_mul]
  rcases eq_or_ne a b with rfl | hne
  · simp
  have hd : dist a b = (1 / 2 : ℝ) ^ PiNat.firstDiff a b := PiNat.dist_eq_of_ne (E := fun _ => Bool) hne
  rw [hd, Real.dist_eq, phi, phi, ← (summ a).tsum_sub (summ b)]
  set L := PiNat.firstDiff a b
  set f : ℕ → ℝ := fun n => (if a n then (1 / 2 : ℝ) ^ (n + 1) else 0) - (if b n then (1 / 2 : ℝ) ^ (n + 1) else 0)
  have hfs : Summable f := (summ a).sub (summ b)
  rw [← hfs.sum_add_tsum_nat_add L]
  have h0 : ∑ i ∈ Finset.range L, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have : a i = b i := PiNat.apply_eq_of_lt_firstDiff (Finset.mem_range.mp hi)
    simp [f, this]
  rw [h0, zero_add]
  have hg : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ L * (1 / 2) ^ (k + 1)) :=
    (((summable_geometric_two).mul_left (1 / 2)).mul_left ((1 / 2 : ℝ) ^ L)).congr
      (fun k => by rw [pow_succ]; ring)
  calc |∑' k, f (k + L)| ≤ ∑' k, (1 / 2 : ℝ) ^ L * (1 / 2) ^ (k + 1) := by
        have hs : Summable (fun k => ‖f (k + L)‖) := by
          simpa [Real.norm_eq_abs] using (summable_nat_add_iff L).mpr hfs.abs
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum (fun k => ?_) hs hg)
        rw [Real.norm_eq_abs]
        have := term_bound a b (k + L)
        calc |f (k + L)| ≤ (1 / 2 : ℝ) ^ (k + L + 1) := this
          _ = _ := by rw [show k + L + 1 = L + (k + 1) by ring, pow_add]
    _ = (1 / 2) ^ L := by
        rw [tsum_mul_left]
        have : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
          rw [show (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k => (1 / 2) * (1 / 2) ^ k by
            funext k; rw [pow_succ]; ring, tsum_mul_left, tsum_geometric_two]; norm_num
        rw [this, mul_one]

lemma phi_surj (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) : ∃ a : Cantor, phi a = t := by
  let k : ℕ → ℕ := fun n => ⌊t * 2 ^ n⌋₊
  have hk : ∀ n, k (n + 1) = 2 * k n ∨ k (n + 1) = 2 * k n + 1 := by
    intro n
    have hy : 0 ≤ t * 2 ^ n := by positivity
    have a1 := Nat.floor_le hy
    have a2 := Nat.lt_floor_add_one (t * 2 ^ n)
    have e : t * 2 ^ (n + 1) = 2 * (t * 2 ^ n) := by ring
    have h1 : 2 * k n ≤ k (n + 1) := by
      apply Nat.le_floor; rw [e]; push_cast; linarith
    have h2 : k (n + 1) < 2 * k n + 2 := by
      apply (Nat.floor_lt (by positivity)).mpr; rw [e]; push_cast; linarith
    omega
  let a : Cantor := fun n => decide (k (n + 1) = 2 * k n + 1)
  have hterm : ∀ n, (if a n then (1 / 2 : ℝ) ^ (n + 1) else 0) =
      ((k (n + 1) : ℝ) - 2 * k n) * (1 / 2) ^ (n + 1) := by
    intro n
    rcases hk n with h | h
    · have : a n = false := by simp [a, h]
      simp [this, h]
    · have : a n = true := by simp [a, h]
      simp [this, h]
  have hpart : ∀ N, ∑ n ∈ Finset.range N, (if a n then (1 / 2 : ℝ) ^ (n + 1) else 0) =
      (k N : ℝ) * (1 / 2) ^ N := by
    intro N
    induction N with
    | zero =>
      simp [k, Nat.floor_eq_zero.mpr ht1]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hterm, pow_succ]; ring
  refine ⟨a, ?_⟩
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by split_ifs <;> positivity)]
  simp only [hpart]
  have hlo : Tendsto (fun N : ℕ => t - (1 / 2 : ℝ) ^ N) atTop (𝓝 t) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_sub t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun N => ?_) (fun N => ?_)
  · have a2 := Nat.lt_floor_add_one (t * 2 ^ N)
    have hp : (0 : ℝ) < (1 / 2) ^ N := by positivity
    have e : (2 : ℝ) ^ N * (1 / 2) ^ N = 1 := by rw [← mul_pow]; norm_num
    show t - (1 / 2) ^ N ≤ (k N : ℝ) * (1 / 2) ^ N
    nlinarith
  · have a1 := Nat.floor_le (show 0 ≤ t * 2 ^ N by positivity)
    have hp : (0 : ℝ) < (1 / 2) ^ N := by positivity
    have e : (2 : ℝ) ^ N * (1 / 2) ^ N = 1 := by rw [← mul_pow]; norm_num
    show (k N : ℝ) * (1 / 2) ^ N ≤ t
    nlinarith

lemma cantor_dimH_ge : 1 ≤ dimH (univ : Set Cantor) := by
  have h1 : dimH (Ico (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · rw [interior_Ico]; exact ⟨1 / 2, by norm_num, by norm_num⟩
  have hsub : Ico (0 : ℝ) 1 ⊆ phi '' univ := by
    intro t ht
    obtain ⟨a, ha⟩ := phi_surj t ht.1 ht.2
    exact ⟨a, trivial, ha⟩
  calc (1 : ℝ≥0∞) = dimH (Ico (0 : ℝ) 1) := h1.symm
    _ ≤ dimH (phi '' univ) := dimH_mono hsub
    _ ≤ dimH (univ : Set Cantor) := phi_lip.dimH_image_le univ

lemma cantor_dimH : dimH (univ : Set Cantor) = 1 :=
  le_antisymm cantor_dimH_le cantor_dimH_ge

lemma dimH_ulift {A : Type*} [MetricSpace A] : dimH (univ : Set (ULift A)) = dimH (univ : Set A) := by
  have hiso : Isometry (ULift.up : A → ULift A) := Isometry.of_dist_eq fun x y => rfl
  rw [← hiso.dimH_image univ, Set.image_univ_of_surjective ULift.up_surjective]

lemma interval_dimH : dimH (univ : Set (Icc (0 : ℝ) 1)) = 1 := by
  have hiso : Isometry (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := isometry_subtype_coe
  rw [← hiso.dimH_image univ, Set.image_univ, Subtype.range_coe,
    Real.dimH_of_nonempty_interior]
  · simp
  · rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩

universe u

theorem sol : ¬ (∀ α : ℝ≥0, 0 < α →
      ∃ (X : Type u) (mX : MetricSpace X),
        letI : MetricSpace X := mX
        CompactSpace X ∧ dimH (univ : Set X) = (α : ℝ≥0∞) ∧
          ∀ (Y : Type u) (mY : MetricSpace Y),
            letI : MetricSpace Y := mY
            CompactSpace Y → dimH (univ : Set Y) = (α : ℝ≥0∞) →
              ∃ (f : X → Y) (C L : ℝ≥0), LipschitzWith C f ∧ AntilipschitzWith L f) := by
  intro H
  obtain ⟨X, mX, _, hdim, huniv⟩ := H 1 one_pos
  letI : MetricSpace X := mX
  obtain ⟨f1, C1, L1, hf1L, hf1A⟩ := huniv (ULift.{u} (Icc (0 : ℝ) 1)) inferInstance
    inferInstance (by rw [dimH_ulift, interval_dimH]; simp)
  obtain ⟨f2, C2, L2, hf2L, hf2A⟩ := huniv (ULift.{u} Cantor) inferInstance
    inferInstance (by rw [dimH_ulift, cantor_dimH]; simp)
  haveI : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [Set.univ_eq_empty_iff.mpr hne, dimH_empty] at hdim
    simp at hdim
  let g : X → ℝ := fun x => ((f1 x).down : ℝ)
  let h : X → ℕ → Bool := fun x => (f2 x).down
  have hg : ∀ x y, |g x - g y| = dist (f1 x) (f1 y) := by
    intro x y; rw [ULift.dist_eq, Subtype.dist_eq, Real.dist_eq]
  have hh : ∀ x y, dist (f2 x) (f2 y) = dist ((f2 x).down : Cantor) (f2 y).down := fun x y => rfl
  set σ : ℝ := 1 / ((C2 : ℝ) * L1 + 1)
  have hσ : 0 < σ := by positivity
  have hsep : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → h x L ≠ h y L →
      σ * (1 / 2) ^ L ≤ |g x - g y| := by
    intro x y L hagree hL
    have e := cantor_dist_eq _ _ L hagree hL
    have h1 := hf2L.dist_le_mul x y
    have h2 := hf1A.le_mul_dist x y
    rw [hh, e] at h1
    rw [← hg] at h2
    have hpos : (0 : ℝ) < (C2 : ℝ) * L1 + 1 := by positivity
    have : (1 / 2 : ℝ) ^ L ≤ ((C2 : ℝ) * L1 + 1) * |g x - g y| := by
      have := mul_le_mul_of_nonneg_left h2 (C2.coe_nonneg)
      nlinarith [abs_nonneg (g x - g y), NNReal.coe_nonneg C2, NNReal.coe_nonneg L1]
    rw [show σ * (1 / 2) ^ L = (1 / 2) ^ L / ((C2 : ℝ) * L1 + 1) by simp [σ]; ring]
    rw [div_le_iff₀ hpos]; linarith
  have hD : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) →
      |g x - g y| ≤ ((C1 : ℝ) * L2) * (1 / 2) ^ L := by
    intro x y L hagree
    have e := cantor_dist_le _ _ L hagree
    have h1 := hf1L.dist_le_mul x y
    have h2 := hf2A.le_mul_dist x y
    rw [hh] at h2
    rw [hg]
    calc dist (f1 x) (f1 y) ≤ C1 * dist x y := h1
      _ ≤ C1 * (L2 * (1 / 2) ^ L) := by
          gcongr; exact h2.trans (mul_le_mul_of_nonneg_left e L2.coe_nonneg)
      _ = _ := by ring
  have hdiam : ∀ x y (L : ℕ), (∀ i < L, h x i = h y i) → dist x y ≤ (L2 : ℝ) * (1 / 2) ^ L := by
    intro x y L hagree
    have e := cantor_dist_le _ _ L hagree
    have h2 := hf2A.le_mul_dist x y
    rw [hh] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left e L2.coe_nonneg)
  obtain ⟨j, hj⟩ := exists_nat_ge (4 * ((C1 : ℝ) * L2 + σ) / σ)
  have hj' : 4 * ((C1 : ℝ) * L2 + σ) ≤ j * σ := by rwa [div_le_iff₀ hσ] at hj
  have hle := dimH_le_frac g h hσ hsep hD (by positivity) L2.coe_nonneg hdiam j hj'
  rw [hdim] at hle
  have : ((j : ℝ≥0) / (j + 1 : ℝ≥0) : ℝ≥0) < 1 := by
    rw [div_lt_one (by positivity)]; exact lt_add_one _
  have h3 := ENNReal.coe_le_coe.mp hle
  exact absurd h3 (not_le.mpr this)

end H330657

theorem OMA.solution : type_of% @OMA.S_mo_330657.main := H330657.sol
