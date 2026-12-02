import OMAStatements.S_mo_355252
import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace OMA355252Pf

open Classical

noncomputable def cnt {ι : Type} (I : ι → Set ℝ) (J : Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' i, if I i ⊆ J ∧ x ∈ I i then 1 else 0

noncomputable def Nf {ι : Type} (I : ι → Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' i, if x ∈ I i then 1 else 0

noncomputable def Jhat {ι : Type} (I : ι → Set ℝ) (z : ι → ℝ) (i : ι) : Set ℝ :=
  Icc (z i - 2 * (volume (I i)).toReal) (z i + 2 * (volume (I i)).toReal)

noncomputable def Gset {ι : Type} (I : ι → Set ℝ) (J : Set ℝ) (z : ι → ℝ) (n : ℕ) (i : ι) :
    Set ℝ :=
  {x | I i ⊆ J ∧ x ∈ I i ∧ (n : ℝ≥0∞) ≤ cnt I (Jhat I z i) x}

lemma cnt_meas {ι : Type} [Countable ι] (I : ι → Set ℝ) (hm : ∀ i, MeasurableSet (I i))
    (J : Set ℝ) : Measurable (cnt I J) := by
  show Measurable (fun x => ∑' i, if I i ⊆ J ∧ x ∈ I i then (1:ℝ≥0∞) else 0)
  refine Measurable.ennreal_tsum (fun i => ?_)
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases h : I i ⊆ J <;> simp [h, hm i]

lemma mlL {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr
lemma mlR {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by gcongr
lemma mlLR {a b c d : ℝ≥0∞} (h : a ≤ b) (h' : c ≤ d) : a * c ≤ b * d := by gcongr

lemma extract {ι : Type} (p : ι → Prop) [DecidablePred p] (m : ℕ)
    (h : (m : ℝ≥0∞) ≤ ∑' i, if p i then (1:ℝ≥0∞) else 0) :
    ∃ T : Finset ι, (∀ i ∈ T, p i) ∧ m ≤ T.card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨∅, by simp, by simp⟩
  rw [ENNReal.tsum_eq_iSup_sum] at h
  have hlt : ((m - 1 : ℕ) : ℝ≥0∞) < ⨆ s : Finset ι, ∑ i ∈ s, (if p i then (1:ℝ≥0∞) else 0) :=
    lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hm one_pos) h
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp hlt
  refine ⟨s.filter p, fun i hi => (Finset.mem_filter.mp hi).2, ?_⟩
  rw [Finset.sum_boole] at hs
  have : m - 1 < (s.filter p).card := by exact_mod_cast hs
  omega

lemma card_le_tsum {ι : Type} (p : ι → Prop) [DecidablePred p] (V : Finset ι)
    (hV : ∀ i ∈ V, p i) : (V.card : ℝ≥0∞) ≤ ∑' i, if p i then (1:ℝ≥0∞) else 0 := by
  calc (V.card : ℝ≥0∞) = ∑ i ∈ V, (if p i then (1:ℝ≥0∞) else 0) := by
        rw [Finset.sum_congr rfl (fun i hi => if_pos (hV i hi))]; simp
    _ ≤ _ := ENNReal.sum_le_tsum V

lemma few_low {α β : Type*} [LinearOrder β] (T : Finset α) (f : α → β) (n : ℕ) :
    (T.filter (fun i => ¬ n < (T.filter (fun j => f j ≤ f i)).card)).card ≤ n := by
  rcases (T.filter (fun i => ¬ n < (T.filter (fun j => f j ≤ f i)).card)).eq_empty_or_nonempty
    with h | h
  · rw [h]; simp
  · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ f h
    have h0 := (Finset.mem_filter.mp hi0).2
    calc _ ≤ (T.filter (fun j => f j ≤ f i0)).card := by
          apply Finset.card_le_card
          intro j hj
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hmax j hj⟩
      _ ≤ n := not_lt.mp h0

lemma many_high {α β : Type*} [LinearOrder β] (T : Finset α) (f : α → β) (n t : ℕ)
    (hT : n + t ≤ T.card) :
    ∃ U : Finset α, U ⊆ T ∧ t ≤ U.card ∧
      ∀ i ∈ U, ∃ V : Finset α, V ⊆ T ∧ n + 1 ≤ V.card ∧ ∀ j ∈ V, f j ≤ f i := by
  refine ⟨T.filter (fun i => n < (T.filter (fun j => f j ≤ f i)).card),
    Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 := few_low T f n
    have h2 : (T.filter (fun i => n < (T.filter (fun j => f j ≤ f i)).card)).card +
        (T.filter (fun i => ¬ n < (T.filter (fun j => f j ≤ f i)).card)).card = T.card := by
      first
        | exact Finset.filter_card_add_filter_neg_card_eq_card _
        | exact Finset.card_filter_add_card_filter_not _
    omega
  · intro i hi
    exact ⟨T.filter (fun j => f j ≤ f i), Finset.filter_subset _ _,
      (Finset.mem_filter.mp hi).2, fun j hj => (Finset.mem_filter.mp hj).2⟩

lemma dist_le {A : Set ℝ} (hA : A.OrdConnected) (hfin : volume A ≠ ⊤) {u v : ℝ}
    (hu : u ∈ A) (hv : v ∈ A) : |v - u| ≤ (volume A).toReal := by
  have h1 : Set.uIcc u v ⊆ A := hA.uIcc_subset hu hv
  have h2 : volume (Set.uIcc u v) ≤ volume A := measure_mono h1
  rw [Real.volume_interval] at h2
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h2

lemma tail_real {V : ℝ≥0∞} {j : ℕ} (h : 2 ^ j * V ≤ 1) :
    V ≤ ENNReal.ofReal ((1/2 : ℝ) ^ j) := by
  have hV : V ≠ ⊤ := by
    intro hV
    have h2 : (2:ℝ≥0∞) ^ j * ⊤ = ⊤ := ENNReal.mul_top (pow_ne_zero _ two_ne_zero)
    rw [hV, h2] at h
    exact ENNReal.one_ne_top (top_le_iff.mp h)
  have h3 : (2:ℝ) ^ j * V.toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h
    simpa [ENNReal.toReal_mul] using this
  rw [← ENNReal.ofReal_toReal hV]
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  linarith [mul_comm ((2:ℝ) ^ j) V.toReal]

theorem tail {ι : Type} [Countable ι] (I : ι → Set ℝ) (hoc : ∀ i, (I i).OrdConnected)
    (hfin : ∀ i, volume (I i) ≠ ⊤) (hpos : ∀ i, 0 < volume (I i)) (K : ℝ) (hK : 0 < K)
    (hpack : ∀ a b : ℝ, a < b →
      (∑' i, if I i ⊆ Set.Icc a b then volume (I i) else 0) ≤ ENNReal.ofReal (K * (b - a)))
    (t : ℕ) (ht : 8 * K ≤ t) :
    ∀ k : ℕ, ∀ a b : ℝ, a < b →
      2 ^ k * volume {x | x ∈ Icc a b ∧ ((k * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x}
        ≤ ENNReal.ofReal (b - a) := by
  have hm : ∀ i, MeasurableSet (I i) := fun i => (hoc i).measurableSet
  have hne : ∀ i, ∃ x, x ∈ I i := fun i => by
    first
      | exact nonempty_of_measure_ne_zero (hpos i).ne'
      | exact Set.nonempty_iff_ne_empty.mpr (by
          rintro h; have := hpos i; rw [h, measure_empty] at this; exact lt_irrefl _ this)
  choose z hz using hne
  have hLpos : ∀ i, 0 < (volume (I i)).toReal := fun i =>
    ENNReal.toReal_pos (hpos i).ne' (hfin i)
  have hsub : ∀ i j x, x ∈ I i → x ∈ I j → volume (I j) ≤ volume (I i) → I j ⊆ Jhat I z i := by
    intro i j x hxi hxj hle y hy
    have h1 := dist_le (hoc j) (hfin j) hxj hy
    have h2 := dist_le (hoc i) (hfin i) (hz i) hxi
    have h3 : (volume (I j)).toReal ≤ (volume (I i)).toReal := ENNReal.toReal_mono (hfin i) hle
    rw [abs_le] at h1 h2
    simp only [Jhat, Set.mem_Icc]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hLpos i]
  have hIJ : ∀ i, I i ⊆ Jhat I z i := fun i x hx => hsub i i x hx hx le_rfl hx
  have hvolJ : ∀ i, ENNReal.ofReal (z i + 2 * (volume (I i)).toReal
      - (z i - 2 * (volume (I i)).toReal)) = 4 * volume (I i) := by
    intro i
    rw [show z i + 2 * (volume (I i)).toReal - (z i - 2 * (volume (I i)).toReal)
      = 4 * (volume (I i)).toReal by ring, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal (hfin i)]
    norm_num
  intro k
  induction k with
  | zero =>
    intro a b hab
    rw [pow_zero, one_mul, ← Real.volume_Icc]
    exact measure_mono (fun x hx => hx.1)
  | succ k ih =>
    intro a b hab
    have hEm : MeasurableSet
        {x | x ∈ Icc a b ∧ (((k + 1) * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x} :=
      measurableSet_Icc.inter (measurableSet_le measurable_const (cnt_meas I hm _))
    have hGm : ∀ i, MeasurableSet (Gset I (Icc a b) z (k * t) i) := by
      intro i
      by_cases h : I i ⊆ Icc a b
      · have : Gset I (Icc a b) z (k * t) i
            = I i ∩ {x | ((k * t : ℕ) : ℝ≥0∞) ≤ cnt I (Jhat I z i) x} := by
          ext x; simp [Gset, h]
        rw [this]
        exact (hm i).inter (measurableSet_le measurable_const (cnt_meas I hm _))
      · have : Gset I (Icc a b) z (k * t) i = ∅ := by ext x; simp [Gset, h]
        rw [this]; exact MeasurableSet.empty
    have hpt : ∀ x ∈ {x | x ∈ Icc a b ∧ (((k + 1) * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x},
        (t : ℝ≥0∞) ≤ ∑' i, (Gset I (Icc a b) z (k * t) i).indicator 1 x := by
      intro x hx
      obtain ⟨_, hx2⟩ := hx
      obtain ⟨T, hT, hTc⟩ := extract (fun i => I i ⊆ Icc a b ∧ x ∈ I i) ((k + 1) * t) hx2
      have hTc' : k * t + t ≤ T.card := by
        have : (k + 1) * t = k * t + t := by ring
        omega
      obtain ⟨U, hUT, hUc, hUV⟩ := many_high T (fun i => volume (I i)) (k * t) t hTc'
      have hUG : ∀ i ∈ U, x ∈ Gset I (Icc a b) z (k * t) i := by
        intro i hi
        obtain ⟨V, hVT, hVc, hVle⟩ := hUV i hi
        have hTi := hT i (hUT hi)
        have hcard : (V.card : ℝ≥0∞) ≤ cnt I (Jhat I z i) x :=
          card_le_tsum (fun j => I j ⊆ Jhat I z i ∧ x ∈ I j) V
            (fun j hj => ⟨hsub i j x hTi.2 (hT j (hVT hj)).2 (hVle j hj), (hT j (hVT hj)).2⟩)
        show I i ⊆ Icc a b ∧ x ∈ I i ∧ ((k * t : ℕ) : ℝ≥0∞) ≤ cnt I (Jhat I z i) x
        refine ⟨hTi.1, hTi.2, ?_⟩
        calc ((k * t : ℕ) : ℝ≥0∞) ≤ (V.card : ℝ≥0∞) := by
              exact_mod_cast (by omega : k * t ≤ V.card)
          _ ≤ _ := hcard
      calc (t : ℝ≥0∞) ≤ (U.card : ℝ≥0∞) := by exact_mod_cast hUc
        _ = ∑ i ∈ U, (Gset I (Icc a b) z (k * t) i).indicator 1 x := by
            rw [Finset.sum_congr rfl (fun i hi => Set.indicator_of_mem (hUG i hi) 1)]; simp
        _ ≤ _ := ENNReal.sum_le_tsum U
    have hcheb : (t : ℝ≥0∞) *
        volume {x | x ∈ Icc a b ∧ (((k + 1) * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x}
        ≤ ∑' i, volume (Gset I (Icc a b) z (k * t) i) := by
      calc (t : ℝ≥0∞) *
            volume {x | x ∈ Icc a b ∧ (((k + 1) * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x}
          = ∫⁻ x, ({x | x ∈ Icc a b ∧ (((k + 1) * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x}).indicator
              (fun _ => (t : ℝ≥0∞)) x := (lintegral_indicator_const hEm _).symm
        _ ≤ ∫⁻ x, ∑' i, (Gset I (Icc a b) z (k * t) i).indicator 1 x := by
            apply lintegral_mono
            intro x
            by_cases hx : x ∈ {x | x ∈ Icc a b ∧ (((k + 1) * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x}
            · rw [Set.indicator_of_mem hx]; exact hpt x hx
            · rw [Set.indicator_apply, if_neg hx]; exact zero_le
        _ = ∑' i, ∫⁻ x, (Gset I (Icc a b) z (k * t) i).indicator 1 x :=
            lintegral_tsum (fun i => (measurable_one.indicator (hGm i)).aemeasurable)
        _ = ∑' i, volume (Gset I (Icc a b) z (k * t) i) :=
            tsum_congr (fun i => lintegral_indicator_one (hGm i))
    have hGbound : ∀ i, 2 ^ k * volume (Gset I (Icc a b) z (k * t) i)
        ≤ 4 * (if I i ⊆ Icc a b then volume (I i) else 0) := by
      intro i
      by_cases h : I i ⊆ Icc a b
      · rw [if_pos h]
        have hlt : z i - 2 * (volume (I i)).toReal < z i + 2 * (volume (I i)).toReal := by
          linarith [hLpos i]
        have hih := ih _ _ hlt
        rw [hvolJ i] at hih
        refine le_trans (mlL (measure_mono ?_) _) hih
        intro x hx
        obtain ⟨_, hx2, hx3⟩ := hx
        exact ⟨hIJ i hx2, hx3⟩
      · have : Gset I (Icc a b) z (k * t) i = ∅ := by ext x; simp [Gset, h]
        rw [this]; simp
    have hsum : 2 ^ k * ((t : ℝ≥0∞) *
        volume {x | x ∈ Icc a b ∧ (((k + 1) * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x})
        ≤ 4 * ENNReal.ofReal (K * (b - a)) := by
      calc _ ≤ 2 ^ k * ∑' i, volume (Gset I (Icc a b) z (k * t) i) := mlL hcheb _
        _ = ∑' i, 2 ^ k * volume (Gset I (Icc a b) z (k * t) i) := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' i, 4 * (if I i ⊆ Icc a b then volume (I i) else 0) := by
            first
              | exact ENNReal.tsum_le_tsum hGbound
              | exact Summable.tsum_le_tsum hGbound ENNReal.summable ENNReal.summable
        _ = 4 * ∑' i, (if I i ⊆ Icc a b then volume (I i) else 0) := ENNReal.tsum_mul_left
        _ ≤ 4 * ENNReal.ofReal (K * (b - a)) := mlL (hpack a b hab) _
    have ht' : 8 * ENNReal.ofReal K ≤ (t : ℝ≥0∞) := by
      calc 8 * ENNReal.ofReal K = ENNReal.ofReal (8 * K) := by
            rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal ht
        _ = t := ENNReal.ofReal_natCast t
    have h0 : (4 : ℝ≥0∞) * ENNReal.ofReal K ≠ 0 :=
      mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.mpr hK).ne'
    have h1 : (4 : ℝ≥0∞) * ENNReal.ofReal K ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    have key : (4 * ENNReal.ofReal K) * (2 ^ (k + 1) *
        volume {x | x ∈ Icc a b ∧ (((k + 1) * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x})
        ≤ (4 * ENNReal.ofReal K) * ENNReal.ofReal (b - a) := by
      calc _ = 2 ^ k * ((8 * ENNReal.ofReal K) *
            volume {x | x ∈ Icc a b ∧ (((k + 1) * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x}) := by
            ring
        _ ≤ 2 ^ k * ((t : ℝ≥0∞) *
            volume {x | x ∈ Icc a b ∧ (((k + 1) * t : ℕ) : ℝ≥0∞) ≤ cnt I (Icc a b) x}) :=
            mlL (mlR ht' _) _
        _ ≤ 4 * ENNReal.ofReal (K * (b - a)) := hsum
        _ = (4 * ENNReal.ofReal K) * ENNReal.ofReal (b - a) := by
            rw [ENNReal.ofReal_mul hK.le]; ring
    first
      | exact (ENNReal.mul_le_mul_left h0 h1).mp key
      | exact (ENNReal.mul_le_mul_iff_right h0 h1).mp key

end OMA355252Pf

open OMA355252Pf in
theorem OMA.solution : type_of% @OMA.S_mo_355252.main := by
  classical
  intro ι I hI hB
  have hoc : ∀ i, (I i).OrdConnected := fun i => (hI i).1
  have hsub01 : ∀ i, I i ⊆ Set.Icc (0:ℝ) 1 := fun i => (hI i).2.1
  have hpos : ∀ i, 0 < volume (I i) := fun i => (hI i).2.2
  have hfin : ∀ i, volume (I i) ≠ ⊤ := fun i =>
    ((measure_mono (hsub01 i)).trans_lt measure_Icc_lt_top).ne
  obtain ⟨K, hK, hpack⟩ : ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, a < b →
      (∑' i, if I i ⊆ Set.Icc a b then volume (I i) else 0) ≤ ENNReal.ofReal (K * (b - a)) := hB
  haveI : Countable ι := by
    have h01 := hpack 0 1 one_pos
    have hsum : (∑' i, volume (I i)) ≠ ⊤ := by
      have : (∑' i, if I i ⊆ Set.Icc (0:ℝ) 1 then volume (I i) else 0) = ∑' i, volume (I i) :=
        tsum_congr (fun i => if_pos (hsub01 i))
      rw [this] at h01
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h01
    have hs : Summable (fun i => (volume (I i)).toReal) := ENNReal.summable_toReal hsum
    have hc : (Function.support fun i => (volume (I i)).toReal).Countable := by
      first | exact hs.countable_support | exact Summable.countable_support hs
    have : Function.support (fun i => (volume (I i)).toReal) = Set.univ := by
      ext i
      simp [Function.mem_support, (ENNReal.toReal_pos (hpos i).ne' (hfin i)).ne']
    rw [this] at hc
    exact Set.countable_univ_iff.mp hc
  have hN : ∀ x, Nf I x = cnt I (Set.Icc 0 1) x := by
    intro x
    unfold Nf cnt
    exact tsum_congr (fun i => by by_cases h : x ∈ I i <;> simp [h, hsub01 i])
  have hNm : Measurable (Nf I) := by
    rw [show Nf I = cnt I (Set.Icc 0 1) from funext hN]
    exact cnt_meas I (fun i => (hoc i).measurableSet) _
  set t : ℕ := ⌈8 * K⌉₊ with ht_def
  have ht : 8 * K ≤ t := Nat.le_ceil _
  have htpos : 0 < t := Nat.ceil_pos.mpr (by linarith)
  have htR : (0:ℝ) < t := by exact_mod_cast htpos
  have htail := tail I hoc hfin hpos K hK hpack t ht
  have h01 : ∀ k : ℕ, 2 ^ k * volume {x | x ∈ Set.Icc (0:ℝ) 1 ∧ ((k * t : ℕ) : ℝ≥0∞) ≤ Nf I x}
      ≤ 1 := by
    intro k
    have h := htail k 0 1 one_pos
    have hset : {x | x ∈ Set.Icc (0:ℝ) 1 ∧ ((k * t : ℕ) : ℝ≥0∞) ≤ Nf I x}
        = {x | x ∈ Set.Icc (0:ℝ) 1 ∧ ((k * t : ℕ) : ℝ≥0∞) ≤ cnt I (Set.Icc 0 1) x} := by
      ext x; simp only [Set.mem_setOf_eq, hN]
    rw [hset]
    calc _ ≤ ENNReal.ofReal (1 - 0) := h
      _ = 1 := by simp
  clear htail hpack hI ht_def
  -- Part A
  have A : ∀ᵐ x ∂(volume.restrict (Set.Icc (0:ℝ) 1)), Nf I x < ⊤ := by
    have hnull : volume {x | x ∈ Set.Icc (0:ℝ) 1 ∧ Nf I x = ⊤} = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hne ENNReal.one_ne_top
      have hsub : {x | x ∈ Set.Icc (0:ℝ) 1 ∧ Nf I x = ⊤}
          ⊆ {x | x ∈ Set.Icc (0:ℝ) 1 ∧ ((k * t : ℕ) : ℝ≥0∞) ≤ Nf I x} := by
        intro x hx
        obtain ⟨h1, h2⟩ := hx
        refine ⟨h1, ?_⟩
        rw [h2]; exact le_top
      have hk2 : (k : ℝ≥0∞) ≤ 2 ^ k := by
        have : k ≤ 2 ^ k := by
          first
            | exact (Nat.lt_two_pow_self).le
            | exact (Nat.lt_two_pow k).le
            | exact (Nat.lt_two_pow_self k).le
        exact_mod_cast this
      have := calc (1:ℝ≥0∞) < k * volume {x | x ∈ Set.Icc (0:ℝ) 1 ∧ Nf I x = ⊤} := hk
        _ ≤ 2 ^ k * volume {x | x ∈ Set.Icc (0:ℝ) 1 ∧ ((k * t : ℕ) : ℝ≥0∞) ≤ Nf I x} :=
            mlLR hk2 (measure_mono hsub)
        _ ≤ 1 := h01 k
      exact lt_irrefl _ this
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    simp only [Set.mem_setOf_eq, _root_.not_imp, not_lt, top_le_iff] at hx
    exact hx
  -- Part B
  have B : ∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ →
      MemLp (fun x => (Nf I x).toReal) p (volume.restrict (Set.Icc (0:ℝ) 1)) := by
    intro p hp1 hptop
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
    have hr1 : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hptop.ne hp1
      simpa using this
    have hSm : ∀ j : ℕ, MeasurableSet {x | ((j * t : ℕ) : ℝ≥0∞) ≤ Nf I x} :=
      fun j => measurableSet_le measurable_const hNm
    have hpt : ∀ x, ‖(Nf I x).toReal‖ₑ ^ p.toReal ≤ ∑' j : ℕ,
        ({x | ((j * t : ℕ) : ℝ≥0∞) ≤ Nf I x}).indicator
          (fun _ => ENNReal.ofReal ((((j + 1) * t : ℕ) : ℝ) ^ p.toReal)) x := by
      intro x
      have hm0 : 0 ≤ (Nf I x).toReal := ENNReal.toReal_nonneg
      have hnorm : ‖(Nf I x).toReal‖ₑ = ENNReal.ofReal (Nf I x).toReal := by
        first
          | exact Real.enorm_eq_ofReal hm0
          | exact Real.enorm_of_nonneg hm0
          | rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hm0]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(Nf I x).toReal / t⌋₊ := ⟨_, rfl⟩
      have hk1 : (k : ℝ) * t ≤ (Nf I x).toReal := by
        have := Nat.floor_le (div_nonneg hm0 htR.le)
        rw [← hk, le_div_iff₀ htR] at this
        exact this
      have hk2 : (Nf I x).toReal ≤ ((k : ℝ) + 1) * t := by
        have := Nat.lt_floor_add_one ((Nf I x).toReal / t)
        rw [← hk, div_lt_iff₀ htR] at this
        linarith
      have hxS : x ∈ {x | ((k * t : ℕ) : ℝ≥0∞) ≤ Nf I x} := by
        show ((k * t : ℕ) : ℝ≥0∞) ≤ Nf I x
        calc ((k * t : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((k * t : ℕ) : ℝ) :=
              (ENNReal.ofReal_natCast _).symm
          _ ≤ ENNReal.ofReal (Nf I x).toReal :=
              ENNReal.ofReal_le_ofReal (by push_cast; exact hk1)
          _ ≤ Nf I x := ENNReal.ofReal_toReal_le
      rw [hnorm]
      calc ENNReal.ofReal (Nf I x).toReal ^ p.toReal
          = ENNReal.ofReal ((Nf I x).toReal ^ p.toReal) :=
            ENNReal.ofReal_rpow_of_nonneg hm0 (by linarith)
        _ ≤ ENNReal.ofReal ((((k + 1) * t : ℕ) : ℝ) ^ p.toReal) :=
            ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow hm0 (by push_cast; linarith) (by linarith))
        _ = ({x | ((k * t : ℕ) : ℝ≥0∞) ≤ Nf I x}).indicator
              (fun _ => ENNReal.ofReal ((((k + 1) * t : ℕ) : ℝ) ^ p.toReal)) x :=
            (Set.indicator_of_mem hxS (fun _ => ENNReal.ofReal ((((k + 1) * t : ℕ) : ℝ) ^ p.toReal))).symm
        _ ≤ _ := ENNReal.le_tsum k
    have hSj : ∀ j : ℕ, (volume.restrict (Set.Icc (0:ℝ) 1)) {x | ((j * t : ℕ) : ℝ≥0∞) ≤ Nf I x}
        ≤ ENNReal.ofReal ((1/2 : ℝ) ^ j) := by
      intro j
      rw [Measure.restrict_apply (hSm j)]
      calc _ ≤ volume {x | x ∈ Set.Icc (0:ℝ) 1 ∧ ((j * t : ℕ) : ℝ≥0∞) ≤ Nf I x} :=
            measure_mono (fun x hx => ⟨hx.2, hx.1⟩)
        _ ≤ _ := tail_real (h01 j)
    have hsumm : Summable (fun j : ℕ => (((j + 1) * t : ℕ) : ℝ) ^ p.toReal * (1/2 : ℝ) ^ j) := by
      obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈p.toReal⌉₊ := ⟨_, rfl⟩
      have hs0 : Summable (fun n : ℕ => (n : ℝ) ^ M * (1/2 : ℝ) ^ n) :=
        summable_pow_mul_geometric_of_norm_lt_one M (by norm_num)
      have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ M * (1/2 : ℝ) ^ (n + 1)) :=
        (summable_nat_add_iff 1).mpr hs0
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
        (hs1.mul_left (2 * (t : ℝ) ^ M))
      have hb : (1:ℝ) ≤ (((j + 1) * t : ℕ) : ℝ) := by
        have : 0 < (j + 1) * t := Nat.mul_pos j.succ_pos htpos
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this.ne'
      have h1 : (((j + 1) * t : ℕ) : ℝ) ^ p.toReal ≤ (((j + 1) * t : ℕ) : ℝ) ^ M := by
        calc (((j + 1) * t : ℕ) : ℝ) ^ p.toReal ≤ (((j + 1) * t : ℕ) : ℝ) ^ (M : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hb (by rw [hM]; exact Nat.le_ceil _)
          _ = (((j + 1) * t : ℕ) : ℝ) ^ M := Real.rpow_natCast _ M
      calc (((j + 1) * t : ℕ) : ℝ) ^ p.toReal * (1/2 : ℝ) ^ j
          ≤ (((j + 1) * t : ℕ) : ℝ) ^ M * (1/2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * (t : ℝ) ^ M * (((j + 1 : ℕ) : ℝ) ^ M * (1/2 : ℝ) ^ (j + 1)) := by
            push_cast; rw [mul_pow, pow_succ]; ring
    refine ⟨hNm.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hptop.ne]
    apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
    apply ne_of_lt
    calc ∫⁻ x, ‖(Nf I x).toReal‖ₑ ^ p.toReal ∂(volume.restrict (Set.Icc (0:ℝ) 1))
        ≤ ∫⁻ x, ∑' j : ℕ, ({x | ((j * t : ℕ) : ℝ≥0∞) ≤ Nf I x}).indicator
          (fun _ => ENNReal.ofReal ((((j + 1) * t : ℕ) : ℝ) ^ p.toReal)) x
            ∂(volume.restrict (Set.Icc (0:ℝ) 1)) := lintegral_mono (fun x => hpt x)
      _ = ∑' j : ℕ, ∫⁻ x, ({x | ((j * t : ℕ) : ℝ≥0∞) ≤ Nf I x}).indicator
          (fun _ => ENNReal.ofReal ((((j + 1) * t : ℕ) : ℝ) ^ p.toReal)) x
            ∂(volume.restrict (Set.Icc (0:ℝ) 1)) :=
          lintegral_tsum (fun j => (measurable_const.indicator (hSm j)).aemeasurable)
      _ = ∑' j : ℕ, ENNReal.ofReal ((((j + 1) * t : ℕ) : ℝ) ^ p.toReal) *
          (volume.restrict (Set.Icc (0:ℝ) 1)) {x | ((j * t : ℕ) : ℝ≥0∞) ≤ Nf I x} :=
          tsum_congr (fun j => lintegral_indicator_const (hSm j) _)
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((((j + 1) * t : ℕ) : ℝ) ^ p.toReal) *
          ENNReal.ofReal ((1/2 : ℝ) ^ j) := by
          first
            | exact ENNReal.tsum_le_tsum (fun j => mlL (hSj j) _)
            | exact Summable.tsum_le_tsum (fun j => mlL (hSj j) _)
                ENNReal.summable ENNReal.summable
      _ = ∑' j : ℕ, ENNReal.ofReal ((((j + 1) * t : ℕ) : ℝ) ^ p.toReal * (1/2 : ℝ) ^ j) :=
          tsum_congr (fun j => (ENNReal.ofReal_mul (by positivity)).symm)
      _ = ENNReal.ofReal (∑' j : ℕ, (((j + 1) * t : ℕ) : ℝ) ^ p.toReal * (1/2 : ℝ) ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- Part C
  have C : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      volume {x | x ∈ Set.Icc (0:ℝ) 1 ∧ (n : ℝ≥0∞) ≤ Nf I x} ≤
        ENNReal.ofReal (C * Real.exp (-c * (n : ℝ))) := by
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨Real.log 2 / t, 2, div_pos hl htR, by norm_num, fun n => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = n / t := ⟨_, rfl⟩
    have hkn : k * t ≤ n := by rw [hk]; exact Nat.div_mul_le_self n t
    have hkt : (n : ℝ) < ((k : ℝ) + 1) * t := by
      have h1 := Nat.div_add_mod n t
      have h2 := Nat.mod_lt n htpos
      rw [← hk] at h1
      have : n < (k + 1) * t := by nlinarith
      exact_mod_cast this
    have hsubs : {x | x ∈ Set.Icc (0:ℝ) 1 ∧ (n : ℝ≥0∞) ≤ Nf I x}
        ⊆ {x | x ∈ Set.Icc (0:ℝ) 1 ∧ ((k * t : ℕ) : ℝ≥0∞) ≤ Nf I x} := by
      intro x hx
      obtain ⟨h1, h2⟩ := hx
      exact ⟨h1, le_trans (by exact_mod_cast hkn) h2⟩
    have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * -Real.log 2) = (1/2 : ℝ) ^ (k + 1) := by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
    have hineq : ((k + 1 : ℕ) : ℝ) * -Real.log 2 ≤ -(Real.log 2 / t) * n := by
      have h3 : Real.log 2 / t * n ≤ Real.log 2 * ((k : ℝ) + 1) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ htR]
        nlinarith [mul_lt_mul_of_pos_left hkt hl]
      push_cast
      linarith
    refine (measure_mono hsubs).trans ((tail_real (h01 k)).trans (ENNReal.ofReal_le_ofReal ?_))
    calc (1/2 : ℝ) ^ k = 2 * (1/2 : ℝ) ^ (k + 1) := by ring
      _ = 2 * Real.exp (((k + 1 : ℕ) : ℝ) * -Real.log 2) := by rw [hexp]
      _ ≤ 2 * Real.exp (-(Real.log 2 / t) * n) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hineq) (by norm_num)
  exact ⟨A, B, C⟩
