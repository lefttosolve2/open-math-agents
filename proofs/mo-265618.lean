import OMAStatements.S_mo_265618
import Mathlib

namespace OMA.S_mo_265618.Aux

open OMA.S_mo_265618

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A level strictly between two values of a functional on A separates every
pair of points of A whose distance is close enough to the diameter. -/
lemma sep {A : Set X} (hA : admissible A)
    (h2 : ∀ B : Set X, admissible B → B ⊂ A → Metric.diam B < Metric.diam A)
    (φ : X →L[ℝ] ℝ) {x y : X} (hx : x ∈ A) (hy : y ∈ A) {c : ℝ}
    (hxc : φ x < c) (hcy : c < φ y) :
    ∃ r < Metric.diam A, ∀ u ∈ A, ∀ v ∈ A, r < dist u v →
      (φ u < c ∧ c < φ v) ∨ (φ v < c ∧ c < φ u) := by
  obtain ⟨-, hbd, hcl, hcv⟩ := hA
  have hB1 : admissible (A ∩ {z | φ z ≤ c}) :=
    ⟨⟨x, hx, hxc.le⟩, hbd.subset Set.inter_subset_left,
      hcl.inter (isClosed_le φ.continuous continuous_const),
      hcv.inter (convex_halfSpace_le φ.toLinearMap.isLinear c)⟩
  have hB2 : admissible (A ∩ {z | c ≤ φ z}) :=
    ⟨⟨y, hy, hcy.le⟩, hbd.subset Set.inter_subset_left,
      hcl.inter (isClosed_le continuous_const φ.continuous),
      hcv.inter (convex_halfSpace_ge φ.toLinearMap.isLinear c)⟩
  have hd1 := h2 _ hB1 ⟨Set.inter_subset_left, fun h => absurd (h hy).2 (not_le.2 hcy)⟩
  have hd2 := h2 _ hB2 ⟨Set.inter_subset_left, fun h => absurd (h hx).2 (not_le.2 hxc)⟩
  refine ⟨max (Metric.diam (A ∩ {z | φ z ≤ c})) (Metric.diam (A ∩ {z | c ≤ φ z})),
    max_lt hd1 hd2, fun u hu v hv huv => ?_⟩
  have k1 : c < φ u ∨ c < φ v := by
    by_contra hcon
    push Not at hcon
    have := Metric.dist_le_diam_of_mem hB1.2.1 (show u ∈ A ∩ {z | φ z ≤ c} from ⟨hu, hcon.1⟩)
      (show v ∈ A ∩ {z | φ z ≤ c} from ⟨hv, hcon.2⟩)
    have := le_max_left (Metric.diam (A ∩ {z | φ z ≤ c})) (Metric.diam (A ∩ {z | c ≤ φ z}))
    linarith
  have k2 : φ u < c ∨ φ v < c := by
    by_contra hcon
    push Not at hcon
    have := Metric.dist_le_diam_of_mem hB2.2.1 (show u ∈ A ∩ {z | c ≤ φ z} from ⟨hu, hcon.1⟩)
      (show v ∈ A ∩ {z | c ≤ φ z} from ⟨hv, hcon.2⟩)
    have := le_max_right (Metric.diam (A ∩ {z | φ z ≤ c})) (Metric.diam (A ∩ {z | c ≤ φ z}))
    linarith
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
  · exact absurd k1 (not_lt.2 k2.le)
  · exact Or.inr ⟨k2, k1⟩
  · exact Or.inl ⟨k2, k1⟩
  · exact absurd k1 (not_lt.2 k2.le)

/-- Pairs of points of A at distance close to the diameter nearly realise any
difference of values of a functional on A. -/
lemma sep2 {A : Set X} (hA : admissible A)
    (h2 : ∀ B : Set X, admissible B → B ⊂ A → Metric.diam B < Metric.diam A)
    (φ : X →L[ℝ] ℝ) {x y : X} (hx : x ∈ A) (hy : y ∈ A) {t : ℝ}
    (ht : t < φ y - φ x) :
    ∃ r < Metric.diam A, ∀ u ∈ A, ∀ v ∈ A, r < dist u v → t < |φ u - φ v| := by
  by_cases ht0 : t < 0
  · exact ⟨Metric.diam A - 1, by linarith, fun u _ v _ _ => lt_of_lt_of_le ht0 (abs_nonneg _)⟩
  push Not at ht0
  obtain ⟨r1, hr1, H1⟩ := sep hA h2 φ hx hy (c := φ x + (φ y - φ x - t) / 2)
    (by linarith) (by linarith)
  obtain ⟨r2, hr2, H2⟩ := sep hA h2 φ hx hy (c := φ y - (φ y - φ x - t) / 2)
    (by linarith) (by linarith)
  refine ⟨max r1 r2, max_lt hr1 hr2, fun u hu v hv huv => ?_⟩
  have e1 := H1 u hu v hv (lt_of_le_of_lt (le_max_left _ _) huv)
  have e2 := H2 u hu v hv (lt_of_le_of_lt (le_max_right _ _) huv)
  have a1 := le_abs_self (φ u - φ v)
  have a2 := neg_abs_le (φ u - φ v)
  rcases e1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases e2 with ⟨q1, q2⟩ | ⟨q1, q2⟩ <;> linarith

/-- The width of A in the direction of a functional. -/
noncomputable def wid (A : Set X) (φ : X →L[ℝ] ℝ) : ℝ :=
  sSup ((fun p : X × X => φ p.2 - φ p.1) '' (A ×ˢ A))

lemma wid_bdd {A : Set X} (hb : Bornology.IsBounded A) (φ : X →L[ℝ] ℝ) :
    BddAbove ((fun p : X × X => φ p.2 - φ p.1) '' (A ×ˢ A)) := by
  refine ⟨‖φ‖ * Metric.diam A, ?_⟩
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  have h1 : φ p.2 - φ p.1 = φ (p.2 - p.1) := by simp
  have h2 : φ (p.2 - p.1) ≤ ‖φ‖ * ‖p.2 - p.1‖ :=
    le_trans (le_abs_self _) (φ.le_opNorm _)
  have h3 : ‖p.2 - p.1‖ ≤ Metric.diam A := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hb hp2 hp1
  simp only
  rw [h1]
  exact le_trans h2 (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))

lemma wid_ge {A : Set X} (hb : Bornology.IsBounded A) (φ : X →L[ℝ] ℝ) {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) : φ y - φ x ≤ wid A φ :=
  le_csSup (wid_bdd hb φ) ⟨(x, y), ⟨hx, hy⟩, rfl⟩

lemma abs_le_wid {A : Set X} (hb : Bornology.IsBounded A) (φ : X →L[ℝ] ℝ) {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) : |φ x - φ y| ≤ wid A φ :=
  abs_le.2 ⟨by linarith [wid_ge hb φ hx hy], wid_ge hb φ hy hx⟩

lemma sep3 {A : Set X} (hA : admissible A)
    (h2 : ∀ B : Set X, admissible B → B ⊂ A → Metric.diam B < Metric.diam A)
    (φ : X →L[ℝ] ℝ) {t : ℝ} (ht : t < wid A φ) :
    ∃ r < Metric.diam A, ∀ u ∈ A, ∀ v ∈ A, r < dist u v → t < |φ u - φ v| := by
  obtain ⟨a, ha⟩ := hA.1
  obtain ⟨_, ⟨p, ⟨hp1, hp2⟩, rfl⟩, hp⟩ :=
    exists_lt_of_lt_csSup (Set.Nonempty.image _ (⟨(a, a), ha, ha⟩ : (A ×ˢ A).Nonempty)) ht
  exact sep2 hA h2 φ hp1 hp2 hp

lemma arith {a b ε P Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hP1 : a - ε < P) (hP2 : P ≤ a) (hQ1 : b - ε < Q) (hQ2 : Q ≤ b) :
    |b * P - a * Q| ≤ (a + b) * ε := by
  have e1 := mul_le_mul_of_nonneg_left hP2 hb
  have e2 := mul_le_mul_of_nonneg_left hQ2 ha
  have e3 := mul_le_mul_of_nonneg_left hP1.le hb
  have e4 := mul_le_mul_of_nonneg_left hQ1.le ha
  have e5 := mul_nonneg ha hε
  have e6 := mul_nonneg hb hε
  rw [abs_le]
  constructor <;> nlinarith

lemma exists_lt_of_nonconst {A : Set X} (φ : X →L[ℝ] ℝ)
    (h : ¬ ∀ x ∈ A, ∀ y ∈ A, φ x = φ y) : ∃ x ∈ A, ∃ y ∈ A, φ x < φ y := by
  push Not at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, hx, y, hy, h⟩
  · exact ⟨y, hy, x, hx, h⟩

/-- For any two functionals, one of the two width-weighted combinations is
constant on A. -/
lemma prop {A : Set X} (hA : admissible A)
    (h2 : ∀ B : Set X, admissible B → B ⊂ A → Metric.diam B < Metric.diam A)
    (f g : X →L[ℝ] ℝ) :
    (∀ x ∈ A, ∀ y ∈ A, (wid A g • f - wid A f • g) x = (wid A g • f - wid A f • g) y) ∨
    (∀ x ∈ A, ∀ y ∈ A, (wid A g • f + wid A f • g) x = (wid A g • f + wid A f • g) y) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨x1, hx1, y1, hy1, hlt1⟩ := exists_lt_of_nonconst _ hcon.1
  obtain ⟨x2, hx2, y2, hy2, hlt2⟩ := exists_lt_of_nonconst _ hcon.2
  have hbd := hA.2.1
  obtain ⟨a0, ha0⟩ := hA.1
  have ha0' : 0 ≤ wid A f := by simpa using wid_ge hbd f ha0 ha0
  have hb0' : 0 ≤ wid A g := by simpa using wid_ge hbd g ha0 ha0
  set a := wid A f with hwa
  set b := wid A g with hwb
  set t1 := ((b • f - a • g) y1 - (b • f - a • g) x1) / 2 with ht1
  set t2 := ((b • f + a • g) y2 - (b • f + a • g) x2) / 2 with ht2
  have ht1pos : 0 < t1 := by rw [ht1]; linarith
  have ht2pos : 0 < t2 := by rw [ht2]; linarith
  set ε := min t1 t2 / (a + b + 1) with hε
  have hden : 0 < a + b + 1 := by linarith
  have hεpos : 0 < ε := div_pos (lt_min ht1pos ht2pos) hden
  have hεmul : ε * (a + b + 1) = min t1 t2 := div_mul_cancel₀ _ hden.ne'
  obtain ⟨r1, hr1, H1⟩ := sep3 hA h2 f (t := a - ε) (by linarith)
  obtain ⟨r2, hr2, H2⟩ := sep3 hA h2 g (t := b - ε) (by linarith)
  obtain ⟨r3, hr3, H3⟩ := sep2 hA h2 (b • f - a • g) hx1 hy1 (t := t1) (by rw [ht1]; linarith)
  obtain ⟨r4, hr4, H4⟩ := sep2 hA h2 (b • f + a • g) hx2 hy2 (t := t2) (by rw [ht2]; linarith)
  have hr : max (max r1 r2) (max r3 r4) < Metric.diam A :=
    max_lt (max_lt hr1 hr2) (max_lt hr3 hr4)
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ A, ∃ v ∈ A, max (max r1 r2) (max r3 r4) < dist u v := by
    by_contra hno
    push Not at hno
    exact absurd (Metric.diam_le_of_forall_dist_le_of_nonempty hA.1 hno) (not_le.2 hr)
  have G1 := H1 u hu v hv (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) huv)
  have G2 := H2 u hu v hv (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) huv)
  have G3 := H3 u hu v hv (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) huv)
  have G4 := H4 u hu v hv (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) huv)
  have U1 : |f u - f v| ≤ a := abs_le_wid hbd f hu hv
  have U2 : |g u - g v| ≤ b := abs_le_wid hbd g hu hv
  have e3 : (b • f - a • g) u - (b • f - a • g) v = b * (f u - f v) - a * (g u - g v) := by
    simp [smul_eq_mul]; ring
  have e4 : (b • f + a • g) u - (b • f + a • g) v = b * (f u - f v) + a * (g u - g v) := by
    simp [smul_eq_mul]; ring
  rw [e3] at G3
  rw [e4] at G4
  have K := arith ha0' hb0' hεpos.le G1 U1 G2 U2
  have hm1 := min_le_left t1 t2
  have hm2 := min_le_right t1 t2
  have hK' : (a + b) * ε < min t1 t2 := by nlinarith
  rcases le_total 0 (f u - f v) with hp | hp <;> rcases le_total 0 (g u - g v) with hq | hq
  · rw [abs_of_nonneg hp, abs_of_nonneg hq] at K
    linarith
  · rw [abs_of_nonneg hp, abs_of_nonpos hq] at K
    have : b * (f u - f v) + a * (g u - g v) = b * (f u - f v) - a * -(g u - g v) := by ring
    rw [this] at G4
    linarith
  · rw [abs_of_nonpos hp, abs_of_nonneg hq] at K
    have : b * (f u - f v) + a * (g u - g v) = -(b * -(f u - f v) - a * (g u - g v)) := by ring
    rw [this, abs_neg] at G4
    linarith
  · rw [abs_of_nonpos hp, abs_of_nonpos hq] at K
    have : b * (f u - f v) - a * (g u - g v) = -(b * -(f u - f v) - a * -(g u - g v)) := by ring
    rw [this, abs_neg] at G3
    linarith

/-- If A has two points, the first hypothesis forces every functional that is
constant on A to vanish. -/
lemma const_zero {A : Set X}
    (h1 : ∀ B : Set X, admissible B → B ⊂ A → minimumWidth B < minimumWidth A)
    {a b : X} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (φ : X →L[ℝ] ℝ)
    (hc : ∀ x ∈ A, ∀ y ∈ A, φ x = φ y) : φ = 0 := by
  by_contra hne
  have hn : ‖φ‖ ≠ 0 := norm_ne_zero_iff.2 hne
  have hunit : ‖(‖φ‖⁻¹ • φ)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hmem : (0 : ENNReal) ∈ {w | ∃ (ψ : X →L[ℝ] ℝ) (d : ℝ),
      ‖ψ‖ = 1 ∧ supportingGap A ψ d ∧ w = ENNReal.ofReal d} := by
    refine ⟨‖φ‖⁻¹ • φ, 0, hunit, ⟨a, ha, a, ha, fun z hz => ?_, by simp⟩, by simp⟩
    have := hc z hz a ha
    simp [this]
  have hw : minimumWidth A ≤ 0 := sInf_le hmem
  have hsing : admissible ({a} : Set X) :=
    ⟨Set.singleton_nonempty a, Bornology.isBounded_singleton, isClosed_singleton,
      convex_singleton a⟩
  have hss : ({a} : Set X) ⊂ A :=
    ⟨Set.singleton_subset_iff.2 ha, fun h => hab (Set.mem_singleton_iff.1 (h hb)).symm⟩
  have := h1 _ hsing hss
  exact absurd (lt_of_lt_of_le this hw) not_lt_zero

end OMA.S_mo_265618.Aux

open OMA.S_mo_265618 OMA.S_mo_265618.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_265618.main := by
  intro X _ _ _ A hA h1 h2
  by_cases hsub : A.Subsingleton
  · obtain ⟨a, ha⟩ := hA.1
    refine ⟨0, fun φ _ => ⟨a, ha, a, ha, fun z hz => ?_, by simp⟩⟩
    rw [hsub hz ha]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.1 hsub
  have hbd := hA.2.1
  have hcz : ∀ φ : X →L[ℝ] ℝ, (∀ x ∈ A, ∀ y ∈ A, φ x = φ y) → φ = 0 :=
    fun φ => const_zero h1 ha hb hab φ
  obtain ⟨φ0, hφ0, -⟩ := exists_dual_vector ℝ (b - a) (by simpa [sub_eq_zero] using hab.symm)
  have hne0 : φ0 ≠ 0 := by
    rintro rfl
    simp at hφ0
  have hw0 : 0 < wid A φ0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_lt_of_nonconst φ0 (fun h => hne0 (hcz φ0 h))
    linarith [wid_ge hbd φ0 hx hy]
  have key : ∀ φ : X →L[ℝ] ℝ, ‖φ‖ = 1 → φ = φ0 ∨ φ = -φ0 := by
    intro φ hφ
    have hwφ : 0 ≤ wid A φ := by simpa using wid_ge hbd φ ha ha
    rcases prop hA h2 φ0 φ with h | h
    · have e' : wid A φ • φ0 = wid A φ0 • φ := sub_eq_zero.1 (hcz _ h)
      have hn := congrArg norm e'
      rw [norm_smul, norm_smul, hφ0, hφ, Real.norm_of_nonneg hwφ, Real.norm_of_nonneg hw0.le,
        mul_one, mul_one] at hn
      rw [hn] at e'
      left
      exact (smul_right_injective _ hw0.ne' e').symm
    · have e' : wid A φ • φ0 = -(wid A φ0 • φ) := eq_neg_of_add_eq_zero_left (hcz _ h)
      have hn := congrArg norm e'
      rw [norm_neg, norm_smul, norm_smul, hφ0, hφ, Real.norm_of_nonneg hwφ,
        Real.norm_of_nonneg hw0.le, mul_one, mul_one] at hn
      rw [hn] at e'
      right
      have e2 : wid A φ0 • φ0 = wid A φ0 • (-φ) := by rw [smul_neg]; exact e'
      have := smul_right_injective _ hw0.ne' e2
      rw [this, neg_neg]
  have hiso : ∀ z : X, ‖φ0 z‖ = ‖z‖ := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    obtain ⟨g, hg, hgz⟩ := exists_dual_vector ℝ z (by simpa using hz)
    rcases key g hg with rfl | rfl
    · rw [hgz]; simp
    · rw [neg_apply] at hgz
      rw [Real.norm_eq_abs, ← abs_neg, hgz]
      simp
  have hIso : Isometry φ0 := AddMonoidHomClass.isometry_of_norm φ0 hiso
  have hcl : IsClosed (φ0 '' A) := hIso.isClosedEmbedding.isClosedMap A hA.2.2.1
  have hne : (φ0 '' A).Nonempty := ⟨φ0 a, a, ha, rfl⟩
  have hbb : Bornology.IsBounded (φ0 '' A) := hIso.lipschitz.isBounded_image hbd
  obtain ⟨y, hy, hymax⟩ := hcl.csSup_mem hne hbb.bddAbove
  obtain ⟨x, hx, hxmin⟩ := hcl.csInf_mem hne hbb.bddBelow
  have hub : ∀ z ∈ A, φ0 z ≤ φ0 y := fun z hz => by
    rw [hymax]
    exact le_csSup hbb.bddAbove ⟨z, hz, rfl⟩
  have hlb : ∀ z ∈ A, φ0 x ≤ φ0 z := fun z hz => by
    rw [hxmin]
    exact csInf_le hbb.bddBelow ⟨z, hz, rfl⟩
  refine ⟨φ0 y - φ0 x, fun φ hφ => ?_⟩
  rcases key φ hφ with rfl | rfl
  · exact ⟨x, hx, y, hy, fun z hz => ⟨hlb z hz, hub z hz⟩, rfl⟩
  · refine ⟨y, hy, x, hx, fun z hz => ?_, by simp only [neg_apply]; ring⟩
    simp only [neg_apply, neg_le_neg_iff]
    exact ⟨hub z hz, hlb z hz⟩
