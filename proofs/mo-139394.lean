import OMAStatements.S_mo_139394

/-!
# Hilbert metric of a sum of cones (mo-139394)

Proof sketch.

* For a closed salient cone `K` and `x, y ∈ K`, with `x` not a multiple of `y` and some
  positive interval available, the sets `{a | x - a y ∈ K}` and `{b | b y - x ∈ K}` are
  `(-∞, m]` and `[M, ∞)` with `0 < m < M` (closedness gives attainment, salience gives the
  bounds and `m < M`).  Hence `hilbertDist K x y = log (M/m)` and
  `hilbertDist K (x+y) y = log ((M+1)/(m+1))`; solving gives back `m` and `M` from the two
  distances, so `measuredBox (hilbertDist K) x y a b ↔ box K x y a b` for `0 < a < b`.
  Multiples of `y` are handled by the first disjunct (and have distance `0`).
* A projective interval `[a,b]` for the sum cone splits: from
  `x - a y = k₁ + l₁` and `b y - x = k₂ + l₂` put `y₁ = (k₁+k₂)/(b-a)`, `x₁ = k₁ + a y₁`
  and similarly in `L`.  Conversely component intervals add up.  This gives the first
  formula as an equality of the defining sets.
* For the interior formula, take `y = u + v` with `u, v` interior (possible since `y` is
  interior to the sum and the component interiors are nonempty), widen `[a,b]` to
  `[a/t, b t]` and add `(a - a/t) u`, `(b t - b) u`, etc. to the pieces, which puts every
  component in the interiors.  Letting `t → 1` gives equality of the infima.
-/

namespace OMA.S_mo_139394.Pf
open Set
open scoped ENNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Cn (K : Set E) : Prop where
  add : ∀ u ∈ K, ∀ v ∈ K, u + v ∈ K
  smul : ∀ t : ℝ, 0 ≤ t → ∀ u ∈ K, t • u ∈ K
  sal : ∀ u ∈ K, -u ∈ K → u = 0
  closed : IsClosed K

variable {K : Set E}

lemma Cn.sal' (hK : Cn K) {y : E} (hy : y ∈ K) {t : ℝ} (ht : t < 0) (h : t • y ∈ K) :
    y = 0 := by
  apply hK.sal y hy
  have h' := hK.smul ((-t)⁻¹) (inv_nonneg.mpr (by linarith)) _ h
  have e : (-t)⁻¹ * t = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel₀ ht.ne]
  rwa [smul_smul, e, neg_one_smul] at h'

lemma Cn.zero (hK : Cn K) {y : E} (hy : y ∈ K) : (0 : E) ∈ K := by
  simpa using hK.smul 0 le_rfl y hy

lemma mb_iff (d : E → E → ℝ≥0∞) (x y : E) (a b : ℝ) : measuredBox d x y a b ↔
    ((∃ c : ℝ, x = c • y ∧ a ≤ c ∧ c ≤ b) ∨ (d x y ≠ ⊤ ∧
      Real.exp (d (x+y) y).toReal < Real.exp (d x y).toReal ∧
      a ≤ (Real.exp (d (x+y) y).toReal - 1) /
        (Real.exp (d x y).toReal - Real.exp (d (x+y) y).toReal) ∧
      Real.exp (d x y).toReal * ((Real.exp (d (x+y) y).toReal - 1) /
        (Real.exp (d x y).toReal - Real.exp (d (x+y) y).toReal)) ≤ b)) := Iff.rfl

lemma mb_congr {d d' : E → E → ℝ≥0∞} {x y : E} {a b : ℝ} (h1 : d x y = d' x y)
    (h2 : d (x+y) y = d' (x+y) y) :
    measuredBox d x y a b ↔ measuredBox d' x y a b := by
  rw [mb_iff, mb_iff, h1, h2]

lemma NE {x y : E} (hne : hilbertDist K x y ≠ ⊤) :
    ∃ a0 b0 : ℝ, 0 < a0 ∧ a0 < b0 ∧ box K x y a0 b0 := by
  by_contra h
  apply hne
  unfold hilbertDist
  rw [sInf_eq_top]
  rintro r ⟨a0, b0, h1, h2, h3, -⟩
  exact absurd ⟨a0, b0, h1, h2, h3⟩ h

lemma Z (hK : Cn K) {x y : E} (hy : y ∈ K) {c : ℝ} (hc : 0 < c) (h1 : x - c • y ∈ K)
    (h2 : c • y - x ∈ K) : hilbertDist K x y = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
  rw [zero_add]
  have hpos : (0 : ℝ) < ε := hε
  refine sInf_le ⟨c, c * Real.exp ε, hc, ?_, ⟨h1, ?_⟩, ?_⟩
  · exact lt_mul_of_one_lt_right hc (Real.one_lt_exp_iff.mpr hpos)
  · have e : (c * Real.exp ε) • y - x = (c * Real.exp ε - c) • y + (c • y - x) := by
      rw [sub_smul]; abel
    rw [e]
    refine hK.add _ (hK.smul _ ?_ _ hy) _ h2
    exact sub_nonneg.mpr (le_mul_of_one_le_right hc.le (Real.one_le_exp ε.2))
  · rw [mul_div_cancel_left₀ _ hc.ne', Real.log_exp, ENNReal.ofReal_coe_nnreal]

lemma H {x y : E} {m M : ℝ} (hm : 0 < m) (hmM : m < M) (hbox : box K x y m M)
    (hA : ∀ a, x - a • y ∈ K → a ≤ m) (hB : ∀ b, b • y - x ∈ K → M ≤ b) :
    hilbertDist K x y = ENNReal.ofReal (Real.log (M / m)) := by
  apply le_antisymm
  · exact sInf_le ⟨m, M, hm, hmM, hbox, rfl⟩
  · refine le_sInf ?_
    rintro r ⟨a, b, ha, hab, ⟨h1, h2⟩, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    apply Real.log_le_log (div_pos (hm.trans hmM) hm)
    exact div_le_div₀ (ha.trans hab).le (hB b h2) ha (hA a h1)

lemma ext_E (hK : Cn K) {x y : E} (hx : x ∈ K) (hy : y ∈ K) {a0 b0 : ℝ} (ha0 : 0 < a0)
    (h1 : x - a0 • y ∈ K) (h2 : b0 • y - x ∈ K) (hnm : ∀ c : ℝ, x ≠ c • y) :
    ∃ m M : ℝ, 0 < m ∧ m < M ∧ (∀ a, x - a • y ∈ K ↔ a ≤ m) ∧
      (∀ b, b • y - x ∈ K ↔ M ≤ b) := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hnm 0
    rw [smul_zero]
    apply hK.sal x hx
    simpa using h2
  have key : ∀ a b : ℝ, x - a • y ∈ K → b • y - x ∈ K → a ≤ b := by
    intro a b ha hb
    by_contra hlt
    push Not at hlt
    apply hy0
    apply hK.sal' hy (t := b - a) (by linarith)
    have e : (b - a) • y = (b • y - x) + (x - a • y) := by rw [sub_smul]; abel
    rw [e]; exact hK.add _ hb _ ha
  have hAc : IsClosed {a : ℝ | x - a • y ∈ K} :=
    hK.closed.preimage (f := fun a : ℝ => x - a • y) (by fun_prop)
  have hBc : IsClosed {b : ℝ | b • y - x ∈ K} :=
    hK.closed.preimage (f := fun b : ℝ => b • y - x) (by fun_prop)
  have hAb : BddAbove {a : ℝ | x - a • y ∈ K} := ⟨b0, fun a ha => key a b0 ha h2⟩
  have hBb : BddBelow {b : ℝ | b • y - x ∈ K} := ⟨a0, fun b hb => key a0 b h1 hb⟩
  have hmA : x - sSup {a : ℝ | x - a • y ∈ K} • y ∈ K := hAc.csSup_mem ⟨a0, h1⟩ hAb
  have hMB : sInf {b : ℝ | b • y - x ∈ K} • y - x ∈ K := hBc.csInf_mem ⟨b0, h2⟩ hBb
  have hA : ∀ a, x - a • y ∈ K ↔ a ≤ sSup {a : ℝ | x - a • y ∈ K} := by
    intro a; constructor
    · intro ha; exact le_csSup hAb ha
    · intro ha
      have e : x - a • y = (x - sSup {a : ℝ | x - a • y ∈ K} • y) +
          (sSup {a : ℝ | x - a • y ∈ K} - a) • y := by rw [sub_smul]; abel
      rw [e]; exact hK.add _ hmA _ (hK.smul _ (by linarith) _ hy)
  have hB : ∀ b, b • y - x ∈ K ↔ sInf {b : ℝ | b • y - x ∈ K} ≤ b := by
    intro b; constructor
    · intro hb; exact csInf_le hBb hb
    · intro hb
      have e : b • y - x = (b - sInf {b : ℝ | b • y - x ∈ K}) • y +
          (sInf {b : ℝ | b • y - x ∈ K} • y - x) := by rw [sub_smul]; abel
      rw [e]; exact hK.add _ (hK.smul _ (by linarith) _ hy) _ hMB
  have hmpos : 0 < sSup {a : ℝ | x - a • y ∈ K} := lt_of_lt_of_le ha0 ((hA a0).1 h1)
  have hmM : sSup {a : ℝ | x - a • y ∈ K} < sInf {b : ℝ | b • y - x ∈ K} := by
    rcases (key _ _ hmA hMB).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hnm (sSup {a : ℝ | x - a • y ∈ K})
      have := hK.sal _ hmA (by rw [neg_sub, h]; exact hMB)
      exact sub_eq_zero.mp this
  exact ⟨_, _, hmpos, hmM, hA, hB⟩

lemma Q {m M a b : ℝ} (hm : 0 < m) (hmM : m < M) :
    ((M+1)/(m+1) < M/m ∧ a ≤ ((M+1)/(m+1) - 1) / (M/m - (M+1)/(m+1)) ∧
      M/m * (((M+1)/(m+1) - 1) / (M/m - (M+1)/(m+1))) ≤ b) ↔ (a ≤ m ∧ M ≤ b) := by
  have hm1 : 0 < m + 1 := by linarith
  have lt : (M+1)/(m+1) < M/m := by
    rw [div_lt_div_iff₀ hm1 hm]; nlinarith
  have hne : M/m - (M+1)/(m+1) ≠ 0 := by linarith
  have e : ((M+1)/(m+1) - 1) / (M/m - (M+1)/(m+1)) = m := by
    rw [div_eq_iff hne]
    field_simp
    ring
  have e2 : M / m * m = M := div_mul_cancel₀ M hm.ne'
  rw [e, e2]
  exact ⟨fun h => h.2, fun h => ⟨lt, h⟩⟩

lemma mainC (hK : Cn K) {x y : E} (hx : x ∈ K) (hy : y ∈ K) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : box K x y a b ↔ measuredBox (hilbertDist K) x y a b := by
  have h0 : (0 : E) ∈ K := hK.zero hy
  rw [mb_iff]
  by_cases hmul : ∃ c : ℝ, x = c • y
  · obtain ⟨c, rfl⟩ := hmul
    by_cases hy0 : y = 0
    · subst hy0
      constructor
      · intro _; exact Or.inl ⟨a, by simp, le_rfl, hab.le⟩
      · intro _; exact ⟨by simpa using h0, by simpa using h0⟩
    · have hc : ∀ s : ℝ, c • y - s • y = (c - s) • y := fun s => (sub_smul c s y).symm
      have hc' : ∀ s : ℝ, s • y - c • y = (s - c) • y := fun s => (sub_smul s c y).symm
      constructor
      · rintro ⟨h1, h2⟩
        rw [hc] at h1; rw [hc'] at h2
        refine Or.inl ⟨c, rfl, ?_, ?_⟩
        · by_contra hlt; push Not at hlt; exact hy0 (hK.sal' hy (by linarith) h1)
        · by_contra hlt; push Not at hlt; exact hy0 (hK.sal' hy (by linarith) h2)
      · rintro (⟨c', hc'', h1, h2⟩ | ⟨hne, hlt, -⟩)
        · refine ⟨?_, ?_⟩
          · rw [hc'', ← sub_smul]; exact hK.smul _ (by linarith) _ hy
          · rw [hc'', ← sub_smul]; exact hK.smul _ (by linarith) _ hy
        · exfalso
          obtain ⟨a0, b0, ha0, -, h1, -⟩ := NE hne
          rw [hc] at h1
          have hca : a0 ≤ c := by
            by_contra hlt'; push Not at hlt'; exact hy0 (hK.sal' hy (by linarith) h1)
          have hz := Z hK (x := c • y) hy (by linarith : 0 < c) (by simpa using h0)
            (by simpa using h0)
          rw [hz, ENNReal.toReal_zero, Real.exp_zero] at hlt
          have := Real.one_le_exp (ENNReal.toReal_nonneg (a := hilbertDist K (c • y + y) y))
          linarith
  · push Not at hmul
    have key : ∀ a0 b0 : ℝ, 0 < a0 → box K x y a0 b0 → (box K x y a b ↔
        (hilbertDist K x y ≠ ⊤ ∧
        Real.exp (hilbertDist K (x+y) y).toReal < Real.exp (hilbertDist K x y).toReal ∧
        a ≤ (Real.exp (hilbertDist K (x+y) y).toReal - 1) /
          (Real.exp (hilbertDist K x y).toReal - Real.exp (hilbertDist K (x+y) y).toReal) ∧
        Real.exp (hilbertDist K x y).toReal *
          ((Real.exp (hilbertDist K (x+y) y).toReal - 1) /
          (Real.exp (hilbertDist K x y).toReal - Real.exp (hilbertDist K (x+y) y).toReal))
          ≤ b)) := by
      intro a0 b0 ha0 hb0
      obtain ⟨m, M, hm, hmM, hA, hB⟩ := ext_E hK hx hy ha0 hb0.1 hb0.2 hmul
      have hd1 : hilbertDist K x y = ENNReal.ofReal (Real.log (M / m)) :=
        H hm hmM ⟨(hA m).2 le_rfl, (hB M).2 le_rfl⟩ (fun a h => (hA a).1 h)
          (fun b h => (hB b).1 h)
      have e3 : ∀ s : ℝ, x + y - s • y = x - (s - 1) • y := fun s => by
        rw [sub_smul, one_smul]; abel
      have e4 : ∀ s : ℝ, s • y - (x + y) = (s - 1) • y - x := fun s => by
        rw [sub_smul, one_smul]; abel
      have hd2 : hilbertDist K (x+y) y = ENNReal.ofReal (Real.log ((M+1) / (m+1))) := by
        refine H (by linarith) (by linarith) ⟨?_, ?_⟩ (fun s h => ?_) (fun s h => ?_)
        · rw [e3, add_sub_cancel_right]; exact (hA m).2 le_rfl
        · rw [e4, add_sub_cancel_right]; exact (hB M).2 le_rfl
        · rw [e3] at h; have := (hA _).1 h; linarith
        · rw [e4] at h; have := (hB _).1 h; linarith
      have p1 : 0 < M / m := div_pos (by linarith) hm
      have p2 : 0 < (M+1) / (m+1) := div_pos (by linarith) (by linarith)
      have l1 : 0 ≤ Real.log (M / m) :=
        Real.log_nonneg ((one_le_div hm).mpr hmM.le)
      have l2 : 0 ≤ Real.log ((M+1) / (m+1)) :=
        Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
      rw [hd1, hd2, ENNReal.toReal_ofReal l1, ENNReal.toReal_ofReal l2, Real.exp_log p1,
        Real.exp_log p2]
      rw [Q hm hmM]
      simp only [ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true, true_and]
      exact ⟨fun h => ⟨(hA a).1 h.1, (hB b).1 h.2⟩, fun h => ⟨(hA a).2 h.1, (hB b).2 h.2⟩⟩
    constructor
    · intro h; exact Or.inr ((key a b ha h).1 h)
    · rintro (⟨c, hc, -⟩ | h)
      · exact absurd hc (hmul c)
      · obtain ⟨a0, b0, ha0, -, hb0⟩ := NE h.1
        exact (key a0 b0 ha0 hb0).2 h

lemma dec {P Q : Set E} (hPa : ∀ u ∈ P, ∀ v ∈ P, u + v ∈ P)
    (hPs : ∀ t : ℝ, 0 < t → ∀ u ∈ P, t • u ∈ P)
    (hQa : ∀ u ∈ Q, ∀ v ∈ Q, u + v ∈ Q) (hQs : ∀ t : ℝ, 0 < t → ∀ u ∈ Q, t • u ∈ Q)
    {x y k1 k2 l1 l2 : E} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hk1 : k1 ∈ P) (hk2 : k2 ∈ P) (hl1 : l1 ∈ Q) (hl2 : l2 ∈ Q)
    (e1 : k1 + l1 = x - a • y) (e2 : k2 + l2 = b • y - x) :
    ∃ x₁ x₂ y₁ y₂ : E, x₁ + x₂ = x ∧ y₁ + y₂ = y ∧ x₁ ∈ P ∧ x₂ ∈ Q ∧ y₁ ∈ P ∧ y₂ ∈ Q ∧
      x₁ - a • y₁ = k1 ∧ b • y₁ - x₁ = k2 ∧ x₂ - a • y₂ = l1 ∧ b • y₂ - x₂ = l2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨Y1, hY1, m1⟩ : ∃ Y1 : E, (b - a) • Y1 = k1 + k2 ∧ Y1 ∈ P :=
    ⟨(b - a)⁻¹ • (k1 + k2), by rw [smul_smul, mul_inv_cancel₀ hba.ne', one_smul],
      hPs _ (inv_pos.mpr hba) _ (hPa _ hk1 _ hk2)⟩
  obtain ⟨Y2, hY2, m2⟩ : ∃ Y2 : E, (b - a) • Y2 = l1 + l2 ∧ Y2 ∈ Q :=
    ⟨(b - a)⁻¹ • (l1 + l2), by rw [smul_smul, mul_inv_cancel₀ hba.ne', one_smul],
      hQs _ (inv_pos.mpr hba) _ (hQa _ hl1 _ hl2)⟩
  have hsum : Y1 + Y2 = y := by
    have h0 : (b - a) • (Y1 + Y2 - y) = 0 := by
      linear_combination (norm := module) hY1 + hY2 + e1 + e2
    rcases smul_eq_zero.mp h0 with h | h
    · exact absurd h hba.ne'
    · exact sub_eq_zero.mp h
  refine ⟨k1 + a • Y1, l1 + a • Y2, Y1, Y2, ?_, hsum, hPa _ hk1 _ (hPs _ ha _ m1),
    hQa _ hl1 _ (hQs _ ha _ m2), m1, m2, add_sub_cancel_right _ _, ?_,
    add_sub_cancel_right _ _, ?_⟩
  · linear_combination (norm := module) e1 + a • hsum
  · linear_combination (norm := module) hY1
  · linear_combination (norm := module) hY2

lemma int_add (hK : Cn K) {u v : E} (hu : u ∈ K) (hv : v ∈ interior K) :
    u + v ∈ interior K := by
  rw [mem_interior] at hv ⊢
  obtain ⟨U, hUK, hUo, hvU⟩ := hv
  refine ⟨(fun z => u + z) '' U, ?_, (isOpenMap_add_left u) U hUo, ⟨v, hvU, rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hK.add _ hu _ (hUK hz)

lemma int_smul (hK : Cn K) {t : ℝ} (ht : 0 < t) {u : E} (hu : u ∈ interior K) :
    t • u ∈ interior K := by
  rw [mem_interior] at hu ⊢
  obtain ⟨U, hUK, hUo, huU⟩ := hu
  refine ⟨t • U, ?_, hUo.smul₀ ht.ne', smul_mem_smul_set huU⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hK.smul _ ht.le _ (hUK hz)

lemma intdec {L : Set E} (hK : Cn K) (hL : Cn L) {p q y : E} (hp : p ∈ interior K)
    (hq : q ∈ interior L) (hy : y ∈ interior (mink K L)) :
    ∃ u ∈ interior K, ∃ v ∈ interior L, u + v = y := by
  have hc : Continuous (fun t : ℝ => y - t • (p + q)) := by fun_prop
  have ev : ∀ᶠ t in nhds (0 : ℝ), y - t • (p + q) ∈ mink K L := by
    have := hc.tendsto 0
    simp only [zero_smul, sub_zero] at this
    exact this (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨δ, hδm, hδ⟩ :=
    ((ev.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0))).exists
  obtain ⟨u0, hu0, v0, hv0, e⟩ := hδm
  have hδ' : (0:ℝ) < δ := hδ
  refine ⟨u0 + δ • p, int_add hK hu0 (int_smul hK hδ' hp), v0 + δ • q,
    int_add hL hv0 (int_smul hL hδ' hq), ?_⟩
  linear_combination (norm := module) e

lemma first {L : Set E} (hK : Cn K) (hL : Cn L) (x y : E) :
    hilbertDist (mink K L) x y = reconstruction K L (hilbertDist K) (hilbertDist L) x y := by
  unfold hilbertDist reconstruction
  congr 1
  ext r
  constructor
  · rintro ⟨a, b, ha, hab, ⟨⟨k1, hk1, l1, hl1, e1⟩, ⟨k2, hk2, l2, hl2, e2⟩⟩, rfl⟩
    obtain ⟨x₁, x₂, y₁, y₂, ex, ey, hx₁, hx₂, hy₁, hy₂, q1, q2, q3, q4⟩ :=
      dec hK.add (fun t ht => hK.smul t ht.le) hL.add (fun t ht => hL.smul t ht.le)
        ha hab hk1 hk2 hl1 hl2 e1 e2
    refine ⟨a, b, ha, hab, ⟨x₁, x₂, y₁, y₂, ex, ey, hx₁, hx₂, hy₁, hy₂,
      (mainC hK hx₁ hy₁ ha hab).1 ⟨by rw [q1]; exact hk1, by rw [q2]; exact hk2⟩,
      (mainC hL hx₂ hy₂ ha hab).1 ⟨by rw [q3]; exact hl1, by rw [q4]; exact hl2⟩⟩, rfl⟩
  · rintro ⟨a, b, ha, hab, ⟨x₁, x₂, y₁, y₂, ex, ey, hx₁, hx₂, hy₁, hy₂, mb1, mb2⟩, rfl⟩
    obtain ⟨b1, b2⟩ := (mainC hK hx₁ hy₁ ha hab).2 mb1
    obtain ⟨b3, b4⟩ := (mainC hL hx₂ hy₂ ha hab).2 mb2
    refine ⟨a, b, ha, hab, ⟨⟨_, b1, _, b3, ?_⟩, ⟨_, b2, _, b4, ?_⟩⟩, rfl⟩
    · rw [← ex, ← ey]; module
    · rw [← ex, ← ey]; module

lemma second {L : Set E} (hK : Cn K) (hL : Cn L) (x y : E)
    (hKi : (interior K).Nonempty) (hLi : (interior L).Nonempty)
    (hyi : y ∈ interior (mink K L)) (d₁ d₂ : E → E → ℝ≥0∞)
    (h₁ : ∀ u ∈ interior K, ∀ v ∈ interior K, d₁ u v = hilbertDist K u v)
    (h₂ : ∀ u ∈ interior L, ∀ v ∈ interior L, d₂ u v = hilbertDist L u v) :
    hilbertDist (mink K L) x y = reconstruction (interior K) (interior L) d₁ d₂ x y := by
  apply le_antisymm
  · unfold hilbertDist reconstruction
    apply sInf_le_sInf
    rintro r ⟨a, b, ha, hab, ⟨x₁, x₂, y₁, y₂, ex, ey, hx₁, hx₂, hy₁, hy₂, mb1, mb2⟩, rfl⟩
    rw [mb_congr (h₁ _ hx₁ _ hy₁) (h₁ _ (int_add hK (interior_subset hx₁) hy₁) _ hy₁)] at mb1
    rw [mb_congr (h₂ _ hx₂ _ hy₂) (h₂ _ (int_add hL (interior_subset hx₂) hy₂) _ hy₂)] at mb2
    obtain ⟨b1, b2⟩ := (mainC hK (interior_subset hx₁) (interior_subset hy₁) ha hab).2 mb1
    obtain ⟨b3, b4⟩ := (mainC hL (interior_subset hx₂) (interior_subset hy₂) ha hab).2 mb2
    refine ⟨a, b, ha, hab, ⟨⟨_, b1, _, b3, ?_⟩, ⟨_, b2, _, b4, ?_⟩⟩, rfl⟩
    · rw [← ex, ← ey]; module
    · rw [← ex, ← ey]; module
  · obtain ⟨p, hp⟩ := hKi
    obtain ⟨q, hq⟩ := hLi
    obtain ⟨u, hu, v, hv, huv⟩ := intdec hK hL hp hq hyi
    refine le_sInf ?_
    rintro r ⟨a, b, ha, hab, ⟨⟨k1, hk1, l1, hl1, e1⟩, ⟨k2, hk2, l2, hl2, e2⟩⟩, rfl⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    set t := Real.exp ((ε : ℝ) / 2) with ht
    have ht1 : 1 < t := Real.one_lt_exp_iff.mpr (by linarith)
    have ht0 : 0 < t := by linarith
    have ha' : 0 < a / t := div_pos ha ht0
    have haa : a / t < a := div_lt_self ha ht1
    have hbb : b < b * t := lt_mul_of_one_lt_right (ha.trans hab) ht1
    have hab' : a / t < b * t := by linarith
    obtain ⟨x₁, x₂, y₁, y₂, ex, ey, hx₁, hx₂, hy₁, hy₂, q1, q2, q3, q4⟩ :=
      dec (P := interior K) (Q := interior L)
        (fun u hu v hv => int_add hK (interior_subset hu) hv)
        (fun s hs u hu => int_smul hK hs hu)
        (fun u hu v hv => int_add hL (interior_subset hu) hv)
        (fun s hs u hu => int_smul hL hs hu)
        (x := x) (y := y) ha' hab'
        (int_add hK hk1 (int_smul hK (sub_pos.mpr haa) hu))
        (int_add hK hk2 (int_smul hK (sub_pos.mpr hbb) hu))
        (int_add hL hl1 (int_smul hL (sub_pos.mpr haa) hv))
        (int_add hL hl2 (int_smul hL (sub_pos.mpr hbb) hv))
        (by linear_combination (norm := module) e1 + (a - a / t) • huv)
        (by linear_combination (norm := module) e2 + (b * t - b) • huv)
    have mb1 : measuredBox d₁ x₁ y₁ (a / t) (b * t) := by
      rw [mb_congr (h₁ _ hx₁ _ hy₁) (h₁ _ (int_add hK (interior_subset hx₁) hy₁) _ hy₁)]
      refine (mainC hK (interior_subset hx₁) (interior_subset hy₁) ha' hab').1 ⟨?_, ?_⟩
      · rw [q1]; exact interior_subset (int_add hK hk1 (int_smul hK (sub_pos.mpr haa) hu))
      · rw [q2]; exact interior_subset (int_add hK hk2 (int_smul hK (sub_pos.mpr hbb) hu))
    have mb2 : measuredBox d₂ x₂ y₂ (a / t) (b * t) := by
      rw [mb_congr (h₂ _ hx₂ _ hy₂) (h₂ _ (int_add hL (interior_subset hx₂) hy₂) _ hy₂)]
      refine (mainC hL (interior_subset hx₂) (interior_subset hy₂) ha' hab').1 ⟨?_, ?_⟩
      · rw [q3]; exact interior_subset (int_add hL hl1 (int_smul hL (sub_pos.mpr haa) hv))
      · rw [q4]; exact interior_subset (int_add hL hl2 (int_smul hL (sub_pos.mpr hbb) hv))
    have hle := sInf_le (s := {r | ∃ a b : ℝ, 0 < a ∧ a < b ∧
        splitTest (interior K) (interior L) d₁ d₂ x y a b ∧
        r = ENNReal.ofReal (Real.log (b/a))})
      ⟨a / t, b * t, ha', hab', ⟨x₁, x₂, y₁, y₂, ex, ey, hx₁, hx₂, hy₁, hy₂, mb1, mb2⟩, rfl⟩
    have hlog : Real.log (b * t / (a / t)) = Real.log (b / a) + ε := by
      have e : b * t / (a / t) = (b / a) * (t * t) := by field_simp
      rw [e, Real.log_mul (div_pos (ha.trans hab) ha).ne' (by positivity),
        Real.log_mul ht0.ne' ht0.ne', ht, Real.log_exp]
      ring
    have hL0 : 0 ≤ Real.log (b / a) :=
      Real.log_nonneg ((one_le_div ha).mpr hab.le)
    unfold reconstruction
    refine hle.trans (le_of_eq ?_)
    rw [hlog, ENNReal.ofReal_add hL0 hε'.le, ENNReal.ofReal_coe_nnreal]

end OMA.S_mo_139394.Pf

open OMA.S_mo_139394.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_139394.main := by
  intro E _ _ _ K L hK hL hKc hLc x y hx hy
  have cK : Cn (K : Set E) :=
    ⟨fun u hu v hv => K.add_mem hu hv, fun t ht u hu => K.smul_mem ht hu,
      fun u hu hnu => by by_contra h; exact hK u hu h hnu, hKc⟩
  have cL : Cn (L : Set E) :=
    ⟨fun u hu v hv => L.add_mem hu hv, fun t ht u hu => L.smul_mem ht hu,
      fun u hu hnu => by by_contra h; exact hL u hu h hnu, hLc⟩
  exact ⟨first cK cL x y, fun hKi hLi hyi d₁ d₂ h₁ h₂ =>
    second cK cL x y hKi hLi hyi d₁ d₂ h₁ h₂⟩
