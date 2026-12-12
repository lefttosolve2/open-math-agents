import OMAStatements.S_mo_208345

namespace Mo208345
open MeasureTheory Set Filter OMA.S_mo_208345
open scoped Topology

noncomputable def q0 (a b : ℝ) : ℝ :=
  Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a + b)

theorem q1 (a b : ℝ) : q0 a b = q0 b a := by
  simp only [q0, add_comm]

theorem q2 (t a b : ℝ) :
    q0 (t * a) (t * b) = t * q0 a b := by
  simp only [q0, ← mul_add, Real.negMulLog_mul]
  ring

theorem q3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a / (a + b) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ha (add_nonneg ha hb), div_le_one_of_le₀ (le_add_of_nonneg_right hb)
    (add_nonneg ha hb)⟩

theorem q4 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q0 a b = (a + b) * Real.binEntropy (a / (a + b)) := by
  by_cases ht : a + b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb', q0]
  have hsub : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  have hscale := q2 (a + b) (a / (a + b)) (b / (a + b))
  rw [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ ht, q0] at hscale
  have hs : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self ht]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsub]
  rw [q0, hs] at hscale
  simpa [q0] using hscale

theorem q5 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ q0 a b := by
  rw [q4 ha hb]
  exact mul_nonneg (add_nonneg ha hb) (Real.binEntropy_nonneg (q3 ha hb).1 (q3 ha hb).2)

theorem q6 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q0 a b ≤ (a + b) * Real.log 2 := by
  rw [q4 ha hb]
  exact mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (add_nonneg ha hb)

theorem q7 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : q0 a b = (a + b) * Real.log 2) : a = b := by
  by_cases ht : a + b = 0
  · linarith
  rw [q4 ha hb, mul_right_inj' ht, Real.binEntropy_eq_log_two] at h
  have := (div_eq_iff ht).mp h
  linarith

theorem q8 (a : ℝ) : q0 a a = (2 * a) * Real.log 2 := by
  have h := q2 (2 * a) (2⁻¹) (2⁻¹)
  have he : (2 * a) * 2⁻¹ = a := by ring
  have hhalf : q0 (2⁻¹ : ℝ) 2⁻¹ = Real.log 2 := by
    rw [q4 (by norm_num) (by norm_num)]
    rw [show (2⁻¹ : ℝ) + 2⁻¹ = 1 by norm_num, div_one, one_mul, Real.binEntropy_two_inv]
  rwa [he, hhalf] at h

theorem q9 {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, q0 (a i) (b i) ≤ q0 (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  let A := ∑ i ∈ s, a i
  let B := ∑ i ∈ s, b i
  let m i := a i + b i
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hB : 0 ≤ B := Finset.sum_nonneg hb
  have hm i (hi : i ∈ s) : 0 ≤ m i := add_nonneg (ha i hi) (hb i hi)
  by_cases ht : A + B = 0
  · have hA' : A = 0 := by linarith
    have hB' : B = 0 := by linarith
    change _ ≤ q0 A B
    rw [hA', hB']
    have ha' i (hi : i ∈ s) : a i = 0 :=
      le_antisymm (hA' ▸ Finset.single_le_sum ha hi) (ha i hi)
    have hb' i (hi : i ∈ s) : b i = 0 :=
      le_antisymm (hB' ▸ Finset.single_le_sum hb hi) (hb i hi)
    rw [Finset.sum_congr rfl (fun i hi => show q0 (a i) (b i) = 0 by
      simp [ha' i hi, hb' i hi, q0])]
    simp [q0]
  have ht' : 0 < A + B := lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm ht)
  have hsum : ∑ i ∈ s, m i / (A + B) = 1 := by
    rw [← Finset.sum_div]
    change (∑ i ∈ s, (a i + b i)) / (A + B) = 1
    rw [Finset.sum_add_distrib, div_self ht]
  have hJ := Real.strictConcave_binEntropy.concaveOn.le_map_sum
    (w := fun i => m i / (A + B)) (p := fun i => a i / m i)
    (fun i hi => div_nonneg (hm i hi) ht'.le) hsum
    (fun i hi => q3 (ha i hi) (hb i hi))
  simp only [smul_eq_mul] at hJ
  have harg : ∑ i ∈ s, m i / (A + B) * (a i / m i) = A / (A + B) := by
    rw [show A / (A + B) = ∑ i ∈ s, a i / (A + B) from Finset.sum_div s a (A + B)]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hmi : m i = 0
    · have hai : a i = 0 := by dsimp [m] at hmi; linarith [ha i hi, hb i hi]
      simp [hmi, hai]
    · field_simp
  rw [harg] at hJ
  have hlhs : (A + B) * (∑ i ∈ s, m i / (A + B) * Real.binEntropy (a i / m i)) =
      ∑ i ∈ s, q0 (a i) (b i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [q4 (ha i hi) (hb i hi)]
    change (A + B) * (m i / (A + B) * Real.binEntropy (a i / m i)) =
      m i * Real.binEntropy (a i / m i)
    rw [← mul_assoc, mul_div_cancel₀ _ ht]
  have hJ' := mul_le_mul_of_nonneg_left hJ ht'.le
  rwa [hlhs, ← q4 hA hB] at hJ'

theorem qa {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    q0 a b + q0 c d ≤ q0 (a + c) (b + d) := by
  simpa [Fintype.sum_bool] using
    (q9 Finset.univ (fun i : Bool => if i then a else c)
      (fun i : Bool => if i then b else d)
      (fun i _ => by cases i <;> simpa)
      (fun i _ => by cases i <;> simpa))

theorem qb {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (c + d) * q0 a b +
        2 * min c d * ((a + b) * Real.log 2 - q0 a b) ≤
      q0 (a * c + b * d) (a * d + b * c) := by
  wlog hcd : c ≤ d generalizing c d
  · have h := this hd hc (le_of_not_ge hcd)
    simpa only [min_comm d c, add_comm d c,
      q1 (a * d + b * c) (a * c + b * d)] using h
  have hs : 0 ≤ c * (a + b) := mul_nonneg hc (add_nonneg ha hb)
  have hx := qa hs hs (mul_nonneg (sub_nonneg.mpr hcd) hb)
    (mul_nonneg (sub_nonneg.mpr hcd) ha)
  rw [q8, q2, q1 b a] at hx
  rw [show c * (a + b) + (d - c) * b = a * c + b * d by ring,
      show c * (a + b) + (d - c) * a = a * d + b * c by ring] at hx
  rw [min_eq_left hcd]
  convert hx using 1; ring

theorem qc (e : ℝ) (he : 0 < e) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      q0 a b ≤ e * (a + b) + K * min a b := by
  have hcont : ContinuousAt Real.binEntropy (0 : ℝ) := Real.binEntropy_continuous.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont e he
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / δ, div_pos hlog hδ, ?_⟩
  intro a b ha hb
  wlog hab : a ≤ b generalizing a b
  · have hh := this b a hb ha (le_of_not_ge hab)
    simpa only [q1 b a, add_comm b a, min_comm b a] using hh
  rw [min_eq_left hab, q4 ha hb]
  by_cases ht : a + b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    simp [ha', hb']
  have ht' : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm ht)
  by_cases hsmall : a / (a + b) < δ
  · have hh := hclose (x := a / (a + b)) (by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg ha ht'.le)])
    rw [Real.dist_eq, Real.binEntropy_zero, sub_zero] at hh
    calc
      _ ≤ (a + b) * e := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh.le) ht'.le
      _ ≤ _ := by rw [mul_comm (a + b) e]; exact le_add_of_nonneg_right (by positivity)
  · have hh : Real.log 2 ≤ (Real.log 2 / δ) * (a / (a + b)) := by
      calc
        Real.log 2 = Real.log 2 / δ * δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) (by positivity)
    calc
      _ ≤ (a + b) * Real.log 2 := mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two ht'.le
      _ ≤ (a + b) * (Real.log 2 / δ * (a / (a + b))) :=
        mul_le_mul_of_nonneg_left hh ht'.le
      _ = Real.log 2 / δ * a := by rw [← mul_assoc, mul_comm (a + b), mul_assoc, mul_div_cancel₀ _ ht]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

abbrev Word (n : ℕ) := Fin n → Bool

def qd (n : ℕ) (x : ℕ → Bool) : Word n := fun i => x i

noncomputable def mass (μ : Measure (ℕ → Bool)) {n : ℕ} (w : Word n) : ℝ :=
  μ.real (cyl w)

theorem qe {n : ℕ} (w : Word n) : cyl w = qd n ⁻¹' {w} := by
  ext x
  exact ⟨fun hx => funext hx, fun hx i => congrFun hx i⟩

theorem qf (n : ℕ) : Measurable (qd n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i : ℕ)

theorem qg {n : ℕ} (w : Word n) : MeasurableSet (cyl w) := by
  rw [qe]
  exact qf n (measurableSet_singleton _)

theorem qh (μ : Measure (ℕ → Bool)) {n : ℕ} (w : Word n) :
    0 ≤ mass μ w := ENNReal.toReal_nonneg

theorem qi (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ w : Word n, mass μ w = 1 := by
  simp only [mass, qe]
  rw [sum_measureReal_preimage_singleton Finset.univ
    (fun w _ => qf n (measurableSet_singleton w))]
  simp

theorem qj (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (w : Word 0) :
    mass μ w = 1 := by
  have h : cyl w = univ := eq_univ_of_forall (fun _ i => Fin.elim0 i)
  simp [mass, h]

theorem qk {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Word (n + 1) → M) :
    ∑ w, f w = ∑ w : Word n, (f (Fin.cons true w) + f (Fin.cons false w)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Fintype.sum_bool _

theorem ql {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Word (n + 1) → M) :
    ∑ w, f w = ∑ w : Word n, (f (Fin.snoc w true) + f (Fin.snoc w false)) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Fintype.sum_bool _

theorem qm : Measurable shift :=
  measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)

theorem qn (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) {n : ℕ} (w : Word n) :
    mass μ (Fin.cons true w) + mass μ (Fin.cons false w) = mass μ w := by
  have hd : Disjoint (cyl (Fin.cons true w)) (cyl (Fin.cons false w)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hx0 := hx 0
    have hy0 := hy 0
    simp only [Fin.cons_zero] at hx0 hy0
    exact Bool.noConfusion (hx0.symm.trans hy0)
  have hset : cyl (Fin.cons true w) ∪ cyl (Fin.cons false w) = shift ⁻¹' cyl w := by
    ext x
    constructor
    · rintro (hx | hx) i <;>
        simpa only [Fin.cons_succ, Fin.val_succ, shift] using hx i.succ
    · intro hx
      have hex (b : Bool) (hb : x 0 = b) : x ∈ cyl (Fin.cons b w) :=
        fun i => Fin.cases (by simpa using hb) (fun j => by
          simpa only [Fin.cons_succ, Fin.val_succ, shift] using hx j) i
      cases h : x 0 with
      | false => exact Or.inr (hex false h)
      | true => exact Or.inl (hex true h)
  unfold mass
  rw [← measureReal_union hd (qg _), hset,
    ← map_measureReal_apply qm (qg _), hμ]

theorem qo (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    {n : ℕ} (w : Word n) :
    mass μ (Fin.snoc w true) + mass μ (Fin.snoc w false) = mass μ w := by
  have hd : Disjoint (cyl (Fin.snoc w true)) (cyl (Fin.snoc w false)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have hx0 := hx (Fin.last n)
    have hy0 := hy (Fin.last n)
    simp only [Fin.snoc_last] at hx0 hy0
    exact Bool.noConfusion (hx0.symm.trans hy0)
  have hset : cyl (Fin.snoc w true) ∪ cyl (Fin.snoc w false) = cyl w := by
    ext x
    constructor
    · rintro (hx | hx) i <;>
        simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hx i.castSucc
    · intro hx
      have hex (b : Bool) (hb : x n = b) : x ∈ cyl (Fin.snoc w b) :=
        fun i => Fin.lastCases (by simpa using hb) (fun j => by
          simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hx j) i
      cases h : x n with
      | false => exact Or.inr (hex false h)
      | true => exact Or.inl (hex true h)
  unfold mass
  rw [← measureReal_union hd (qg _), hset]

theorem qp {n : ℕ} (w : Word n) (a b : Bool) :
    Fin.cons (α := fun _ => Bool) a (Fin.snoc w b) =
      Fin.snoc (α := fun _ => Bool) (Fin.cons a w) b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, show Fin.last (n + 1) = (Fin.last n).succ from rfl,
      Fin.cons_succ, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp only [Fin.castSucc_zero, Fin.cons_zero]
    · rw [show k.succ.castSucc = k.castSucc.succ from rfl, Fin.cons_succ,
        Fin.snoc_castSucc, Fin.cons_succ]

def qq (p : (ℕ → Bool) × (ℕ → Bool)) : ℕ → Bool := fun n => xor (p.1 n) (p.2 n)

theorem qr : Measurable qq := by
  apply measurable_pi_lambda
  intro n
  have hpair : Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) => (p.1 n, p.2 n)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply n).comp measurable_snd)
  exact (Measurable.of_discrete (f := fun p : Bool × Bool => xor p.1 p.2)).comp hpair

theorem qs (μ ν : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (conv μ ν) := by
  constructor
  change ((μ.prod ν).map qq) univ = 1
  rw [Measure.map_apply qr MeasurableSet.univ]
  simp

theorem qt (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ.map shift = μ) (hν : ν.map shift = ν) :
    (conv μ ν).map shift = conv μ ν := by
  change ((μ.prod ν).map qq).map shift = (μ.prod ν).map qq
  rw [Measure.map_map qm qr]
  have he : shift ∘ qq = qq ∘ Prod.map shift shift := rfl
  rw [he, ← Measure.map_map qr (qm.prodMap qm),
    ← Measure.map_prod_map _ _ qm qm, hμ, hν]

theorem qu (μ ν : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    conv μ ν = conv ν μ := by
  change (μ.prod ν).map qq = (ν.prod μ).map qq
  rw [← Measure.prod_swap, Measure.map_map qr measurable_swap]
  congr 1
  funext p n
  exact Bool.xor_comm _ _

def qv {n : ℕ} (u v : Word n) : Word n := fun i => xor (u i) (v i)

theorem qw {n : ℕ} (u v : Word n) : qv u (qv u v) = v := by
  funext i
  change xor (u i) (xor (u i) (v i)) = v i
  cases u i <;> cases v i <;> rfl

def qx {n : ℕ} (u : Word n) : Word n ≃ Word n :=
  ⟨qv u, qv u, qw u, qw u⟩

theorem qy {n : ℕ} (a b : Bool) (u v : Word n) :
    qv (Fin.cons a u) (Fin.cons b v) = Fin.cons (xor a b) (qv u v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [qv]

theorem qz (μ ν : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} (w : Word n) :
    mass (conv μ ν) w = ∑ u, mass μ u * mass ν (qv u w) := by
  let rect (u : Word n) := cyl u ×ˢ cyl (qv u w)
  have hr : Pairwise (Function.onFun Disjoint rect) := by
    intro u v huv
    refine disjoint_left.mpr fun p hp hq => huv ?_
    exact funext fun i => (hp.1 i).symm.trans (hq.1 i)
  have hm (u : Word n) : MeasurableSet (rect u) :=
    (qg _).prod (qg _)
  have hset : qq ⁻¹' cyl w = ⋃ u, rect u := by
    ext p
    rw [qe, ← preimage_comp, mem_preimage, mem_singleton_iff, mem_iUnion]
    change qv (qd n p.1) (qd n p.2) = w ↔ ∃ u, p ∈ rect u
    constructor
    · intro hp
      refine ⟨qd n p.1, fun _ => rfl, ?_⟩
      rw [← hp, qw]
      exact fun _ => rfl
    · rintro ⟨u, hpu, hpv⟩
      have hu : qd n p.1 = u := funext hpu
      have hv : qd n p.2 = qv u w := funext hpv
      rw [hu, hv, qw]
  change ((μ.prod ν).map qq).real (cyl w) = _
  rw [map_measureReal_apply qr (qg w), hset,
    measureReal_iUnion_fintype hr hm]
  apply Finset.sum_congr rfl
  intro u _
  simp [rect, mass, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

noncomputable def qA (μ : Measure (ℕ → Bool)) {n : ℕ} (w : Word n) (b : Bool) : ℝ :=
  mass μ (Fin.cons b w)

theorem qB (μ : Measure (ℕ → Bool)) {n : ℕ} (w : Word n) (b : Bool) :
    0 ≤ qA μ w b := qh _ _

theorem qC (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ w : Word n, (qA μ w true + qA μ w false) = 1 := by
  change (∑ w : Word n, (mass μ (Fin.cons true w) + mass μ (Fin.cons false w))) = 1
  rw [← qk (fun w => mass μ w), qi]

noncomputable def qD (μ : Measure (ℕ → Bool)) (n : ℕ) : ℝ :=
  ∑ w : Word n, q0 (qA μ w true) (qA μ w false)

noncomputable def qE (μ : Measure (ℕ → Bool)) (n : ℕ) : ℝ :=
  ∑ w : Word n, min (qA μ w true) (qA μ w false)

theorem qF (μ : Measure (ℕ → Bool)) (n : ℕ) :
    0 ≤ qD μ n :=
  Finset.sum_nonneg fun w _ => q5 (qB μ w true)
    (qB μ w false)

theorem qG (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∑ w : Word n, (qA μ w true + qA μ w false) * Real.log 2 = Real.log 2 := by
  rw [← Finset.sum_mul, qC, one_mul]

theorem qH (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] (n : ℕ) :
    qD μ n ≤ Real.log 2 := by
  rw [← qG μ n]
  exact Finset.sum_le_sum fun w _ =>
    q6 (qB μ w true) (qB μ w false)

theorem qI (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] :
    Antitone (qD μ) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold qD
  rw [ql]
  apply Finset.sum_le_sum
  intro w _
  have hm (b : Bool) : qA μ (Fin.snoc w true) b + qA μ (Fin.snoc w false) b =
      qA μ w b := by
    simp only [qA, qp, qo]
  have hh := qa (qB μ (Fin.snoc w true) true)
    (qB μ (Fin.snoc w true) false)
    (qB μ (Fin.snoc w false) true)
    (qB μ (Fin.snoc w false) false)
  rwa [hm true, hm false] at hh

theorem qJ (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) (n : ℕ) :
    blockEntropy μ n = ∑ i ∈ Finset.range n, qD μ i := by
  induction n with
  | zero =>
    change (∑ w : Word 0, Real.negMulLog (mass μ w)) = _
    simp [qj]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    change (∑ w : Word (n + 1), Real.negMulLog (mass μ w)) =
      (∑ w : Word n, Real.negMulLog (mass μ w)) + qD μ n
    rw [qk]
    simp only [qD, q0, qA, qn μ hμ, Finset.sum_sub_distrib]
    ring

theorem qK (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) : entropy μ = ⨅ n, qD μ n := by
  let L := ⨅ n, qD μ n
  have hb : BddBelow (range (qD μ)) := ⟨0, by
    rintro _ ⟨i, rfl⟩
    exact qF μ i⟩
  have hlow (n : ℕ) : L ≤ blockEntropy μ (n + 1) / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity), qJ μ hμ]
    calc
      L * ((n : ℝ) + 1) = ∑ _i ∈ Finset.range (n + 1), L := by
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => ciInf_le hb i
  have ht : Tendsto (fun n : ℕ => blockEntropy μ (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 L) := by
    have hh := (tendsto_atTop_ciInf (qI μ) hb).cesaro
    refine (hh.comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    simp [qJ μ hμ, div_eq_mul_inv, mul_comm]
  have hb' : BddBelow (range (fun n : ℕ => blockEntropy μ (n + 1) / ((n : ℝ) + 1))) :=
    ⟨L, by rintro _ ⟨n, rfl⟩; exact hlow n⟩
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht (ciInf_le hb'))
    (le_ciInf hlow)

theorem qL (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) (n : ℕ) : entropy μ ≤ qD μ n := by
  rw [qK μ hμ]
  exact ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact qF μ i⟩ n

theorem qM (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) (hu : ¬ IsUniformBernoulli μ) :
    ∃ n, qD μ n < Real.log 2 := by
  by_contra! hn
  have he (n : ℕ) (w : Word n) : qA μ w true = qA μ w false := by
    by_contra hne
    have hs : qD μ n < ∑ u : Word n,
        (qA μ u true + qA μ u false) * Real.log 2 := by
      apply Finset.sum_lt_sum
        (fun u _ => q6 (qB μ u true) (qB μ u false))
      exact ⟨w, Finset.mem_univ _, lt_of_le_of_ne
        (q6 (qB μ w true) (qB μ w false))
        (fun h => hne (q7 (qB μ w true) (qB μ w false) h))⟩
    rw [qG] at hs
    exact (not_lt_of_ge (hn n)) hs
  apply hu
  change ∀ n (w : Word n), mass μ w = (1 / 2 : ℝ) ^ n
  intro n
  induction n with
  | zero => intro w; rw [qj, pow_zero]
  | succ n ih =>
    intro w
    obtain ⟨⟨b, u⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).surjective w
    change qA μ u b = _
    have hsum : qA μ u true + qA μ u false = (1 / 2 : ℝ) ^ n :=
      (qn μ hμ u).trans (ih u)
    rw [pow_succ]
    cases b <;> linarith [he n u]

theorem qN (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hμ : μ.map shift = μ) (hp : 0 < entropy μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n, κ ≤ qE μ n := by
  obtain ⟨K, hK, hb⟩ := qc (entropy μ / 2) (by positivity)
  refine ⟨(entropy μ / 2) / K, by positivity, fun n => (div_le_iff₀ hK).2 ?_⟩
  have h := Finset.sum_le_sum
    (fun (w : Word n) (_ : w ∈ Finset.univ) =>
      hb _ _ (qB μ w true) (qB μ w false))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, qC, mul_one] at h
  change qD μ n ≤ entropy μ / 2 + K * qE μ n at h
  linarith [qL μ hμ n]

theorem qO (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n : ℕ} (z : Word n) :
    qA (conv μ ν) z true =
      ∑ u : Word n, (qA μ u true * qA ν (qv u z) false +
        qA μ u false * qA ν (qv u z) true) := by
  rw [qA, qz, qk]
  simp only [qy]
  rfl

theorem qP (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {n : ℕ} (z : Word n) :
    qA (conv μ ν) z false =
      ∑ u : Word n, (qA μ u true * qA ν (qv u z) true +
        qA μ u false * qA ν (qv u z) false) := by
  rw [qA, qz, qk]
  simp only [qy]
  rfl

theorem qQ (μ ν : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    qD μ n + 2 * qE ν n * (Real.log 2 - qD μ n) ≤
      qD (conv μ ν) n := by
  let a (u : Word n) := qA μ u true
  let b (u : Word n) := qA μ u false
  let c (v : Word n) := qA ν v true
  let d (v : Word n) := qA ν v false
  let f u v := a u * c v + b u * d v
  let g u v := a u * d v + b u * c v
  let base u := q0 (a u) (b u)
  let loss u := (a u + b u) * Real.log 2 - base u
  have hf (u v : Word n) : 0 ≤ f u v :=
    add_nonneg (mul_nonneg (qB μ u true) (qB ν v true))
      (mul_nonneg (qB μ u false) (qB ν v false))
  have hg (u v : Word n) : 0 ≤ g u v :=
    add_nonneg (mul_nonneg (qB μ u true) (qB ν v false))
      (mul_nonneg (qB μ u false) (qB ν v true))
  have hcoarse (z : Word n) :
      ∑ u : Word n, q0 (f u (qv u z)) (g u (qv u z)) ≤
        q0 (qA (conv μ ν) z true) (qA (conv μ ν) z false) := by
    rw [q1, qO, qP]
    exact q9 Finset.univ (fun u => f u (qv u z))
      (fun u => g u (qv u z)) (fun u _ => hf u _) (fun u _ => hg u _)
  have hrow (u : Word n) :
      base u + 2 * qE ν n * loss u ≤ ∑ v : Word n, q0 (f u v) (g u v) := by
    have hsum (v : Word n) :
        (c v + d v) * base u + 2 * min (c v) (d v) * loss u ≤
          q0 (f u v) (g u v) :=
      qb (qB μ u true) (qB μ u false)
        (qB ν v true) (qB ν v false)
    have hcon := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hsum v)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum] at hcon
    have hc : ∑ v : Word n, (c v + d v) = 1 := qC ν n
    rw [hc, one_mul] at hcon
    exact hcon
  have hsumloss : ∑ u : Word n, loss u = Real.log 2 - qD μ n := by
    change (∑ u : Word n, ((a u + b u) * Real.log 2 - base u)) = _
    rw [Finset.sum_sub_distrib]
    exact congrArg (fun x => x - qD μ n) (qG μ n)
  calc
    _ = ∑ u : Word n, (base u + 2 * qE ν n * loss u) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumloss]
      rfl
    _ ≤ ∑ u : Word n, ∑ v : Word n, q0 (f u v) (g u v) :=
      Finset.sum_le_sum fun u _ => hrow u
    _ = ∑ z : Word n, ∑ u : Word n,
          q0 (f u (qv u z)) (g u (qv u z)) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun z u : Word n => q0 (f u (qv u z)) (g u (qv u z)))]
      apply Finset.sum_congr rfl
      intro u _
      exact ((qx u).sum_comp fun v => q0 (f u v) (g u v)).symm
    _ ≤ qD (conv μ ν) n := Finset.sum_le_sum fun z _ => hcoarse z

theorem qR (μ ν : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ.map shift = μ) (hν : ν.map shift = ν)
    (hp : 0 < entropy ν) (hu : ¬ IsUniformBernoulli μ) :
    entropy μ < entropy (conv μ ν) := by
  let : IsProbabilityMeasure (conv μ ν) := qs μ ν
  obtain ⟨k, hk⟩ := qM μ hμ hu
  obtain ⟨κ, hκ, hunc⟩ := qN ν hν hp
  let δ := 2 * κ * (Real.log 2 - qD μ k)
  have hδ : 0 < δ := mul_pos (by positivity) (sub_pos.mpr hk)
  have hlarge (n : ℕ) (hn : k ≤ n) : entropy μ + δ ≤ qD (conv μ ν) n := by
    have hdef : Real.log 2 - qD μ k ≤ Real.log 2 - qD μ n :=
      sub_le_sub_left (qI μ hn) _
    have hgain : δ ≤ 2 * qE ν n * (Real.log 2 - qD μ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hunc n) (by norm_num)) hdef
        (sub_nonneg.mpr hk.le) (mul_nonneg (by norm_num) (hκ.le.trans (hunc n)))
    exact (add_le_add (qL μ hμ n) hgain).trans (qQ μ ν n)
  have hall (n : ℕ) : entropy μ + δ ≤ qD (conv μ ν) n :=
    (hlarge (max k n) (le_max_left _ _)).trans
      (qI (conv μ ν) (le_max_right _ _))
  rw [qK _ (qt μ ν hμ hν)]
  exact (lt_add_of_pos_right _ hδ).trans_le (le_ciInf hall)

end Mo208345

theorem OMA.solution : type_of% @OMA.S_mo_208345.main := by
  intro μ ν hprobμ hprobν hμ hν hpμ hpν huμ huν
  let := hprobμ
  let := hprobν
  apply max_lt
  · exact Mo208345.qR μ ν hμ hν hpν huμ
  · rw [Mo208345.qu μ ν]
    exact Mo208345.qR ν μ hν hμ hpμ huν
