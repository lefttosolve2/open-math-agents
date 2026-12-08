import OMAStatements.S_mo_126897

namespace Src.S_mo_126897

open TopologicalSpace

def DeterminedByConnectedSets {M : Type*} (t : TopologicalSpace M) : Prop :=
  ∀ t' : TopologicalSpace M,
    @MetrizableSpace M t' →
    (∀ A : Set M, @IsConnected M t A ↔ @IsConnected M t' A) →
    t = t'

def Claim : Prop :=
    ∀ (M : Type*) (t : TopologicalSpace M),
      @IsCompletelyMetrizableSpace M t →
      @ConnectedSpace M t →
      @LocallyConnectedSpace M t →
      DeterminedByConnectedSets t 

end Src.S_mo_126897


namespace Src.S_mo_126897

open TopologicalSpace Metric Set BoundedContinuousFunction Filter
open scoped Topology

/-- Positive reals, used as the points of each arm. -/
abbrev P := {x : ℝ // 0 < x}

/-- A single-supported bounded continuous function. -/
noncomputable def singleB (n : ℕ) (c : ℝ) : ℕ →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (fun m => if m = n then c else 0) |c| (by
    intro m
    by_cases h : m = n <;> simp [h, abs_nonneg])

lemma singleB_apply (n : ℕ) (c : ℝ) (m : ℕ) :
    singleB n c m = if m = n then c else 0 := rfl

lemma norm_singleB (n : ℕ) (c : ℝ) : ‖singleB n c‖ = |c| := by
  apply le_antisymm
  · exact (norm_le (abs_nonneg c)).2 (by
      intro m
      by_cases h : m = n <;> simp [singleB, h])
  · have h := norm_coe_le_norm (singleB n c) n
    simpa [singleB] using h

/-- The underlying set: a centre `none` and countably many arms. -/
def M := Option (ℕ × P)

/-- The centre of the hedgehog. -/
def o : M := none

/-- A point on arm `n`. -/
def armPt (n : ℕ) (x : P) : M := some (n, x)

/-- Embedding into bounded functions, used to pull back the sup metric. -/
noncomputable def Φ : M → (ℕ →ᵇ ℝ)
  | none => 0
  | some (n, x) => singleB n x.val

lemma Φ_o : Φ o = 0 := rfl
lemma Φ_armPt (n : ℕ) (x : P) : Φ (armPt n x) = singleB n x.val := rfl

lemma singleB_eq_zero_iff (n : ℕ) (c : ℝ) : singleB n c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have := congrFun (congrArg DFunLike.coe h) n
    simpa [singleB] using this
  · intro h
    ext m
    simp [singleB, h]

lemma singleB_inj_pos {n m : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : singleB n x = singleB m y) : n = m ∧ x = y := by
  have hnm : n = m := by
    by_contra hne
    have hxn := congrFun (congrArg DFunLike.coe h) n
    simp [singleB, hne] at hxn
    exact (ne_of_gt hx) hxn
  subst hnm
  have hxy := congrFun (congrArg DFunLike.coe h) n
  simp [singleB] at hxy
  exact ⟨rfl, hxy⟩

lemma Φ_injective : Function.Injective Φ := by
  intro p q h
  cases p with
  | none =>
      cases q with
      | none => rfl
      | some q =>
          obtain ⟨m, y⟩ := q
          exfalso
          have hy := (singleB_eq_zero_iff m y.val).1 h.symm
          exact (ne_of_gt y.property) hy
  | some p =>
      obtain ⟨n, x⟩ := p
      cases q with
      | none =>
          exfalso
          have hx := (singleB_eq_zero_iff n x.val).1 h
          exact (ne_of_gt x.property) hx
      | some q =>
          obtain ⟨m, y⟩ := q
          have hxy := singleB_inj_pos x.property y.property h
          rcases hxy with ⟨rfl, hxy⟩
          have : x = y := Subtype.ext hxy
          rw [this]

/-- The metric used for the original topology. -/
noncomputable def mτ : MetricSpace M := MetricSpace.induced Φ Φ_injective inferInstance

noncomputable instance : MetricSpace M := mτ

lemma dist_def (p q : M) : dist p q = dist (Φ p) (Φ q) := rfl

lemma dist_none_some (n : ℕ) (x : P) : dist o (armPt n x) = x.val := by
  rw [dist_def, Φ_o, Φ_armPt, dist_eq_norm, zero_sub, norm_neg, norm_singleB,
    abs_of_pos x.property]

lemma dist_some_none (n : ℕ) (x : P) : dist (armPt n x) o = x.val := by
  rw [dist_comm, dist_none_some]

lemma singleB_sub_same (n : ℕ) (x y : ℝ) :
    singleB n x - singleB n y = singleB n (x - y) := by
  ext m
  by_cases h : m = n <;> simp [singleB, h]

lemma dist_some_same (n : ℕ) (x y : P) :
    dist (armPt n x) (armPt n y) = |x.val - y.val| := by
  rw [dist_def, Φ_armPt, Φ_armPt, dist_eq_norm, singleB_sub_same, norm_singleB]

lemma dist_some_ne {n m : ℕ} (h : n ≠ m) (x : P) (y : P) :
    dist (armPt n x) (armPt m y) = max x.val y.val := by
  rw [dist_def, Φ_armPt, Φ_armPt, dist_eq_norm]
  apply le_antisymm
  · apply (norm_le (le_max_of_le_left (le_of_lt x.property))).2
    intro k
    by_cases hkn : k = n
    · subst hkn
      have hkm : k ≠ m := h
      simp [singleB, hkm, sub_zero, abs_of_pos x.property, le_max_left]
    · by_cases hkm : k = m
      · subst hkm
        simp [singleB, hkn, zero_sub, abs_neg, abs_of_pos y.property, le_max_right]
      · simp [singleB, hkn, hkm, le_max_of_le_left (le_of_lt x.property)]
  · apply max_le
    · have hn := norm_coe_le_norm (singleB n x.val - singleB m y.val) n
      have hnn : (singleB n x.val - singleB m y.val) n = x.val := by
        simp [singleB, h]
      rw [hnn] at hn
      simpa [Real.norm_eq_abs, abs_of_pos x.property] using hn
    · have hm := norm_coe_le_norm (singleB n x.val - singleB m y.val) m
      have hmm : (singleB n x.val - singleB m y.val) m = -y.val := by
        simp [singleB, h, Ne.symm h]
      rw [hmm] at hm
      simpa [Real.norm_eq_abs, abs_of_pos y.property] using hm

/-- Scale arm `n` by `c n`. -/
def Fmap (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) : M → M
  | none => none
  | some (n, x) => some (n, ⟨c n * x.val, mul_pos (hc n) x.property⟩)

lemma Fmap_o (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) : Fmap c hc o = o := rfl

lemma Fmap_armPt (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (n : ℕ) (x : P) :
    Fmap c hc (armPt n x) = armPt n ⟨c n * x.val, mul_pos (hc n) x.property⟩ := rfl

lemma Fmap_left_inv (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) :
    ∀ p, Fmap (fun n => (c n)⁻¹) (fun n => inv_pos.2 (hc n)) (Fmap c hc p) = p := by
  intro p
  cases p with
  | none => rfl
  | some p =>
      obtain ⟨n, x⟩ := p
      apply congrArg (fun z : P => armPt n z)
      apply Subtype.ext
      simp [Fmap, inv_mul_cancel_left₀ (ne_of_gt (hc n))]

lemma Fmap_right_inv (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) :
    ∀ p, Fmap c hc (Fmap (fun n => (c n)⁻¹) (fun n => inv_pos.2 (hc n)) p) = p := by
  intro p
  cases p with
  | none => rfl
  | some p =>
      obtain ⟨n, x⟩ := p
      apply congrArg (fun z : P => armPt n z)
      apply Subtype.ext
      simp [mul_inv_cancel_left₀ (ne_of_gt (hc n))]

lemma Fmap_bijective (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) : Function.Bijective (Fmap c hc) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨Fmap (fun n => (c n)⁻¹) (fun n => inv_pos.2 (hc n)), Fmap_left_inv c hc, Fmap_right_inv c hc⟩

lemma Fmap_injective (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) : Function.Injective (Fmap c hc) :=
  (Fmap_bijective c hc).1

/-- The original distance from the centre to an arm point. -/
lemma dist_o_armPt (n : ℕ) (x : P) : dist o (armPt n x) = x.val := dist_none_some n x

/-- Key property: a point is at least as far from any point outside its arm as from `o`. -/
lemma dist_o_le_dist_of_ne_arm {n m : ℕ} (h : n ≠ m) (x : P) (y : P) :
    dist o (armPt n x) ≤ dist (armPt n x) (armPt m y) := by
  rw [dist_o_armPt, dist_some_ne h]
  exact le_max_left _ _

/-- Scaling an arm scales all distances inside that arm, including distances to `o`. -/
lemma dist_Fmap_same_arm (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (n : ℕ) (x y : P) :
    dist (Fmap c hc (armPt n x)) (Fmap c hc (armPt n y)) = c n * dist (armPt n x) (armPt n y) := by
  simp only [Fmap_armPt]
  rw [dist_some_same, dist_some_same]
  have : c n * x.val - c n * y.val = c n * (x.val - y.val) := by ring
  rw [this, abs_mul, abs_of_pos (hc n)]

lemma dist_Fmap_o_armPt (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (n : ℕ) (x : P) :
    dist (Fmap c hc o) (Fmap c hc (armPt n x)) = c n * dist o (armPt n x) := by
  simp only [Fmap_o, Fmap_armPt]
  rw [dist_o_armPt, dist_o_armPt]

lemma dist_Fmap_o_le_dist_of_ne_arm (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) {n m : ℕ}
    (h : n ≠ m) (x : P) (y : P) :
    dist (Fmap c hc o) (Fmap c hc (armPt n x)) ≤
      dist (Fmap c hc (armPt n x)) (Fmap c hc (armPt m y)) := by
  simp only [Fmap_o, Fmap_armPt]
  rw [dist_o_armPt, dist_some_ne h]
  exact le_max_left _ _

lemma dist_Fmap_o_armPt_pos (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (n : ℕ) (x : P) :
    0 < dist (Fmap c hc o) (Fmap c hc (armPt n x)) := by
  rw [dist_Fmap_o_armPt, dist_o_armPt]
  exact mul_pos (hc n) x.property

lemma eq_o_or_armPt (p : M) : p = o ∨ ∃ n x, p = armPt n x := by
  cases p with
  | none => exact Or.inl rfl
  | some p =>
      obtain ⟨n, x⟩ := p
      exact Or.inr ⟨n, x, rfl⟩

lemma armPt_ne_o (n : ℕ) (x : P) : armPt n x ≠ o := by
  intro h
  simp [armPt, o] at h

lemma armPt_inj {n m : ℕ} {x : P} {y : P} (h : armPt n x = armPt m y) : n = m ∧ x = y := by
  have hs : (some (n, x) : M) = some (m, y) := h
  injection hs with h'
  injection h' with hn hx
  exact ⟨hn, hx⟩

/-- A ball centred at an arm point and no larger than its distance to `o` stays in that arm. -/
lemma ball_subset_arm (n : ℕ) (x : P) (r : ℝ) (hr : r ≤ x.val) :
    Metric.ball (armPt n x) r ⊆ {p | ∃ y : P, p = armPt n y} := by
  intro p hp
  have hlt : dist p (armPt n x) < r := Metric.mem_ball.1 hp
  rcases eq_o_or_armPt p with rfl | ⟨m, y, rfl⟩
  · exfalso
    have : dist o (armPt n x) < r := hlt
    rw [dist_o_armPt] at this
    exact not_lt_of_ge hr this
  · by_cases hmn : n = m
    · subst hmn
      exact ⟨y, rfl⟩
    · exfalso
      have hle := dist_o_le_dist_of_ne_arm hmn x y
      rw [dist_o_armPt] at hle
      have hlt' : dist (armPt n x) (armPt m y) < r := by
        rwa [dist_comm] at hlt
      exact not_lt_of_ge (le_trans hr hle) hlt'

/-- Away from `V`, all images under `Fmap` are uniformly far from `Fmap '' V`. -/
lemma exists_lower_bound_Fmap_dist (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (A : Set M) (n : ℕ)
    (V : Set ↥A) (hVclosed : IsClosed V)
    (hVarm : ∀ a ∈ V, ∃ x : P, (a : M) = armPt n x)
    (haway : o ∈ A → ∃ δ > 0, ∀ a ∈ V, δ ≤ dist o (a : M))
    (a : ↥A) (haV : a ∉ V) :
    ∃ ρ > 0, ∀ v ∈ V, ρ ≤ dist (Fmap c hc (a : M)) (Fmap c hc (v : M)) := by
  rcases eq_o_or_armPt (a : M) with ha | ⟨m, y, ha⟩
  · have hoA : o ∈ A := ha ▸ a.2
    obtain ⟨δ, hδ, hδV⟩ := haway hoA
    refine ⟨c n * δ, mul_pos (hc n) hδ, ?_⟩
    intro v hv
    obtain ⟨x, hx⟩ := hVarm v hv
    have hvdist : dist o (v : M) = x.val := by rw [hx, dist_o_armPt]
    have hle := hδV v hv
    rw [hvdist] at hle
    rw [ha, Fmap_o, hx, Fmap_armPt, dist_o_armPt]
    exact mul_le_mul_of_nonneg_left hle (le_of_lt (hc n))
  · by_cases hmn : m = n
    · subst hmn
      have hopen : IsOpen Vᶜ := hVclosed.isOpen_compl
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen a haV
      refine ⟨c m * ε, mul_pos (hc m) hε, ?_⟩
      intro v hv
      obtain ⟨x, hx⟩ := hVarm v hv
      have hnot : ¬ dist (a : M) (v : M) < ε := by
        intro hlt
        have hmem := hball (show v ∈ Metric.ball a ε from by
          rw [Metric.mem_ball, dist_comm]
          simpa [Subtype.dist_eq] using hlt)
        exact hmem hv
      have hge : ε ≤ dist (a : M) (v : M) := le_of_not_gt hnot
      rw [ha, hx] at hge
      rw [ha, hx, dist_Fmap_same_arm]
      exact mul_le_mul_of_nonneg_left hge (le_of_lt (hc m))
    · refine ⟨c m * y.val, mul_pos (hc m) y.property, ?_⟩
      intro v hv
      obtain ⟨x, hx⟩ := hVarm v hv
      have hle := dist_Fmap_o_le_dist_of_ne_arm c hc hmn y x
      rw [dist_Fmap_o_armPt, dist_o_armPt] at hle
      rw [ha, hx]
      exact hle

/-- Near a point of `V`, all preimages under `Fmap` stay in `V`. -/
lemma exists_radius_Fmap_dist_of_mem (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (A : Set M) (n : ℕ)
    (V : Set ↥A) (hVopen : IsOpen V)
    (hVarm : ∀ a ∈ V, ∃ x : P, (a : M) = armPt n x)
    (a : ↥A) (haV : a ∈ V) :
    ∃ ε' > 0, ∀ b : ↥A, dist (Fmap c hc (a : M)) (Fmap c hc (b : M)) < ε' → b ∈ V := by
  obtain ⟨x, hx⟩ := hVarm a haV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVopen a haV
  refine ⟨min (c n * ε) (c n * x.val),
    lt_min (mul_pos (hc n) hε) (mul_pos (hc n) x.property), ?_⟩
  intro b hdist
  rcases eq_o_or_armPt (b : M) with hb | ⟨m, y, hb⟩
  · exfalso
    have hdist' : dist (Fmap c hc (a : M)) (Fmap c hc o) < min (c n * ε) (c n * x.val) := by
      rw [← hb]
      exact hdist
    have heq : dist (Fmap c hc (a : M)) (Fmap c hc o) = c n * x.val := by
      rw [hx, Fmap_o, dist_comm, Fmap_armPt, dist_o_armPt]
    rw [heq] at hdist'
    exact not_lt_of_ge (min_le_right _ _) hdist'
  · by_cases hmn : m = n
    · subst hmn
      have hF : dist (Fmap c hc (a : M)) (Fmap c hc (b : M)) =
          c m * dist (a : M) (b : M) := by
        rw [hx, hb]
        exact dist_Fmap_same_arm c hc m x y
      rw [hF] at hdist
      have hlt : dist (a : M) (b : M) < ε := by
        have h1 := lt_of_lt_of_le hdist (min_le_left _ _)
        exact lt_of_mul_lt_mul_left h1 (le_of_lt (hc m))
      exact hball (show b ∈ Metric.ball a ε from by
        rw [Metric.mem_ball, dist_comm]
        simpa [Subtype.dist_eq] using hlt)
    · exfalso
      have hle := dist_Fmap_o_le_dist_of_ne_arm c hc (fun h => hmn h.symm) x y
      rw [dist_Fmap_o_armPt, dist_o_armPt] at hle
      rw [hx, hb] at hdist
      exact not_lt_of_ge (le_trans (min_le_right _ _) hle) hdist

/-- The restriction of `Fmap` to a set `A`, landing in its image. -/
def fA (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (A : Set M) : ↥A → ↥(Fmap c hc '' A) :=
  fun a => ⟨Fmap c hc a.1, mem_image_of_mem _ a.2⟩

lemma fA_bijective (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (A : Set M) :
    Function.Bijective (fA c hc A) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply Fmap_injective c hc
    exact congrArg Subtype.val h
  · intro b
    obtain ⟨y, hyA, hyb⟩ := b.2
    exact ⟨⟨y, hyA⟩, Subtype.ext hyb⟩

/-- Scaling arms preserves clopen pieces that lie in one arm and, if `o ∈ A`, stay away from `o`. -/
lemma transfer_clopen (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (A : Set M) (n : ℕ)
    (V : Set ↥A) (hVclop : IsClopen V)
    (hVarm : ∀ a ∈ V, ∃ x : P, (a : M) = armPt n x)
    (haway : o ∈ A → ∃ δ > 0, ∀ a ∈ V, δ ≤ dist o (a : M)) :
    IsClopen (fA c hc A '' V) := by
  have hbij := fA_bijective c hc A
  refine ⟨?_, ?_⟩
  · apply isOpen_compl_iff.1
    apply Metric.isOpen_iff.2
    intro b hb
    obtain ⟨y, hyA, hyb⟩ := b.2
    let a : ↥A := ⟨y, hyA⟩
    have ha1 : (a : M) = y := rfl
    have hb1 : (b : M) = Fmap c hc (a : M) := hyb.symm
    have haV : a ∉ V := by
      intro hav
      apply hb
      exact ⟨a, hav, Subtype.ext hyb⟩
    obtain ⟨ρ, hρ, hbound⟩ := exists_lower_bound_Fmap_dist c hc A n V hVclop.1 hVarm haway a haV
    refine ⟨ρ, hρ, ?_⟩
    intro b' hb'
    intro hb'W
    obtain ⟨v, hvV, hvb'⟩ := hb'W
    have hb'1 : (b' : M) = Fmap c hc (v : M) := by
      have := congrArg Subtype.val hvb'
      exact this.symm
    have hdist : dist (Fmap c hc (a : M)) (Fmap c hc (v : M)) < ρ := by
      have hlt := Metric.mem_ball.1 hb'
      have hdist' : dist (b' : M) (b : M) < ρ := hlt
      rw [hb'1, hb1] at hdist'
      rwa [dist_comm] at hdist'
    exact not_lt_of_ge (hbound v hvV) hdist
  · apply Metric.isOpen_iff.2
    intro b hb
    obtain ⟨a, haV, rfl⟩ := hb
    obtain ⟨ε', hε', hball⟩ := exists_radius_Fmap_dist_of_mem c hc A n V hVclop.2 hVarm a haV
    refine ⟨ε', hε', ?_⟩
    intro b' hb'
    obtain ⟨y, hyA, hyb⟩ := b'.2
    let a' : ↥A := ⟨y, hyA⟩
    have hb'1 : (b' : M) = Fmap c hc (a' : M) := hyb.symm
    have hdist : dist (Fmap c hc (a : M)) (Fmap c hc (a' : M)) < ε' := by
      have hlt := Metric.mem_ball.1 hb'
      have hdist' : dist (b' : M) (fA c hc A a : M) < ε' := hlt
      rw [hb'1] at hdist'
      exact dist_comm (Fmap c hc (a' : M)) (Fmap c hc (a : M)) ▸ hdist'
    exact ⟨a', hball a' hdist, Subtype.ext hyb⟩

/-- The points of one arm, excluding the centre. -/
def armSet (n : ℕ) : Set M := {p | ∃ x : P, p = armPt n x}

lemma isOpen_armSet (n : ℕ) : IsOpen (armSet n) := by
  apply Metric.isOpen_iff.2
  intro p hp
  obtain ⟨x, rfl⟩ := hp
  exact ⟨x.val, x.property, ball_subset_arm n x x.val (le_refl _)⟩

/-- If `o ∉ A`, each arm is clopen in the subspace `A`. -/
lemma isClopen_armSet_subtype (A : Set M) (hoA : o ∉ A) (n : ℕ) :
    IsClopen {a : ↥A | (a : M) ∈ armSet n} := by
  refine ⟨?_, ?_⟩
  · apply isOpen_compl_iff.1
    apply Metric.isOpen_iff.2
    intro a ha
    rcases eq_o_or_armPt (a : M) with haO | ⟨m, y, haM⟩
    · exact False.elim (hoA (haO ▸ a.2))
    · have hmn : m ≠ n := by
        intro h
        apply ha
        exact ⟨y, by rw [haM, h]⟩
      refine ⟨y.val, y.property, ?_⟩
      intro b hb hbArm
      have hbM : (b : M) ∈ Metric.ball (armPt m y) y.val := by
        have := Metric.mem_ball.1 hb
        simpa [Subtype.dist_eq, haM] using this
      obtain ⟨y', hy'⟩ := ball_subset_arm m y y.val (le_refl _) hbM
      obtain ⟨x, hx⟩ := hbArm
      have hinj := armPt_inj (hy'.symm.trans hx)
      exact hmn hinj.1
  · apply Metric.isOpen_iff.2
    intro a ha
    obtain ⟨x, hx⟩ := ha
    refine ⟨x.val, x.property, ?_⟩
    intro b hb
    have hbM : (b : M) ∈ Metric.ball (armPt n x) x.val := by
      have := Metric.mem_ball.1 hb
      simpa [Subtype.dist_eq, hx] using this
    exact ball_subset_arm n x x.val (le_refl _) hbM

/-- Intersecting an away-from-`o` clopen set with one arm preserves clopenness. -/
lemma isClopen_inter_arm_subtype_of_away (A : Set M) (V0 : Set ↥A) (hV0clop : IsClopen V0)
    (n : ℕ) (hδ : ∃ δ > 0, ∀ a ∈ V0, δ ≤ dist o (a : M)) :
    IsClopen (V0 ∩ {a : ↥A | (a : M) ∈ armSet n}) := by
  obtain ⟨δ, hδ, hδV⟩ := hδ
  refine ⟨?_, hV0clop.2.inter ((isOpen_armSet n).preimage continuous_subtype_val)⟩
  apply isOpen_compl_iff.1
  apply Metric.isOpen_iff.2
  intro a ha
  rcases eq_o_or_armPt (a : M) with haO | ⟨m, y, haM⟩
  · refine ⟨δ, hδ, ?_⟩
    intro b hb hbW
    have hdist : dist (b : M) o < δ := by
      have := Metric.mem_ball.1 hb
      simpa [Subtype.dist_eq, haO] using this
    have hge := hδV b hbW.1
    rw [dist_comm] at hdist
    exact not_lt_of_ge hge hdist
  · by_cases hmn : m = n
    · subst hmn
      have haV0 : a ∉ V0 := by
        intro hav
        apply ha
        exact ⟨hav, ⟨y, haM⟩⟩
      have hopen := hV0clop.1.isOpen_compl
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen a haV0
      exact ⟨ε, hε, fun b hb hbW => (hball hb) hbW.1⟩
    · refine ⟨δ, hδ, ?_⟩
      intro b hb hbW
      obtain ⟨x, hx⟩ := hbW.2
      have hdist : dist (b : M) (a : M) < δ := by
        simpa [Subtype.dist_eq] using Metric.mem_ball.1 hb
      have hge1 := hδV b hbW.1
      have hxval : dist o (b : M) = x.val := by rw [hx, dist_o_armPt]
      rw [hxval] at hge1
      have hle := dist_o_le_dist_of_ne_arm (n := n) (m := m) (fun h => hmn h.symm) x y
      rw [dist_o_armPt] at hle
      have hdist' : dist (armPt n x) (armPt m y) < δ := by
        rwa [hx, haM] at hdist
      exact not_lt_of_ge (le_trans hge1 hle) hdist'

/-- Every nontrivial clopen piece contains a nontrivial clopen piece lying in one arm,
away from `o` when `o ∈ A`. -/
lemma exists_single_arm_clopen (A : Set M) (V : Set ↥A) (hVclop : IsClopen V)
    (hVne : V.Nonempty) (hVuniv : V ≠ univ) :
    ∃ n : ℕ, ∃ W : Set ↥A, IsClopen W ∧ W.Nonempty ∧ W ≠ univ ∧
      (∀ a ∈ W, ∃ x : P, (a : M) = armPt n x) ∧
      (o ∈ A → ∃ δ > 0, ∀ a ∈ W, δ ≤ dist o (a : M)) := by
  by_cases hoA : o ∈ A
  · let aO : ↥A := ⟨o, hoA⟩
    have hV0 : ∃ V0 : Set ↥A, IsClopen V0 ∧ V0.Nonempty ∧ V0 ≠ univ ∧ aO ∉ V0 := by
      by_cases hoV : aO ∈ V
      · refine ⟨Vᶜ, hVclop.compl, nonempty_compl.2 hVuniv, compl_ne_univ.2 hVne, ?_⟩
        exact fun h => h hoV
      · exact ⟨V, hVclop, hVne, hVuniv, hoV⟩
    obtain ⟨V0, hV0clop, hV0ne, hV0univ, haOV0⟩ := hV0
    have hopen := hV0clop.1.isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen aO haOV0
    have hδV : ∀ a ∈ V0, δ ≤ dist o (a : M) := by
      intro a ha
      by_contra hlt
      have hlt' : dist (a : M) o < δ := by
        have := lt_of_not_ge hlt
        rwa [dist_comm] at this
      exact (hball (Metric.mem_ball.2 (by simpa [Subtype.dist_eq, aO] using hlt'))) ha
    obtain ⟨a0, ha0⟩ := hV0ne
    rcases eq_o_or_armPt (a0 : M) with ha0O | ⟨n, x, ha0M⟩
    · have ha0eq : a0 = aO := Subtype.ext ha0O
      exact False.elim (haOV0 (ha0eq ▸ ha0))
    · refine ⟨n, V0 ∩ {a : ↥A | (a : M) ∈ armSet n},
        isClopen_inter_arm_subtype_of_away A V0 hV0clop n ⟨δ, hδ, hδV⟩,
        ⟨a0, ha0, ⟨x, ha0M⟩⟩, ?_, fun a ha => ha.2, fun _ => ⟨δ, hδ, fun a ha => hδV a ha.1⟩⟩
      intro hWuniv
      apply haOV0
      have : aO ∈ V0 ∩ {a : ↥A | (a : M) ∈ armSet n} := by
        rw [hWuniv]
        exact mem_univ _
      exact this.1
  · by_cases hsingle : ∃ n, ∀ a ∈ V, ∃ x : P, (a : M) = armPt n x
    · obtain ⟨n, hn⟩ := hsingle
      exact ⟨n, V, hVclop, hVne, hVuniv, hn, fun ho => False.elim (hoA ho)⟩
    · obtain ⟨a0, ha0⟩ := hVne
      rcases eq_o_or_armPt (a0 : M) with ha0O | ⟨n, x, ha0M⟩
      · exact False.elim (hoA (ha0O ▸ a0.2))
      · have hex : ∃ a ∈ V, ¬ ∃ x : P, (a : M) = armPt n x := by
          by_contra h
          apply hsingle
          refine ⟨n, fun a ha => ?_⟩
          by_contra hna
          exact h ⟨a, ha, hna⟩
        obtain ⟨a1, ha1V, ha1n⟩ := hex
        refine ⟨n, V ∩ {a : ↥A | (a : M) ∈ armSet n},
          hVclop.inter (isClopen_armSet_subtype A hoA n),
          ⟨a0, ha0, ⟨x, ha0M⟩⟩, ?_, fun a ha => ha.2, fun ho => False.elim (hoA ho)⟩
        intro hWuniv
        apply ha1n
        have : a1 ∈ V ∩ {a : ↥A | (a : M) ∈ armSet n} := by
          rw [hWuniv]
          exact mem_univ _
        exact this.2

/-- If `A` is disconnected, so is its image under any positive arm scaling. -/
lemma not_isConnected_image_of_not_isConnected (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (A : Set M)
    (hA : ¬ IsConnected A) : ¬ IsConnected (Fmap c hc '' A) := by
  intro hF
  by_cases hAne : A.Nonempty
  · have hcs : ¬ ConnectedSpace ↥A := fun h => hA (isConnected_iff_connectedSpace.2 h)
    have hex : ∃ V : Set ↥A, IsClopen V ∧ V.Nonempty ∧ V ≠ univ := by
      by_contra h
      apply hcs
      apply connectedSpace_iff_clopen.2
      refine ⟨hAne.to_subtype, ?_⟩
      intro V hV
      by_cases hVe : V = ∅
      · exact Or.inl hVe
      · right
        by_contra hVu
        exact h ⟨V, hV, nonempty_iff_ne_empty.2 hVe, hVu⟩
    obtain ⟨V, hVclop, hVne, hVuniv⟩ := hex
    obtain ⟨n, W, hWclop, hWne, hWuniv, hWarm, haway⟩ :=
      exists_single_arm_clopen A V hVclop hVne hVuniv
    have hWclop' := transfer_clopen c hc A n W hWclop hWarm haway
    have hFcs : ¬ ConnectedSpace ↥(Fmap c hc '' A) := by
      intro h
      have hcase := (connectedSpace_iff_clopen.1 h).2 (fA c hc A '' W) hWclop'
      rcases hcase with hEmpty | hUniv
      · obtain ⟨a, ha⟩ := hWne
        have hmem : fA c hc A a ∈ fA c hc A '' W := ⟨a, ha, rfl⟩
        rw [hEmpty] at hmem
        simpa using hmem
      · apply hWuniv
        apply eq_univ_of_forall
        intro a
        have hmem : fA c hc A a ∈ fA c hc A '' W := by
          rw [hUniv]
          exact mem_univ _
        obtain ⟨b, hbW, hba⟩ := hmem
        have := (fA_bijective c hc A).1 hba
        exact this ▸ hbW
    exact hFcs (isConnected_iff_connectedSpace.1 hF)
  · apply hAne
    obtain ⟨y, hy⟩ := hF.nonempty
    obtain ⟨a, haA, _⟩ := hy
    exact ⟨a, haA⟩

/-- Positive arm scaling preserves and reflects connectedness. -/
lemma isConnected_image_iff (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (A : Set M) :
    IsConnected A ↔ IsConnected (Fmap c hc '' A) := by
  constructor
  · intro hA
    by_contra hF
    have h := not_isConnected_image_of_not_isConnected (fun n => (c n)⁻¹)
      (fun n => inv_pos.2 (hc n)) (Fmap c hc '' A) hF
    have heq : Fmap (fun n => (c n)⁻¹) (fun n => inv_pos.2 (hc n)) '' (Fmap c hc '' A) = A := by
      ext p
      constructor
      · rintro ⟨q, ⟨a, haA, rfl⟩, rfl⟩
        simpa [Fmap_left_inv c hc a] using haA
      · intro hp
        exact ⟨Fmap c hc p, ⟨p, hp, rfl⟩, Fmap_left_inv c hc p⟩
    rw [heq] at h
    exact h hA
  · intro hF
    by_contra hA
    exact not_isConnected_image_of_not_isConnected c hc A hA hF

/-- The scaling used for the counterexample topology: arm `n` is shrunk by `1/(n+1)`. -/
noncomputable def c0 : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)

lemma c0_pos : ∀ n, 0 < c0 n := by
  intro n
  unfold c0
  positivity

/-- A different metrizable topology with the same connected sets. -/
noncomputable def τ' : TopologicalSpace M := TopologicalSpace.induced (Fmap c0 c0_pos) inferInstance

lemma metrizable_tau' : @MetrizableSpace M τ' := by
  letI : MetricSpace M := MetricSpace.induced (Fmap c0 c0_pos) (Fmap_injective c0 c0_pos) inferInstance
  have hτ : τ' = (inferInstance : TopologicalSpace M) := rfl
  rw [hτ]
  exact inferInstance

/-- The scaling map and its inverse are continuous between `τ'` and the original topology. -/
lemma isConnected_tau'_iff (A : Set M) :
    @IsConnected M τ' A ↔ IsConnected A := by
  let d : ℕ → ℝ := fun n => (c0 n)⁻¹
  have hd : ∀ n, 0 < d n := fun n => inv_pos.2 (c0_pos n)
  have hFcont : @Continuous M M τ' inferInstance (Fmap c0 c0_pos) := continuous_induced_dom
  have hgcont : @Continuous M M inferInstance τ' (Fmap d hd) := by
    apply continuous_induced_rng.2
    have hFg : Fmap c0 c0_pos ∘ Fmap d hd = id := funext (Fmap_right_inv c0 c0_pos)
    rw [hFg]
    exact continuous_id
  constructor
  · intro hA
    have hFA := @IsConnected.image M M τ' inferInstance A hA (Fmap c0 c0_pos)
      (@Continuous.continuousOn M M τ' inferInstance (Fmap c0 c0_pos) A hFcont)
    exact (isConnected_image_iff c0 c0_pos A).2 hFA
  · intro hA
    have hFA := (isConnected_image_iff c0 c0_pos A).1 hA
    have h := @IsConnected.image M M inferInstance τ' (Fmap c0 c0_pos '' A) hFA (Fmap d hd)
      (@Continuous.continuousOn M M inferInstance τ' (Fmap d hd) (Fmap c0 c0_pos '' A) hgcont)
    have hgF : Fmap d hd ∘ Fmap c0 c0_pos = id := funext (Fmap_left_inv c0 c0_pos)
    have heq : Fmap d hd '' (Fmap c0 c0_pos '' A) = A := by rw [← image_comp, hgF, image_id]
    rwa [heq] at h

lemma tau_ne_tau' : (inferInstance : TopologicalSpace M) ≠ τ' := by
  intro hEq
  let U : Set M := Metric.ball o (1 / 2 : ℝ)
  have hUopen : @IsOpen M τ' U := by
    have hU : @IsOpen M (inferInstance : TopologicalSpace M) U := Metric.isOpen_ball
    exact hEq ▸ hU
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hUopen
  have hoU : o ∈ U := Metric.mem_ball_self (by norm_num)
  have hoV : o ∈ V := by
    have hpre : o ∈ Fmap c0 c0_pos ⁻¹' V := by rwa [hVU]
    simpa [Fmap_o] using hpre
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV o hoV
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  let p : M := armPt n ⟨1, one_pos⟩
  have hdist : dist (Fmap c0 c0_pos p) o = c0 n := by
    rw [dist_comm, ← Fmap_o c0 c0_pos, dist_Fmap_o_armPt, dist_o_armPt]
    simp [c0]
  have hpV : Fmap c0 c0_pos p ∈ V := by
    apply hrV
    rw [Metric.mem_ball, hdist]
    exact hn
  have hpU : p ∈ U := by
    have hpre : p ∈ Fmap c0 c0_pos ⁻¹' V := hpV
    rwa [hVU] at hpre
  have hpnot : p ∉ U := by
    intro hp
    have := Metric.mem_ball.1 hp
    rw [dist_comm, dist_o_armPt] at this
    norm_num at this
  exact hpnot hpU

/-- The range of the embedding is closed; this is what makes the hedgehog complete. -/
lemma isClosed_range_Φ : IsClosed (Set.range Φ) := by
  apply IsSeqClosed.isClosed
  intro u f hu hconv
  choose p hp using hu
  by_cases hf0 : f = 0
  · exact ⟨o, by simp [Φ_o, hf0]⟩
  · have hex : ∃ n, f n ≠ 0 := by
      by_contra h
      apply hf0
      ext m
      have hm := not_exists.1 h m
      simpa using not_not.1 hm
    obtain ⟨n, hn⟩ := hex
    have hpt : Tendsto (fun k => u k n) atTop (𝓝 (f n)) :=
      ((continuous_eval_const n).tendsto f).comp hconv
    have hne : ∀ᶠ k in atTop, u k n ≠ 0 := hpt.eventually (eventually_ne_nhds hn)
    obtain ⟨K, hK⟩ := eventually_atTop.1 hne
    have hpk : ∀ k ≥ K, ∃ x : P, u k = singleB n x.val := by
      intro k hk
      have hku := hK k hk
      rcases eq_o_or_armPt (p k) with hpko | ⟨m, x, hpm⟩
      · exfalso
        apply hku
        rw [← hp k, hpko, Φ_o]
        rfl
      · by_cases hmn : m = n
        · subst hmn
          exact ⟨x, by rw [← hp k, hpm, Φ_armPt]⟩
        · exfalso
          apply hku
          rw [← hp k, hpm, Φ_armPt]
          simp [singleB, Ne.symm hmn]
    have hfnn : 0 ≤ f n := by
      apply ge_of_tendsto hpt
      exact eventually_atTop.2 ⟨K, fun k hk => by
        obtain ⟨x, hx⟩ := hpk k hk
        rw [hx]
        simp [singleB, le_of_lt x.property]⟩
    have hfpos : 0 < f n := lt_of_le_of_ne hfnn (fun h => hn h.symm)
    refine ⟨armPt n ⟨f n, hfpos⟩, ?_⟩
    ext m
    by_cases hmn : m = n
    · subst hmn
      simp [Φ_armPt, singleB]
    · have hmt : Tendsto (fun k => u k m) atTop (𝓝 (f m)) :=
        ((continuous_eval_const m).tendsto f).comp hconv
      have hzero : ∀ᶠ k in atTop, u k m = 0 := eventually_atTop.2 ⟨K, fun k hk => by
        obtain ⟨x, hx⟩ := hpk k hk
        rw [hx]
        simp [singleB, hmn]⟩
      have h0 : Tendsto (fun k => u k m) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (hzero.mono fun k hk => hk.symm)
      have hf0m : f m = 0 := tendsto_nhds_unique hmt h0
      simp [Φ_armPt, singleB, hmn, hf0m]

/-- The hedgehog with the supremum metric is complete. -/
instance : CompleteSpace M := by
  apply complete_of_cauchySeq_tendsto
  intro u hu
  have hiso : Isometry Φ := fun _ _ => rfl
  have hcu : CauchySeq (Φ ∘ u) := hiso.uniformContinuous.comp_cauchySeq hu
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcu
  have hfmem : f ∈ Set.range Φ :=
    isClosed_range_Φ.mem_of_tendsto hf (Eventually.of_forall fun k => ⟨u k, rfl⟩)
  obtain ⟨p, hp⟩ := hfmem
  refine ⟨p, ?_⟩
  apply tendsto_iff_dist_tendsto_zero.2
  have hdist := tendsto_iff_dist_tendsto_zero.1 hf
  simpa [hp, dist_def] using hdist

lemma complete_metrizable_M : IsCompletelyMetrizableSpace M := inferInstance

/-- Parametrize one arm of the hedgehog by the real line; nonpositive reals map to the centre. -/
noncomputable def armMap (n : ℕ) (r : ℝ) : M :=
  if h : 0 < r then armPt n ⟨r, h⟩ else o

lemma armMap_of_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : armMap n r = armPt n ⟨r, hr⟩ := dif_pos hr

lemma armMap_of_nonpos (n : ℕ) {r : ℝ} (hr : ¬ 0 < r) : armMap n r = o := dif_neg hr

lemma dist_armMap_le (n : ℕ) (a b : ℝ) : dist (armMap n a) (armMap n b) ≤ dist a b := by
  by_cases ha : 0 < a <;> by_cases hb : 0 < b
  · rw [armMap_of_pos n ha, armMap_of_pos n hb, dist_some_same, Real.dist_eq]
  · have hbb : b ≤ 0 := le_of_not_gt hb
    rw [armMap_of_pos n ha, armMap_of_nonpos n hb, dist_comm, dist_o_armPt, Real.dist_eq]
    simp only []
    rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hbb ha))]
    linarith
  · have haa : a ≤ 0 := le_of_not_gt ha
    rw [armMap_of_nonpos n ha, armMap_of_pos n hb, dist_o_armPt, Real.dist_eq]
    simp only []
    rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_lt haa hb))]
    linarith
  · rw [armMap_of_nonpos n ha, armMap_of_nonpos n hb, dist_self]
    exact dist_nonneg

lemma continuous_armMap (n : ℕ) : Continuous (armMap n) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  exact ⟨ε, hε, fun a h => lt_of_le_of_lt (dist_armMap_le n a b) h⟩

/-- The range of the arm parametrization. -/
lemma range_armMap (n : ℕ) :
    Set.range (armMap n) = {p | p = o ∨ ∃ x : P, p = armPt n x} := by
  ext p
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : 0 < r
    · exact Or.inr ⟨⟨r, hr⟩, armMap_of_pos n hr⟩
    · exact Or.inl (armMap_of_nonpos n hr)
  · rintro (rfl | ⟨x, rfl⟩)
    · exact ⟨0, armMap_of_nonpos n (lt_irrefl 0)⟩
    · refine ⟨x.1, ?_⟩
      rw [armMap_of_pos n x.2]

lemma isPreconnected_arm (n : ℕ) : IsPreconnected {p : M | p = o ∨ ∃ x : P, p = armPt n x} := by
  rw [← range_armMap n]
  exact isPreconnected_range (continuous_armMap n)

lemma o_mem_arm (n : ℕ) : o ∈ {p : M | p = o ∨ ∃ x : P, p = armPt n x} := Or.inl rfl

lemma univ_eq_iUnion_arm : (Set.univ : Set M) = ⋃ n, {p : M | p = o ∨ ∃ x : P, p = armPt n x} := by
  ext p
  simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
  rcases eq_o_or_armPt p with rfl | ⟨n, x, rfl⟩
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨n, Or.inr ⟨x, rfl⟩⟩

instance : ConnectedSpace M := by
  rw [connectedSpace_iff_univ]
  refine ⟨⟨o, Set.mem_univ o⟩, ?_⟩
  rw [univ_eq_iUnion_arm]
  exact isPreconnected_iUnion ⟨o, Set.mem_iInter.2 fun n => o_mem_arm n⟩ fun n => isPreconnected_arm n

/-- Balls in the hedgehog are preconnected: they are unions of arm segments through a common point. -/
lemma isPreconnected_ball (p : M) {r : ℝ} (hr : 0 < r) : IsPreconnected (Metric.ball p r) := by
  by_cases ho : dist o p < r
  · apply isPreconnected_of_forall o
    intro y hy
    rcases eq_o_or_armPt y with rfl | ⟨m, z, rfl⟩
    · exact ⟨{o}, Set.singleton_subset_iff.2 (Metric.mem_ball.2 ho), rfl, rfl,
        isPreconnected_singleton⟩
    · refine ⟨armMap m '' Set.uIcc 0 z.1, ?_, ?_, ?_,
        isPreconnected_uIcc.image _ (continuous_armMap m).continuousOn⟩
      · rintro q ⟨t, ht, rfl⟩
        rw [uIcc_of_le (le_of_lt z.2)] at ht
        by_cases h0 : 0 < t
        · rw [armMap_of_pos m h0, Metric.mem_ball]
          rcases eq_o_or_armPt p with rfl | ⟨n, x, rfl⟩
          · have hz : z.1 < r := by
              have hyd := Metric.mem_ball.1 hy
              rwa [dist_comm, dist_o_armPt] at hyd
            rw [dist_comm, dist_o_armPt]
            exact lt_of_le_of_lt ht.2 hz
          · by_cases hmn : m = n
            · subst hmn
              have hx : x.1 < r := by
                have := ho
                rwa [dist_o_armPt] at this
              have hyd := Metric.mem_ball.1 hy
              rw [dist_some_same, abs_lt] at hyd
              rw [dist_some_same, abs_lt]
              constructor <;> linarith [ht.1, ht.2]
            · have hyd := Metric.mem_ball.1 hy
              rw [dist_some_ne hmn] at hyd
              rw [dist_some_ne hmn]
              exact lt_of_le_of_lt
                (max_le (le_trans ht.2 (le_max_left _ _)) (le_max_right _ _)) hyd
        · have ht0 : t = 0 := le_antisymm (le_of_not_gt h0) ht.1
          subst ht0
          rw [armMap_of_nonpos m (lt_irrefl 0)]
          exact Metric.mem_ball.2 ho
      · exact ⟨0, Set.left_mem_uIcc, armMap_of_nonpos m (lt_irrefl 0)⟩
      · refine ⟨z.1, Set.right_mem_uIcc, ?_⟩
        rw [armMap_of_pos m z.2]
  · rcases eq_o_or_armPt p with rfl | ⟨n, x, rfl⟩
    · exact absurd (by simpa using hr) ho
    · have hrx : r ≤ x.1 := le_of_not_gt fun h => ho (by rwa [dist_o_armPt])
      apply isPreconnected_of_forall (armPt n x)
      intro y hy
      rcases eq_o_or_armPt y with rfl | ⟨m, z, rfl⟩
      · exact absurd (Metric.mem_ball.1 hy) ho
      · have hmn : m = n := by
          by_contra hmn
          have hyd := Metric.mem_ball.1 hy
          rw [dist_some_ne hmn] at hyd
          exact not_lt.2 hrx (lt_of_le_of_lt (le_max_right _ _) hyd)
        subst hmn
        refine ⟨armMap m '' Set.uIcc x.1 z.1, ?_, ?_, ?_,
          isPreconnected_uIcc.image _ (continuous_armMap m).continuousOn⟩
        · rintro q ⟨t, ht, rfl⟩
          have hpos : 0 < t := by
            rcases Set.mem_uIcc.1 ht with h | h
            · exact lt_of_lt_of_le (lt_of_lt_of_le hr hrx) h.1
            · exact lt_of_lt_of_le z.2 h.1
          rw [armMap_of_pos m hpos, Metric.mem_ball, dist_some_same]
          have hyd := Metric.mem_ball.1 hy
          rw [dist_some_same] at hyd
          have hd := Real.dist_left_le_of_mem_uIcc ht
          rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x.1 t, abs_sub_comm x.1 z.1] at hd
          exact lt_of_le_of_lt hd hyd
        · refine ⟨x.1, Set.left_mem_uIcc, ?_⟩
          rw [armMap_of_pos m x.2]
        · refine ⟨z.1, Set.right_mem_uIcc, ?_⟩
          rw [armMap_of_pos m z.2]

instance : LocallyConnectedSpace M := by
  apply locallyConnectedSpace_of_connected_bases (fun x r => Metric.ball x r) (fun _ r => 0 < r)
  · intro x
    exact Metric.nhds_basis_ball
  · intro x r hr
    exact isPreconnected_ball x hr

/-- Transport the counterexample along a bijection `e : X ≃ M`: the induced topologies
make `e` a homeomorphism, so all required properties carry over, while the two induced
topologies remain distinct because `e` is a bijection. -/
lemma counterexample_transport {X : Type*} (e : X ≃ M) :
    ∃ t : TopologicalSpace X, ∃ t' : TopologicalSpace X,
      @IsCompletelyMetrizableSpace X t ∧ @ConnectedSpace X t ∧ @LocallyConnectedSpace X t ∧
      @MetrizableSpace X t' ∧ (∀ A : Set X, @IsConnected X t A ↔ @IsConnected X t' A) ∧
      t ≠ t' := by
  let t := TopologicalSpace.induced e (inferInstance : TopologicalSpace M)
  let t' := TopologicalSpace.induced e τ'
  have hcont : @Continuous X M t inferInstance e := continuous_induced_dom
  have hcont' : @Continuous X M t' τ' e := continuous_induced_dom
  have hinv : @Continuous M X inferInstance t e.symm := by
    apply continuous_induced_rng.2
    rw [Equiv.self_comp_symm]
    exact @continuous_id M inferInstance
  have hinv' : @Continuous M X τ' t' e.symm := by
    apply continuous_induced_rng.2
    rw [Equiv.self_comp_symm]
    exact @continuous_id M τ'
  let h : @Homeomorph X M t inferInstance := @Homeomorph.mk X M t inferInstance e hcont hinv
  let h' : @Homeomorph X M t' τ' := @Homeomorph.mk X M t' τ' e hcont' hinv'
  have hcomp : @IsCompletelyMetrizableSpace X t := by
    letI : TopologicalSpace X := t
    exact h.isClosedEmbedding.IsCompletelyMetrizableSpace
  have hconn : @ConnectedSpace X t := by
    letI : TopologicalSpace X := t
    exact (Homeomorph.connectedSpace_iff h).2 inferInstance
  have hloc : @LocallyConnectedSpace X t := by
    letI : TopologicalSpace X := t
    exact h.locallyConnectedSpace
  have hmet : @MetrizableSpace X t' := by
    letI : TopologicalSpace X := t'
    letI : TopologicalSpace M := τ'
    haveI : MetrizableSpace M := metrizable_tau'
    exact h'.isEmbedding.metrizableSpace
  have hconniff : ∀ A : Set X, @IsConnected X t A ↔ @IsConnected X t' A := by
    intro A
    have h1 : @IsConnected M inferInstance (e '' A) ↔ @IsConnected X t A := by
      letI : TopologicalSpace X := t
      exact h.isConnected_image (s := A)
    have h3 : @IsConnected M τ' (e '' A) ↔ @IsConnected X t' A := by
      letI : TopologicalSpace X := t'
      letI : TopologicalSpace M := τ'
      exact h'.isConnected_image (s := A)
    exact h1.symm.trans ((isConnected_tau'_iff (e '' A)).symm.trans h3)
  have hne : t ≠ t' := by
    intro hEq
    apply tau_ne_tau'
    apply TopologicalSpace.ext
    funext U
    apply propext
    constructor
    · intro hU
      have hpre : @IsOpen X t (e ⁻¹' U) := by
        letI : TopologicalSpace X := t
        exact hcont.isOpen_preimage U hU
      rw [hEq] at hpre
      have hex : ∃ V, @IsOpen M τ' V ∧ e ⁻¹' V = e ⁻¹' U := by
        letI : TopologicalSpace X := t'
        letI : TopologicalSpace M := τ'
        exact isOpen_induced_iff.1 hpre
      obtain ⟨V, hV, hVU⟩ := hex
      have hVU' : V = U := e.surjective.preimage_injective hVU
      rwa [hVU'] at hV
    · intro hU
      have hpre : @IsOpen X t' (e ⁻¹' U) := by
        letI : TopologicalSpace X := t'
        letI : TopologicalSpace M := τ'
        exact hcont'.isOpen_preimage U hU
      rw [← hEq] at hpre
      letI : TopologicalSpace X := t
      exact h.isOpen_preimage.1 hpre
  exact ⟨t, t', hcomp, hconn, hloc, hmet, hconniff, hne⟩

end Src.S_mo_126897

open Src.S_mo_126897 in
theorem Task.claim_fails : ¬ Src.S_mo_126897.Claim := by
  intro hClaim
  obtain ⟨t, t', hcomp, hconn, hloc, hmet, hconniff, hne⟩ :=
    counterexample_transport (Equiv.ulift : ULift.{_} M ≃ M)
  exact hne (hClaim _ t hcomp hconn hloc t' hmet hconniff)

namespace Src.S_mo_126897

open TopologicalSpace Function

/-- The metric pulled back along the arm scaling; it induces `τ'`. -/
noncomputable def mτ' : MetricSpace M :=
  MetricSpace.induced (Fmap c0 c0_pos) (Fmap_injective c0 c0_pos) inferInstance

lemma mτ'_topology : mτ'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = τ' := rfl

/-- The arm scaling as an equivalence. -/
noncomputable def scaleEquiv : M ≃ M :=
  ⟨Fmap c0 c0_pos, Fmap (fun n => (c0 n)⁻¹) (fun n => inv_pos.2 (c0_pos n)),
    Fmap_left_inv c0 c0_pos, Fmap_right_inv c0 c0_pos⟩

/-- The arm scaling is a homeomorphism from `τ'` onto the original topology. -/
noncomputable def scaleHomeo : @Homeomorph M M τ' inferInstance :=
  @Homeomorph.mk M M τ' inferInstance scaleEquiv continuous_induced_dom (by
    apply continuous_induced_rng.2
    have hFg : Fmap c0 c0_pos ∘ Fmap (fun n => (c0 n)⁻¹) (fun n => inv_pos.2 (c0_pos n)) = id :=
      funext (Fmap_right_inv c0 c0_pos)
    change Continuous (Fmap c0 c0_pos ∘ Fmap (fun n => (c0 n)⁻¹) (fun n => inv_pos.2 (c0_pos n)))
    rw [hFg]
    exact continuous_id)

lemma connected_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace Y] [LocallyConnectedSpace Y] (h : X ≃ₜ Y) :
    ConnectedSpace X ∧ LocallyConnectedSpace X :=
  ⟨(Homeomorph.connectedSpace_iff h).2 inferInstance, h.locallyConnectedSpace⟩

lemma completeSpace_of_isometry_surjective {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [CompleteSpace Y] (f : X → Y) (hf : Isometry f) (hs : Surjective f) :
    CompleteSpace X := by
  rw [completeSpace_iff_isComplete_range hf.isUniformInducing, hs.range_eq]
  exact completeSpace_iff_isComplete_univ.1 inferInstance

lemma connected_tau' : @ConnectedSpace M τ' ∧ @LocallyConnectedSpace M τ' :=
  @connected_of_homeomorph M M τ' inferInstance inferInstance inferInstance scaleHomeo

lemma complete_mτ' : @CompleteSpace M mτ'.toPseudoMetricSpace.toUniformSpace :=
  @completeSpace_of_isometry_surjective M M mτ'.toPseudoMetricSpace inferInstance inferInstance
    (Fmap c0 c0_pos) (@Isometry.of_dist_eq M M mτ'.toPseudoMetricSpace inferInstance _
      (fun _ _ => rfl)) (Fmap_bijective c0 c0_pos).2

end Src.S_mo_126897

open Src.S_mo_126897 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro hmain
  exact tau_ne_tau' (hmain M mτ mτ' inferInstance inferInstance inferInstance complete_mτ'
    connected_tau'.1 connected_tau'.2 (fun s => (isConnected_tau'_iff s).symm))
