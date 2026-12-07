import OMAStatements.S_mo_408590
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# MathOverflow 408590: Cellular acyclic Serre fibrations of finite CW complexes are soft

We give an affirmative proof of `OMA.S_mo_408590.main` in full universe generality (in fact for
every continuous acyclic Serre fibration `g : Y₁ → Y₂` between finite Hausdorff CW complexes and
every normal topological space `X`):

1. **Right lifting property against cube boundaries**: from `IsSerreFibration g` and
   `IsWeakHomotopyEquivalence g` we deduce the relative homotopy lifting property for bottom-and-side
   cups `(I^n × {0}) ∪ (∂I^n × I) ↪ I^n × I`, the right lifting property for `∂I^n ↪ I^n` (and
   `S^{n-1} ↪ D^n`) for all `n : ℕ`, and hence by skeleton induction both a continuous section
   `s : Y₂ → Y₁` (`g ∘ s = id`) and a strict fiberwise contraction `K : Y₁ × I → Y₁` from `id` to
   `s ∘ g` satisfying `g (K (y, t)) = g y`.
2. **Compact Euclidean neighborhood retract (ENR) structure**: by cell-by-cell induction every
   finite Hausdorff CW complex embeds as a compact subset of `Fin N → ℝ` admitting a continuous
   retraction from an open neighborhood.
3. **Uniform small-cube filling**: using the ENR structures on `Y₁` and `Y₂` together with
   time-rescaled relative Serre lifting over `I × I^d`, small boundary spheres `∂I^d → Y₁` over
   small cubes `I^d → Y₂` have uniformly small fiberwise fillers `I^d → Y₁` (and similarly for
   `d = 0` nearby-point lifting).
4. **Local fiberwise slicing**: by uniform dyadic cube-face filling and homotopy splicing across
   concentric distance shells around the graph `{(y, g y)} ⊆ Y₁ × Y₂`, there exist an open
   neighborhood `O ⊆ Y₁ × Y₂` of the graph and a continuous map `σ : O → Y₁` with `g (σ (y, z)) = z`
   and `σ (y, g y) = y`.
5. **Global diagonal lift on normal pairs**: for any closed `A ⊆ X` with `X` normal, Tietze
   extension into `Fin N₁ → ℝ` followed by the ENR retraction extends `f : A → Y₁` to an open
   neighborhood `U₀ ⊇ A`; composing with `σ (f₁ x, h x)` makes the extension strictly fiberwise on
   an open neighborhood `U ⊇ A`; finally, Urysohn separation tapers `f₂` along `K` into the global
   section `s ∘ h` outside `U`.
-/

open Set Metric Topology
open OMA.S_mo_408590

noncomputable section

namespace MO408590

abbrev I : Set ℝ := unitInterval

universe u v w

abbrev CubeI (n : ℕ) := Fin n → I

/-! ## Section 1: Relative cup lifting and cube-boundary right lifting property -/

/-- Homeomorphism between `I = [0, 1]` and `[-1, 1]`. -/
def iccToSymm (t : I) : ℝ := 2 * (t : ℝ) - 1

lemma continuous_iccToSymm : Continuous iccToSymm :=
  (continuous_const.mul continuous_subtype_val).sub continuous_const

lemma abs_iccToSymm_le_one (t : I) : |iccToSymm t| ≤ 1 :=
  abs_le.2 ⟨by dsimp [iccToSymm]; linarith [t.2.1], by dsimp [iccToSymm]; linarith [t.2.2]⟩

lemma abs_iccToSymm_eq_one_iff (t : I) : |iccToSymm t| = 1 ↔ t = 0 ∨ t = 1 := by
  dsimp [iccToSymm]
  constructor
  · intro h
    rcases eq_or_eq_neg_of_abs_eq h with h1 | h1
    · right; exact Subtype.ext (by change (t : ℝ) = 1; linarith)
    · left; exact Subtype.ext (by change (t : ℝ) = 0; linarith)
  · rintro (rfl | rfl) <;> norm_num

def symmClamp (r : ℝ) : I :=
  ⟨max 0 (min 1 ((r + 1) / 2)),
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma unitInterval.continuous_symmClamp : Continuous symmClamp :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_const.min
      ((continuous_id.add continuous_const).div_const 2))) _

lemma symmClamp_of_abs_le {r : ℝ} (hr : |r| ≤ 1) : (symmClamp r : ℝ) = (r + 1) / 2 := by
  rcases abs_le.1 hr with ⟨h1, h2⟩
  change max 0 (min 1 ((r + 1) / 2)) = (r + 1) / 2
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

lemma symmClamp_iccToSymm (t : I) : symmClamp (iccToSymm t) = t := by
  apply Subtype.ext
  rw [symmClamp_of_abs_le (abs_iccToSymm_le_one t)]
  dsimp [iccToSymm]; ring

lemma iccToSymm_symmClamp {r : ℝ} (hr : |r| ≤ 1) : iccToSymm (symmClamp r) = r := by
  dsimp [iccToSymm]; rw [symmClamp_of_abs_le hr]; ring

def cubeToBall {n : ℕ} (x : CubeI n) : closedBall (0 : Fin n → ℝ) 1 :=
  ⟨fun i => iccToSymm (x i), by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; simpa using abs_iccToSymm_le_one (x i)⟩

def ballToCube {n : ℕ} (x : Fin n → ℝ) : CubeI n :=
  fun i => symmClamp (x i)

lemma continuous_cubeToBall (n : ℕ) : Continuous (@cubeToBall n) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_iccToSymm.comp (continuous_apply i)) _

lemma continuous_ballToCube (n : ℕ) : Continuous (@ballToCube n) :=
  continuous_pi fun i => unitInterval.continuous_symmClamp.comp (continuous_apply i)

lemma ballToCube_cubeToBall {n : ℕ} (x : CubeI n) : ballToCube (cubeToBall x).1 = x :=
  funext fun i => symmClamp_iccToSymm (x i)

lemma cubeToBall_ballToCube {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) :
    (cubeToBall (ballToCube x)).1 = x := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hx
  exact funext fun i => iccToSymm_symmClamp (by simpa using hx i)

lemma mem_cubeBoundary_iff_norm {n : ℕ} (x : CubeI n) :
    x ∈ Cube.boundary (Fin n) ↔ ‖(cubeToBall x).1‖ = 1 := by
  simp only [Cube.boundary, Set.mem_ofPred]
  constructor
  · rintro ⟨i, hi⟩
    apply le_antisymm
    · exact mem_closedBall_zero_iff.1 (cubeToBall x).2
    · refine le_trans ?_ (norm_le_pi_norm (cubeToBall x).1 i)
      change (1 : ℝ) ≤ ‖iccToSymm (x i)‖
      rw [Real.norm_eq_abs, (abs_iccToSymm_eq_one_iff (x i)).2 hi]
  · intro h
    cases n with
    | zero =>
      have : (cubeToBall x).1 = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at h
      linarith
    | succ m =>
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin (m + 1) => ‖(cubeToBall x).1 j‖₊)
      have hni : ‖(cubeToBall x).1 i‖ = 1 := by
        have : ‖(cubeToBall x).1‖₊ = ‖(cubeToBall x).1 i‖₊ := by
          rw [Pi.nnnorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]; exact hi
        exact (congr_arg ((↑) : NNReal → ℝ) this).symm.trans h
      rw [Real.norm_eq_abs] at hni
      exact ⟨i, (abs_iccToSymm_eq_one_iff (x i)).1 hni⟩

lemma ballToCube_mem_boundary_iff {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) :
    ballToCube x ∈ Cube.boundary (Fin n) ↔ x ∈ sphere (0 : Fin n → ℝ) 1 := by
  rw [mem_cubeBoundary_iff_norm, cubeToBall_ballToCube hx, mem_sphere_zero_iff_norm]

def realClampI (r : ℝ) : I :=
  ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

lemma continuous_realClampI : Continuous realClampI :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

lemma realClampI_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (realClampI r : ℝ) = r := by
  change max 0 (min 1 r) = r; rw [min_eq_right h1, max_eq_right h0]

@[simp] lemma realClampI_zero : realClampI 0 = 0 :=
  Subtype.ext (realClampI_eq le_rfl zero_le_one)

@[simp] lemma realClampI_one : realClampI 1 = 1 :=
  Subtype.ext (realClampI_eq zero_le_one le_rfl)

/-- Explicit radial cup retraction/parametrization between `D^n × I` (bottom `D^n × {0}`) and
`D^n × I` (cup `(D^n × {0}) ∪ (S^{n-1} × I)`), carrying an auxiliary cube factor `I^m`. -/
def cupPsi {n : ℕ} (u : Fin n → ℝ) (τ : ℝ) : (Fin n → ℝ) × ℝ :=
  let m := max (1 : ℝ) (2 * ‖u‖)
  let σ := 2 / m - min τ (2 / m - 1)
  (σ • u, 2 - σ)

def cupPhi {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : (Fin n → ℝ) × ℝ :=
  let u := (1 / (2 - t)) • x
  let m := max (1 : ℝ) (2 * ‖u‖)
  (u, 2 / m - (2 - t))

lemma continuous_cupPsi (n : ℕ) : Continuous (fun p : (Fin n → ℝ) × ℝ => cupPsi p.1 p.2) := by
  have hm : Continuous (fun p : (Fin n → ℝ) × ℝ => max (1 : ℝ) (2 * ‖p.1‖)) :=
    continuous_const.max (continuous_const.mul continuous_fst.norm)
  have hne : ∀ p : (Fin n → ℝ) × ℝ, max (1 : ℝ) (2 * ‖p.1‖) ≠ 0 :=
    fun p => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have h2m : Continuous (fun p : (Fin n → ℝ) × ℝ => 2 / max (1 : ℝ) (2 * ‖p.1‖)) :=
    continuous_const.div hm hne
  have hσ : Continuous (fun p : (Fin n → ℝ) × ℝ =>
      2 / max (1 : ℝ) (2 * ‖p.1‖) - min p.2 (2 / max (1 : ℝ) (2 * ‖p.1‖) - 1)) :=
    h2m.sub (continuous_snd.min (h2m.sub continuous_const))
  exact Continuous.prodMk (hσ.smul continuous_fst) (continuous_const.sub hσ)

lemma continuousOn_cupPhi (n : ℕ) :
    ContinuousOn (fun p : (Fin n → ℝ) × ℝ => cupPhi p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
  have h2t : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => 1 / (2 - p.2))
      (univ ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_snd)
      fun p hp => by linarith [hp.2.2]
  have hu : ContinuousOn (fun p : (Fin n → ℝ) × ℝ => (1 / (2 - p.2)) • p.1)
      (univ ×ˢ Icc (0 : ℝ) 1) := h2t.smul continuousOn_fst
  have hm : ContinuousOn (fun p : (Fin n → ℝ) × ℝ =>
      max (1 : ℝ) (2 * ‖(1 / (2 - p.2)) • p.1‖)) (univ ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.sup (continuousOn_const.mul hu.norm)
  have h2m : ContinuousOn (fun p : (Fin n → ℝ) × ℝ =>
      2 / max (1 : ℝ) (2 * ‖(1 / (2 - p.2)) • p.1‖)) (univ ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_const.div hm fun p _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  exact hu.prodMk (h2m.sub (continuousOn_const.sub continuousOn_snd))

lemma cupPsi_mem {n : ℕ} {u : Fin n → ℝ} (hu : ‖u‖ ≤ 1) {τ : ℝ} (hτ0 : 0 ≤ τ) :
    ‖(cupPsi u τ).1‖ ≤ 1 ∧ (cupPsi u τ).2 ∈ Icc (0 : ℝ) 1 := by
  dsimp only [cupPsi]
  set m := max (1 : ℝ) (2 * ‖u‖)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm2 : m ≤ 2 := max_le (by norm_num) (by linarith)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have h2m_ge : 1 ≤ 2 / m := (one_le_div hm_pos).2 hm2
  have h2m_le : 2 / m ≤ 2 := (div_le_iff₀ hm_pos).2 (by linarith)
  set σ := 2 / m - min τ (2 / m - 1)
  have hmin0 : 0 ≤ min τ (2 / m - 1) := le_min hτ0 (by linarith)
  have hσ1 : 1 ≤ σ := by have := min_le_right τ (2 / m - 1); linarith
  have hσ2 : σ ≤ 2 / m := by linarith
  refine ⟨?_, ⟨by linarith, by linarith⟩⟩
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  calc σ * ‖u‖ ≤ (2 / m) * ‖u‖ := mul_le_mul_of_nonneg_right hσ2 (norm_nonneg u)
    _ = (2 * ‖u‖) / m := by ring
    _ ≤ 1 := (div_le_one hm_pos).2 (le_max_right _ _)

lemma cupPsi_zero_mem_cup {n : ℕ} {u : Fin n → ℝ} (hu : ‖u‖ ≤ 1) :
    (cupPsi u 0).2 = 0 ∨ ‖(cupPsi u 0).1‖ = 1 := by
  dsimp only [cupPsi]
  set m := max (1 : ℝ) (2 * ‖u‖)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm2 : m ≤ 2 := max_le (by norm_num) (by linarith)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have h2m1 : 0 ≤ 2 / m - 1 := by have := (one_le_div hm_pos).2 hm2; linarith
  rw [min_eq_left h2m1, sub_zero]
  by_cases h : 2 * ‖u‖ ≤ 1
  · left; have : m = 1 := max_eq_left h; rw [this]; norm_num
  · right; push Not at h
    have hm_eq : m = 2 * ‖u‖ := max_eq_right h.le
    rw [norm_smul, hm_eq, Real.norm_of_nonneg (by positivity)]
    have hu0 : ‖u‖ ≠ 0 := by linarith
    field_simp

lemma cupPhi_mem {n : ℕ} {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(cupPhi x t).1‖ ≤ 1 ∧ (cupPhi x t).2 ∈ Icc (0 : ℝ) 1 ∧
      cupPsi (cupPhi x t).1 (cupPhi x t).2 = (x, t) := by
  dsimp only [cupPhi]
  have h2t1 : 1 ≤ 2 - t := by linarith [ht.2]
  have h2t2 : 2 - t ≤ 2 := by linarith [ht.1]
  have h2t_pos : 0 < 2 - t := by linarith
  set u := (1 / (2 - t)) • x
  have hnu : ‖u‖ = ‖x‖ / (2 - t) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hu1 : ‖u‖ ≤ 1 := by rw [hnu]; exact (div_le_one h2t_pos).2 (by linarith)
  set m := max (1 : ℝ) (2 * ‖u‖)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm_prod : m * (2 - t) ≤ 2 := by
    rcases max_choice (1 : ℝ) (2 * ‖u‖) with hm | hm
    · change max (1 : ℝ) (2 * ‖u‖) * (2 - t) ≤ 2; rw [hm]; linarith
    · change max (1 : ℝ) (2 * ‖u‖) * (2 - t) ≤ 2; rw [hm, hnu]
      have : 2 * (‖x‖ / (2 - t)) * (2 - t) = 2 * ‖x‖ := by field_simp
      linarith
  have h2m_ge : 2 - t ≤ 2 / m := (le_div_iff₀ hm_pos).2 (by linarith)
  have h2m_le : 2 / m ≤ 2 := (div_le_iff₀ hm_pos).2 (by linarith [le_max_left (1 : ℝ) (2 * ‖u‖)])
  refine ⟨hu1, ⟨by linarith, by linarith⟩, ?_⟩
  dsimp only [cupPsi]
  have hmin : min (2 / m - (2 - t)) (2 / m - 1) = 2 / m - (2 - t) :=
    min_eq_left (by linarith)
  rw [hmin]
  have hσ : 2 / m - (2 / m - (2 - t)) = 2 - t := by ring
  rw [hσ]
  refine Prod.ext ?_ (by ring)
  rw [smul_smul]; have : (2 - t) * (1 / (2 - t)) = 1 := by field_simp
  rw [this, one_smul]

lemma cupPhi_snd_zero_of_cup {n : ℕ} {x : Fin n → ℝ} (hx : ‖x‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hcup : t = 0 ∨ ‖x‖ = 1) :
    (cupPhi x t).2 = 0 := by
  dsimp only [cupPhi]
  have h2t_pos : 0 < 2 - t := by linarith [ht.2]
  have hnu : ‖(1 / (2 - t)) • x‖ = ‖x‖ / (2 - t) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  rw [hnu]
  rcases hcup with rfl | hx1
  · have : max (1 : ℝ) (2 * (‖x‖ / (2 - 0))) = 1 := max_eq_left (by linarith)
    rw [this]; norm_num
  · rw [hx1]
    have hge : 1 ≤ 2 * (1 / (2 - t)) := by
      rw [mul_one_div]; exact (one_le_div h2t_pos).2 (by linarith [ht.1])
    rw [max_eq_right hge]; field_simp; ring

/-- Parameterized relative Serre lifting for the bottom-and-side cup
`(I^m × I^n × {0}) ∪ (I^m × ∂I^n × I) ↪ I^m × I^n × I`. -/
lemma serre_lift_cup_param {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {g : Y₁ → Y₂} (hg : IsSerreFibration g)
    (m n : ℕ)
    (f₀ : CubeI m × CubeI n × I → Y₁)
    (H : CubeI m × CubeI n × I → Y₂)
    (hf₀ : ContinuousOn f₀ {p | p.2.2 = 0 ∨ p.2.1 ∈ Cube.boundary (Fin n)})
    (hH : Continuous H)
    (hcomm : ∀ p, (p.2.2 = 0 ∨ p.2.1 ∈ Cube.boundary (Fin n)) → g (f₀ p) = H p) :
    ∃ H' : CubeI m × CubeI n × I → Y₁,
      Continuous H' ∧
      (∀ p, (p.2.2 = 0 ∨ p.2.1 ∈ Cube.boundary (Fin n)) → H' p = f₀ p) ∧
      ∀ p, g (H' p) = H p := by
  let split : CubeI (m + n) → CubeI m × CubeI n :=
    fun w => (fun i => w (Fin.castAdd n i), fun j => w (Fin.natAdd m j))
  have hsplit : Continuous split :=
    (continuous_pi fun i => continuous_apply _).prodMk
      (continuous_pi fun j => continuous_apply _)
  let psiMap : CubeI (m + n) × I → CubeI m × CubeI n × I := fun q =>
    let ws := split q.1
    let r := cupPsi (cubeToBall ws.2).1 (q.2 : ℝ)
    (ws.1, ballToCube r.1, realClampI r.2)
  have hpsi : Continuous psiMap := by
    let arg : CubeI (m + n) × I → (Fin n → ℝ) × ℝ :=
      fun q => ((cubeToBall (split q.1).2).1, (q.2 : ℝ))
    have harg : Continuous arg :=
      Continuous.prodMk
        (continuous_subtype_val.comp
          ((continuous_cubeToBall n).comp (continuous_snd.comp (hsplit.comp continuous_fst))))
        (continuous_subtype_val.comp continuous_snd)
    have hr : Continuous (fun q : CubeI (m + n) × I => cupPsi (arg q).1 (arg q).2) :=
      (continuous_cupPsi n).comp harg
    exact Continuous.prodMk (continuous_fst.comp (hsplit.comp continuous_fst))
      (Continuous.prodMk ((continuous_ballToCube n).comp (continuous_fst.comp hr))
        (continuous_realClampI.comp (continuous_snd.comp hr)))
  have hpsi0_mem : ∀ w : CubeI (m + n),
      (psiMap (w, 0)).2.2 = 0 ∨ (psiMap (w, 0)).2.1 ∈ Cube.boundary (Fin n) := by
    intro w
    have hu : ‖(cubeToBall (split w).2).1‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (cubeToBall (split w).2).2
    have hmem := cupPsi_mem hu (le_rfl : (0 : ℝ) ≤ 0)
    rcases cupPsi_zero_mem_cup hu with h0 | h1
    · left; change realClampI (cupPsi _ 0).2 = 0; rw [h0, realClampI_zero]
    · right
      change ballToCube (cupPsi (cubeToBall (split w).2).1 (0 : ℝ)).1 ∈ Cube.boundary (Fin n)
      rw [ballToCube_mem_boundary_iff (mem_closedBall_zero_iff.2 hmem.1),
        mem_sphere_zero_iff_norm]
      exact h1
  let init : CubeI (m + n) → Y₁ := fun w => f₀ (psiMap (w, 0))
  have hinit : Continuous init :=
    hf₀.comp_continuous (hpsi.comp ((continuous_id.prodMk continuous_const))) hpsi0_mem
  obtain ⟨L, hL, hL0, hLg⟩ := hg.2 (m + n) init (H ∘ psiMap) hinit (hH.comp hpsi)
    (fun w => hcomm _ (hpsi0_mem w))
  let join : CubeI m → CubeI n → CubeI (m + n) := fun a b => Fin.addCases a b
  have hjoin : Continuous (fun p : CubeI m × CubeI n => join p.1 p.2) :=
    continuous_pi fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · exact ((continuous_apply i).comp continuous_fst).congr fun p => by simp [join]
      · exact ((continuous_apply j).comp continuous_snd).congr fun p => by simp [join]
  have hsplit_join : ∀ a b, split (join a b) = (a, b) := fun a b =>
    Prod.ext (funext fun i => by simp [split, join])
      (funext fun j => by simp [split, join])
  let phiMap : CubeI m × CubeI n × I → CubeI (m + n) × I := fun p =>
    let r := cupPhi (cubeToBall p.2.1).1 (p.2.2 : ℝ)
    (join p.1 (ballToCube r.1), realClampI r.2)
  have hphi : Continuous phiMap := by
    have harg : Continuous (fun p : CubeI m × CubeI n × I =>
        ((cubeToBall p.2.1).1, (p.2.2 : ℝ))) :=
      (continuous_subtype_val.comp
        ((continuous_cubeToBall n).comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hr : Continuous (fun p : CubeI m × CubeI n × I =>
        cupPhi (cubeToBall p.2.1).1 (p.2.2 : ℝ)) :=
      (continuousOn_cupPhi n).comp_continuous harg fun p => ⟨trivial, p.2.2.2⟩
    exact (hjoin.comp (continuous_fst.prodMk
      ((continuous_ballToCube n).comp (continuous_fst.comp hr)))).prodMk
      (continuous_realClampI.comp (continuous_snd.comp hr))
  have hpsi_phi : ∀ p, psiMap (phiMap p) = p := fun ⟨a, b, t⟩ => by
    have hb : ‖(cubeToBall b).1‖ ≤ 1 := mem_closedBall_zero_iff.1 (cubeToBall b).2
    obtain ⟨hu1, hτ, heq⟩ := cupPhi_mem hb t.2
    dsimp only [psiMap, phiMap]
    rw [hsplit_join, cubeToBall_ballToCube (mem_closedBall_zero_iff.2 hu1),
      realClampI_eq hτ.1 hτ.2, heq, ballToCube_cubeToBall]
    exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (realClampI_eq t.2.1 t.2.2)))
  refine ⟨L ∘ phiMap, hL.comp hphi, fun p hp => ?_, fun p => ?_⟩
  · have hb : ‖(cubeToBall p.2.1).1‖ ≤ 1 := mem_closedBall_zero_iff.1 (cubeToBall p.2.1).2
    have hcup : (p.2.2 : ℝ) = 0 ∨ ‖(cubeToBall p.2.1).1‖ = 1 :=
      hp.imp (congr_arg Subtype.val) (mem_cubeBoundary_iff_norm p.2.1).1
    have h0 := cupPhi_snd_zero_of_cup hb p.2.2.2 hcup
    have h2 : (phiMap p).2 = 0 := by change realClampI _ = 0; rw [h0, realClampI_zero]
    change L ((phiMap p).1, (phiMap p).2) = f₀ p
    rw [h2, hL0]; change f₀ (psiMap ((phiMap p).1, 0)) = f₀ p
    rw [← h2, hpsi_phi]
  · change g (L ((phiMap p).1, (phiMap p).2)) = H p
    rw [hLg]; change H (psiMap (phiMap p)) = H p; rw [hpsi_phi]

/-- Unparameterized cup lifting `(I^n × {0}) ∪ (∂I^n × I) ↪ I^n × I`. -/
lemma serre_lift_cup {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {g : Y₁ → Y₂} (hg : IsSerreFibration g)
    (n : ℕ) (f₀ : CubeI n × I → Y₁) (H : CubeI n × I → Y₂)
    (hf₀ : ContinuousOn f₀ {p | p.2 = 0 ∨ p.1 ∈ Cube.boundary (Fin n)})
    (hH : Continuous H)
    (hcomm : ∀ p, (p.2 = 0 ∨ p.1 ∈ Cube.boundary (Fin n)) → g (f₀ p) = H p) :
    ∃ H' : CubeI n × I → Y₁,
      Continuous H' ∧
      (∀ p, (p.2 = 0 ∨ p.1 ∈ Cube.boundary (Fin n)) → H' p = f₀ p) ∧
      ∀ p, g (H' p) = H p := by
  obtain ⟨H', hH', h1, h2⟩ := serre_lift_cup_param hg 0 n
    (fun q => f₀ q.2) (fun q => H q.2)
    (hf₀.comp continuousOn_snd fun q hq => hq)
    (hH.comp continuous_snd) (fun q hq => hcomm q.2 hq)
  exact ⟨fun p => H' (Fin.elim0, p),
    hH'.comp (continuous_const.prodMk continuous_id),
    fun p hp => h1 (Fin.elim0, p) hp,
    fun p => h2 (Fin.elim0, p)⟩

/-- Helper: build a continuous map on `CubeI n × I` agreeing on `(CubeI n × {0}) ∪ (∂CubeI n × I)`. -/
lemma continuousOn_cup_paste {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    {a : CubeI n → Z} {b : CubeI n × I → Z}
    (ha : Continuous a) (hb : ContinuousOn b {p | p.1 ∈ Cube.boundary (Fin n)})
    (hab : ∀ x ∈ Cube.boundary (Fin n), a x = b (x, 0)) :
    ContinuousOn (fun p : CubeI n × I => if p.2 = 0 then a p.1 else b p)
      {p | p.2 = 0 ∨ p.1 ∈ Cube.boundary (Fin n)} := by
  classical
  have hc1 : IsClosed {p : CubeI n × I | p.2 = 0} :=
    isClosed_eq continuous_snd continuous_const
  have hcb : IsClosed (Cube.boundary (Fin n)) := by
    have : Cube.boundary (Fin n) = ⋃ i : Fin n,
        {x : CubeI n | x i = 0} ∪ {x : CubeI n | x i = 1} := by
      ext x; simp [Cube.boundary]
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  have hc2 : IsClosed {p : CubeI n × I | p.1 ∈ Cube.boundary (Fin n)} :=
    hcb.preimage continuous_fst
  intro p hp
  have hsub1 : ContinuousOn (fun q : CubeI n × I => if q.2 = 0 then a q.1 else b q)
      {q | q.2 = 0} :=
    (ha.comp continuous_fst).continuousOn.congr fun q hq => if_pos hq
  have hsub2 : ContinuousOn (fun q : CubeI n × I => if q.2 = 0 then a q.1 else b q)
      {q | q.1 ∈ Cube.boundary (Fin n)} :=
    hb.congr fun q hq => by
      by_cases h0 : q.2 = 0
      · rw [if_pos h0]; cases q with | mk x t => dsimp at h0 hq ⊢; rw [h0]; exact hab x hq
      · exact if_neg h0
  by_cases h1 : p.2 = 0
  · by_cases h2 : p.1 ∈ Cube.boundary (Fin n)
    · change Filter.Tendsto _ (nhdsWithin p ({q | q.2 = 0} ∪ {q | q.1 ∈ Cube.boundary (Fin n)})) _
      rw [nhdsWithin_union]
      exact Filter.tendsto_sup.2 ⟨hsub1 p h1, hsub2 p h2⟩
    · have ho : {q : CubeI n × I | q.1 ∉ Cube.boundary (Fin n)} ∈ nhds p :=
        hc2.isOpen_compl.mem_nhds h2
      refine (hsub1 p h1).mono_of_mem_nhdsWithin (Filter.mem_of_superset
        (inter_mem_nhdsWithin _ ho) fun q ⟨hq1, hq2⟩ => ?_)
      exact hq1.resolve_right hq2
  · have h2 := hp.resolve_left h1
    have ho : {q : CubeI n × I | q.2 ≠ 0} ∈ nhds p := hc1.isOpen_compl.mem_nhds h1
    refine (hsub2 p h2).mono_of_mem_nhdsWithin (Filter.mem_of_superset
      (inter_mem_nhdsWithin _ ho) fun q ⟨hq1, hq2⟩ => hq1.resolve_left hq2)

lemma isClosed_cubeBoundary (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have : Cube.boundary (Fin n) = ⋃ i : Fin n,
      {x : CubeI n | x i = 0} ∪ {x : CubeI n | x i = 1} := by
    ext x; simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

/-- Closed pasting on two closed subsets covering a subset `S`. -/
lemma continuousOn_union_closed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {S A B : Set α} {f : α → β} (hA : IsClosed A) (hB : IsClosed B) (hsub : S ⊆ A ∪ B)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : ContinuousOn f S := by
  refine (ContinuousOn.mono ?_ hsub)
  intro x hx
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · rw [ContinuousWithinAt, nhdsWithin_union]; exact Filter.tendsto_sup.2 ⟨hfA x hxA, hfB x hxB⟩
    · exact (hfA x hxA).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin _ (hB.isOpen_compl.mem_nhds hxB))
          fun y ⟨hy1, hy2⟩ => hy1.resolve_right hy2)
  · have hxB := hx.resolve_left hxA
    exact (hfB x hxB).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin _ (hA.isOpen_compl.mem_nhds hxA))
        fun y ⟨hy1, hy2⟩ => hy1.resolve_left hy2)

lemma continuous_of_closed_cover {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A B : Set α} {f : α → β} (hA : IsClosed A) (hB : IsClosed B) (hcov : univ ⊆ A ∪ B)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : Continuous f :=
  continuousOn_univ.1 (continuousOn_union_closed hA hB hcov hfA hfB)

lemma continuousOn_of_finset_closed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {ι : Type*} {S : Set α} {F : Finset ι} {C : ι → Set α} {f : α → β}
    (hC : ∀ i ∈ F, IsClosed (C i)) (hcov : S ⊆ ⋃ i ∈ F, C i)
    (hf : ∀ i ∈ F, ContinuousOn f (C i)) : ContinuousOn f S := by
  classical
  revert S hcov
  induction F using Finset.induction_on with
  | empty =>
    intro S hcov
    have : S = ∅ := subset_empty_iff.1 (by simpa using hcov)
    rw [this]; exact continuousOn_empty f
  | @insert a F ha ih =>
    intro S hcov
    have hCa : IsClosed (C a) := hC a (Finset.mem_insert_self a F)
    have hCF : IsClosed (⋃ i ∈ F, C i) :=
      F.finite_toSet.isClosed_biUnion fun i hi => hC i (Finset.mem_insert_of_mem hi)
    have hfA : ContinuousOn f (C a) := hf a (Finset.mem_insert_self a F)
    have hfF : ContinuousOn f (⋃ i ∈ F, C i) :=
      ih (fun i hi => hC i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf i (Finset.mem_insert_of_mem hi)) Subset.rfl
    refine continuousOn_union_closed hCa hCF (fun x hx => ?_) hfA hfF
    simpa [Finset.mem_insert, iUnion_or, iUnion_union_distrib] using hcov hx

/-! ### Explicit `H`-group loop killing in `GenLoop (Fin (m + 1))` -/

/-- Rescale `[a, b]` (`a < b`) linearly onto `I = [0, 1]`, clamped outside. -/
def linI (a b r : ℝ) : I := realClampI ((r - a) / (b - a))

lemma continuous_linI (a b : ℝ) : Continuous (linI a b) :=
  continuous_realClampI.comp ((continuous_id.sub continuous_const).div_const (b - a))

/-- Explicit coordinate-`0` concatenation on `GenLoop (Fin (m + 1)) Z z`. -/
def gMul {Z : Type*} [TopologicalSpace Z] {z : Z} {m : ℕ}
    (a b : GenLoop (Fin (m + 1)) Z z) : GenLoop (Fin (m + 1)) Z z := by
  let fn : CubeI (m + 1) → Z := fun x =>
    if (x 0 : ℝ) ≤ 1 / 2 then
      a.1 (Function.update x 0 (realClampI (2 * (x 0 : ℝ))))
    else
      b.1 (Function.update x 0 (realClampI (2 * (x 0 : ℝ) - 1)))
  have hfn : Continuous fn := by
    have hA : IsClosed {x : CubeI (m + 1) | (x 0 : ℝ) ≤ 1 / 2} :=
      isClosed_le (continuous_subtype_val.comp (continuous_apply 0)) continuous_const
    have hB : IsClosed {x : CubeI (m + 1) | (1 / 2 : ℝ) ≤ (x 0 : ℝ)} :=
      isClosed_le continuous_const (continuous_subtype_val.comp (continuous_apply 0))
    have hupd : ∀ c : CubeI (m + 1) → I, Continuous c →
        Continuous (fun x : CubeI (m + 1) => Function.update x 0 (c x)) := fun c hc =>
      continuous_pi fun j => by
        by_cases hj : j = 0
        · subst hj; simpa using hc
        · simpa [Function.update_of_ne hj] using continuous_apply j
    have hfA : ContinuousOn fn {x | (x 0 : ℝ) ≤ 1 / 2} :=
      (a.1.continuous.comp (hupd _ (continuous_realClampI.comp
        (continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0)))))).continuousOn.congr
        fun x (hx : (x 0 : ℝ) ≤ 1 / 2) => if_pos hx
    have hfB : ContinuousOn fn {x | (1 / 2 : ℝ) ≤ (x 0 : ℝ)} :=
      (b.1.continuous.comp (hupd _ (continuous_realClampI.comp
        ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))).sub
          continuous_const)))).continuousOn.congr
        fun x (hx : (1 / 2 : ℝ) ≤ (x 0 : ℝ)) => by
          dsimp only [fn]
          by_cases hle : (x 0 : ℝ) ≤ 1 / 2
          · have hx0 : (x 0 : ℝ) = 1 / 2 := le_antisymm hle hx
            change (if (x 0 : ℝ) ≤ 1 / 2 then a.1 (Function.update x 0 (realClampI (2 * (x 0 : ℝ))))
              else _) = b.1 (Function.update x 0 (realClampI (2 * (x 0 : ℝ) - 1)))
            rw [if_pos hle, hx0]; norm_num
            have ha1 : a.1 (Function.update x 0 1) = z :=
              a.2 _ ⟨0, Or.inr (Function.update_self 0 1 x)⟩
            have hb0 : b.1 (Function.update x 0 0) = z :=
              b.2 _ ⟨0, Or.inl (Function.update_self 0 0 x)⟩
            exact ha1.trans hb0.symm
          · exact if_neg hle
    exact continuous_of_closed_cover hA hB (fun x _ => le_total (x 0 : ℝ) (1 / 2)) hfA hfB
  refine ⟨⟨fn, hfn⟩, fun x hx => ?_⟩
  rcases hx with ⟨j, hj⟩
  dsimp only [ContinuousMap.coe_mk, fn]
  by_cases hj0 : j = 0
  · subst hj0
    rcases hj with h0 | h1
    · rw [h0]; simp only [Set.Icc.coe_zero]
      rw [if_pos (by norm_num), mul_zero, realClampI_zero]
      exact a.2 _ ⟨0, Or.inl (Function.update_self 0 0 x)⟩
    · rw [h1]; simp only [Set.Icc.coe_one]
      rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, realClampI_one]
      exact b.2 _ ⟨0, Or.inr (Function.update_self 0 1 x)⟩
  · split_ifs
    · exact a.2 _ ⟨j, by rwa [Function.update_of_ne hj0]⟩
    · exact b.2 _ ⟨j, by rwa [Function.update_of_ne hj0]⟩

/-- Explicit coordinate-`0` reversal on `GenLoop (Fin (m + 1)) Z z`. -/
def gInv {Z : Type*} [TopologicalSpace Z] {z : Z} {m : ℕ}
    (a : GenLoop (Fin (m + 1)) Z z) : GenLoop (Fin (m + 1)) Z z :=
  ⟨⟨fun x => a.1 (Function.update x 0 (unitInterval.symm (x 0))),
    a.1.continuous.comp (continuous_pi fun j => by
      by_cases hj : j = 0
      · subst hj
        exact (unitInterval.continuous_symm.comp (continuous_apply 0)).congr
          fun x => (Function.update_self 0 _ x).symm
      · exact (continuous_apply j).congr fun x => (Function.update_of_ne hj _ x).symm)⟩,
   fun x ⟨j, hj⟩ => by
    by_cases hj0 : j = 0
    · subst hj0
      refine a.2 _ ⟨0, ?_⟩
      rw [Function.update_self]
      rcases hj with h | h <;> rw [h]
      · exact Or.inr unitInterval.symm_zero
      · exact Or.inl unitInterval.symm_one
    · exact a.2 _ ⟨j, by rwa [Function.update_of_ne hj0]⟩⟩

/-- Pushforward of `GenLoop` along a continuous map. -/
def gMap {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : Y₁ → Y₂} (hg : Continuous g) {N : Type*} {y : Y₁}
    (a : GenLoop N Y₁ y) : GenLoop N Y₂ (g y) :=
  ⟨ContinuousMap.comp ⟨g, hg⟩ a.1, fun x hx => congr_arg g (a.2 x hx)⟩

lemma gMap_mul {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : Y₁ → Y₂} (hg : Continuous g) {m : ℕ} {y : Y₁}
    (a b : GenLoop (Fin (m + 1)) Y₁ y) :
    gMap hg (gMul a b) = gMul (gMap hg a) (gMap hg b) := by
  ext x; change g (if (x 0 : ℝ) ≤ 1 / 2 then _ else _) = if (x 0 : ℝ) ≤ 1 / 2 then _ else _; split_ifs <;> rfl

lemma gMap_inv {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : Y₁ → Y₂} (hg : Continuous g) {m : ℕ} {y : Y₁}
    (a : GenLoop (Fin (m + 1)) Y₁ y) :
    gMap hg (gInv a) = gInv (gMap hg a) := rfl

lemma gMap_const {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : Y₁ → Y₂} (hg : Continuous g) {N : Type*} {y : Y₁} :
    gMap hg (GenLoop.const : GenLoop N Y₁ y) = GenLoop.const := rfl

/-- Construct a `GenLoop` family indexed by any parameter space `P`. -/
def mkGenLoopFamily {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z]
    {N : Type*} [TopologicalSpace N] {z : Z}
    (F : P × (N → I) → Z) (hF : Continuous F)
    (hb : ∀ p, ∀ x ∈ Cube.boundary N, F (p, x) = z) :
    C(P, GenLoop N Z z) :=
  ⟨fun p => ⟨⟨fun x => F (p, x), hF.comp ((continuous_const.prodMk continuous_id))⟩, hb p⟩,
   Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry
     (fun p => ⟨fun x => F (p, x), hF.comp (continuous_const.prodMk continuous_id)⟩) hF) _⟩

lemma continuous_gMul {Z : Type*} [TopologicalSpace Z] {z : Z} {m : ℕ} :
    Continuous (fun p : GenLoop (Fin (m + 1)) Z z × GenLoop (Fin (m + 1)) Z z =>
      gMul p.1 p.2) := by
  let F : (GenLoop (Fin (m + 1)) Z z × GenLoop (Fin (m + 1)) Z z) × CubeI (m + 1) → Z :=
    fun q => (gMul q.1.1 q.1.2).1 q.2
  have hF : Continuous F := by
    have hA : IsClosed {q : (GenLoop (Fin (m + 1)) Z z × GenLoop (Fin (m + 1)) Z z) ×
        CubeI (m + 1) | (q.2 0 : ℝ) ≤ 1 / 2} :=
      isClosed_le (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd))
        continuous_const
    have hB : IsClosed {q : (GenLoop (Fin (m + 1)) Z z × GenLoop (Fin (m + 1)) Z z) ×
        CubeI (m + 1) | (1 / 2 : ℝ) ≤ (q.2 0 : ℝ)} :=
      isClosed_le continuous_const
        (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd))
    have hupd : ∀ c : CubeI (m + 1) → I, Continuous c →
        Continuous (fun x : CubeI (m + 1) => Function.update x 0 (c x)) := fun c hc =>
      continuous_pi fun j => by
        by_cases hj : j = 0
        · subst hj; simpa using hc
        · simpa [Function.update_of_ne hj] using continuous_apply j
    have hevA : Continuous (fun q : (GenLoop (Fin (m + 1)) Z z × GenLoop (Fin (m + 1)) Z z) ×
        CubeI (m + 1) => q.1.1.1 (Function.update q.2 0 (realClampI (2 * (q.2 0 : ℝ))))) :=
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          ((hupd _ (continuous_realClampI.comp
            (continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))))).comp
            continuous_snd))
    have hevB : Continuous (fun q : (GenLoop (Fin (m + 1)) Z z × GenLoop (Fin (m + 1)) Z z) ×
        CubeI (m + 1) => q.1.2.1 (Function.update q.2 0 (realClampI (2 * (q.2 0 : ℝ) - 1)))) :=
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
          ((hupd _ (continuous_realClampI.comp
            ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))).sub
              continuous_const))).comp continuous_snd))
    refine continuous_of_closed_cover hA hB (fun q _ => le_total (q.2 0 : ℝ) (1 / 2))
      (hevA.continuousOn.congr fun q (hq : (q.2 0 : ℝ) ≤ 1 / 2) => if_pos hq)
      (hevB.continuousOn.congr fun q (hq : (1 / 2 : ℝ) ≤ (q.2 0 : ℝ)) => ?_)
    change (if (q.2 0 : ℝ) ≤ 1 / 2 then _ else _) = _
    by_cases hle : (q.2 0 : ℝ) ≤ 1 / 2
    · have h0 : (q.2 0 : ℝ) = 1 / 2 := le_antisymm hle hq
      change (if (q.2 0 : ℝ) ≤ 1 / 2 then q.1.1.1 (Function.update q.2 0 (realClampI (2 * (q.2 0 : ℝ))))
        else _) = q.1.2.1 (Function.update q.2 0 (realClampI (2 * (q.2 0 : ℝ) - 1)))
      rw [if_pos hle, h0]; norm_num
      exact (q.1.1.2 _ ⟨0, Or.inr (Function.update_self 0 1 q.2)⟩).trans
        (q.1.2.2 _ ⟨0, Or.inl (Function.update_self 0 0 q.2)⟩).symm
    · exact if_neg hle
  exact (mkGenLoopFamily F hF (fun p x hx => (gMul p.1 p.2).2 x hx)).continuous

lemma continuous_gMap {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : Y₁ → Y₂} (hg : Continuous g) {m : ℕ} {y : Y₁} :
    Continuous (gMap hg : GenLoop (Fin m) Y₁ y → GenLoop (Fin m) Y₂ (g y)) :=
  (mkGenLoopFamily (fun q : GenLoop (Fin m) Y₁ y × CubeI m => g (q.1.1 q.2))
    (hg.comp (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (fun a x hx => congr_arg g (a.2 x hx))).continuous

lemma continuous_gUpdate0 {m : ℕ} {P : Type*} [TopologicalSpace P]
    {c : P → I} (hc : Continuous c) {f : P → CubeI (m + 1)} (hf : Continuous f) :
    Continuous (fun p : P => Function.update (f p) 0 (c p)) :=
  continuous_pi fun j => by
    by_cases hj : j = 0
    · subst hj; exact hc.congr fun p => (Function.update_self 0 (c p) (f p)).symm
    · exact ((continuous_apply j).comp hf).congr fun p => by simp [Function.update_of_ne hj]

/-- Natural right-inverse path `gMul a (gInv a) ⟶ GenLoop.const`, functorial in `g`. -/
def gRinvPath {Z : Type*} [TopologicalSpace Z] {z : Z} {m : ℕ}
    (a : GenLoop (Fin (m + 1)) Z z) : Path (gMul a (gInv a)) GenLoop.const := by
  let cfn : I × CubeI (m + 1) → I := fun q =>
    let s : ℝ := (q.1 : ℝ)
    let u : ℝ := (q.2 0 : ℝ)
    realClampI ((1 - s) * (1 - |2 * u - 1|))
  have hcfn : Continuous cfn :=
    continuous_realClampI.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.sub
          ((continuous_const.mul
            (continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd))).sub
            continuous_const).abs))
  let F : I × CubeI (m + 1) → Z := fun q => a.1 (Function.update q.2 0 (cfn q))
  have hF : Continuous F := a.1.continuous.comp (continuous_gUpdate0 hcfn continuous_snd)
  let fam := mkGenLoopFamily F hF fun s x ⟨j, hj⟩ => by
    by_cases hj0 : j = 0
    · subst hj0
      have hc0 : cfn (s, x) = 0 := by
        dsimp [cfn]
        rcases hj with h | h <;> rw [h] <;> norm_num
      change a.1 (Function.update x 0 (cfn (s, x))) = z
      rw [hc0]; exact a.2 _ ⟨0, Or.inl (Function.update_self 0 0 x)⟩
    · exact a.2 _ ⟨j, by rwa [Function.update_of_ne hj0]⟩
  refine ⟨fam, ?_, ?_⟩
  · ext x
    change a.1 (Function.update x 0 (cfn (0, x))) = (gMul a (gInv a)).1 x
    dsimp only [cfn, gMul, gInv, ContinuousMap.coe_mk, Set.Icc.coe_zero]
    by_cases hle : (x 0 : ℝ) ≤ 1 / 2
    · rw [if_pos hle]
      have : (1 - (0 : ℝ)) * (1 - |2 * (x 0 : ℝ) - 1|) = 2 * (x 0 : ℝ) := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [this]
    · rw [if_neg hle]; push Not at hle
      have h1 : (1 - (0 : ℝ)) * (1 - |2 * (x 0 : ℝ) - 1|) = 2 - 2 * (x 0 : ℝ) := by
        rw [abs_of_pos (by linarith)]; ring
      rw [h1, Function.update_idem]
      congr 2; apply Subtype.ext
      have h2 := (x 0).2
      rw [realClampI_eq (by linarith [h2.2]) (by linarith [h2.1])]
      change 2 - 2 * (x 0 : ℝ) = 1 - (realClampI (2 * (x 0 : ℝ) - 1) : ℝ)
      rw [realClampI_eq (by linarith [h2.1]) (by linarith [h2.2])]; ring
  · ext x
    change a.1 (Function.update x 0 (cfn (1, x))) = z
    have hc0 : cfn (1, x) = 0 := by simp [cfn]
    rw [hc0]; exact a.2 _ ⟨0, Or.inl (Function.update_self 0 0 x)⟩

lemma gRinvPath_map {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : Y₁ → Y₂} (hg : Continuous g) {m : ℕ} {y : Y₁}
    (a : GenLoop (Fin (m + 1)) Y₁ y) (s : I) :
    gMap hg (gRinvPath a s) = gRinvPath (gMap hg a) s := rfl

/-- Natural cancellation homotopy `gMul (gMul a (gInv b)) b ⟶ a`, continuous in `(a, s)` and
strictly functorial in `g`. -/
def gCancelMap {Z : Type*} [TopologicalSpace Z] {z : Z} {m : ℕ}
    (b : GenLoop (Fin (m + 1)) Z z) :
    C(GenLoop (Fin (m + 1)) Z z × I, GenLoop (Fin (m + 1)) Z z) := by
  -- Phase 1 (`s ∈ [0, 1/2]`): associativity `(a * b⁻¹) * b → a * (b⁻¹ * b)` by shifting the
  -- breakpoints `(1/4, 1/2)` linearly to `(1/2, 3/4)`.
  -- Phase 2 (`s ∈ [1/2, 1]`): fold `b⁻¹ * b` to `const` on `[1/2, 1]`, and finally stretch `a`
  -- from `[0, 1/2]` to `[0, 1]`: split `[0, 1]` into `[0, 1/3]`, `[1/3, 2/3]`, `[2/3, 1]`!
  let G : (GenLoop (Fin (m + 1)) Z z × I) × CubeI (m + 1) → Z := fun q =>
    let a := q.1.1
    let s : ℝ := (q.1.2 : ℝ)
    let u : ℝ := (q.2 0 : ℝ)
    if s ≤ 1 / 3 then
      let t := 3 * s
      let p1 := (1 + t) / 4
      let p2 := (2 + t) / 4
      if u ≤ p1 then a.1 (Function.update q.2 0 (realClampI (u / p1)))
      else if u ≤ p2 then b.1 (Function.update q.2 0 (realClampI (1 - (u - p1) / (p2 - p1))))
      else b.1 (Function.update q.2 0 (realClampI ((u - p2) / (1 - p2))))
    else if s ≤ 2 / 3 then
      let t := 3 * s - 1
      if u ≤ 1 / 2 then a.1 (Function.update q.2 0 (realClampI (2 * u)))
      else b.1 (Function.update q.2 0 (realClampI (t + (1 - t) * |4 * u - 3|)))
    else
      let t := 3 * s - 2
      let p1 := (1 + t) / 2
      if u ≤ p1 then a.1 (Function.update q.2 0 (realClampI (u / p1)))
      else z
  have hG : Continuous G := by
    let T := (GenLoop (Fin (m + 1)) Z z × I) × CubeI (m + 1)
    have hs : Continuous (fun q : T => (q.1.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hu : Continuous (fun q : T => (q.2 0 : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply 0).comp continuous_snd)
    have ha_eval : ∀ c : T → I, Continuous c →
        Continuous (fun q : T => q.1.1.1 (Function.update q.2 0 (c q))) := fun c hc =>
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_gUpdate0 hc continuous_snd))
    have hb_eval : ∀ c : T → I, Continuous c →
        Continuous (fun q : T => b.1 (Function.update q.2 0 (c q))) := fun c hc =>
      b.1.continuous.comp (continuous_gUpdate0 hc continuous_snd)
    -- Region 1: `s ≤ 1/3`
    let S1 : Set T := {q | (q.1.2 : ℝ) ≤ 1 / 3}
    have hS1c : IsClosed S1 := isClosed_le hs continuous_const
    let p1fn : T → ℝ := fun q => (1 + 3 * (q.1.2 : ℝ)) / 4
    let p2fn : T → ℝ := fun q => (2 + 3 * (q.1.2 : ℝ)) / 4
    have hp1 : Continuous p1fn :=
      (continuous_const.add (continuous_const.mul hs)).div_const 4
    have hp2 : Continuous p2fn :=
      (continuous_const.add (continuous_const.mul hs)).div_const 4
    have hG1 : ContinuousOn G S1 := by
      let R1a : Set T := S1 ∩ {q | (q.2 0 : ℝ) ≤ p1fn q}
      let R1b : Set T := S1 ∩ {q | p1fn q ≤ (q.2 0 : ℝ) ∧ (q.2 0 : ℝ) ≤ p2fn q}
      let R1c : Set T := S1 ∩ {q | p2fn q ≤ (q.2 0 : ℝ)}
      have h1a : ContinuousOn G R1a :=
        (ha_eval (fun q => realClampI ((q.2 0 : ℝ) / p1fn q))
          (continuous_realClampI.comp (hu.div hp1 fun q => by
            dsimp [p1fn]; linarith [q.1.2.2.1]))).continuousOn.congr
          fun q ⟨(hqs : (q.1.2 : ℝ) ≤ 1 / 3), (hqu : (q.2 0 : ℝ) ≤ p1fn q)⟩ => by
            dsimp only [G]; rw [if_pos hqs]; exact if_pos hqu
      have h1b : ContinuousOn G R1b :=
        (hb_eval (fun q => realClampI (1 - ((q.2 0 : ℝ) - p1fn q) / (p2fn q - p1fn q)))
          (continuous_realClampI.comp (continuous_const.sub ((hu.sub hp1).div (hp2.sub hp1)
            fun q => by dsimp [p1fn, p2fn]; linarith)))).continuousOn.congr
          fun q ⟨(hqs : (q.1.2 : ℝ) ≤ 1 / 3), (hqu1 : p1fn q ≤ (q.2 0 : ℝ)),
              (hqu2 : (q.2 0 : ℝ) ≤ p2fn q)⟩ => by
            dsimp only [G]; rw [if_pos hqs]
            by_cases hle : (q.2 0 : ℝ) ≤ p1fn q
            · have heq : (q.2 0 : ℝ) = p1fn q := le_antisymm hle hqu1
              have hp1pos : 0 < p1fn q := by dsimp [p1fn]; linarith [q.1.2.2.1]
              change (if (q.2 0 : ℝ) ≤ p1fn q then _ else _) = _
              rw [if_pos hle, heq, div_self hp1pos.ne', sub_self, zero_div, sub_zero,
                realClampI_one]
              exact (q.1.1.2 _ ⟨0, Or.inr (Function.update_self 0 1 q.2)⟩).trans
                (b.2 _ ⟨0, Or.inr (Function.update_self 0 1 q.2)⟩).symm
            · change (if (q.2 0 : ℝ) ≤ p1fn q then _ else if (q.2 0 : ℝ) ≤ p2fn q then _ else _) = _
              rw [if_neg hle, if_pos hqu2]
      have h1c : ContinuousOn G R1c :=
        (hb_eval (fun q => realClampI (((q.2 0 : ℝ) - p2fn q) / max (1 / 8) (1 - p2fn q)))
          (continuous_realClampI.comp ((hu.sub hp2).div
            (continuous_const.max (continuous_const.sub hp2))
            fun q => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8)
              (le_max_left _ _))))).continuousOn.congr
          fun q ⟨(hqs : (q.1.2 : ℝ) ≤ 1 / 3), (hqu : p2fn q ≤ (q.2 0 : ℝ))⟩ => by
            have hp12 : p1fn q < p2fn q := by dsimp [p1fn, p2fn]; linarith
            have hn1 : ¬ (q.2 0 : ℝ) ≤ p1fn q := by linarith
            have hmax : max (1 / 8 : ℝ) (1 - p2fn q) = 1 - p2fn q :=
              max_eq_right (by dsimp [p2fn]; linarith)
            dsimp only [G, p1fn, p2fn] at hmax hn1 hqu ⊢
            rw [if_pos hqs, if_neg hn1, hmax]
            by_cases hle : (q.2 0 : ℝ) ≤ (2 + 3 * (q.1.2 : ℝ)) / 4
            · have heq : (q.2 0 : ℝ) = (2 + 3 * (q.1.2 : ℝ)) / 4 := le_antisymm hle hqu
              have hne12 : (2 + 3 * (q.1.2 : ℝ)) / 4 - (1 + 3 * (q.1.2 : ℝ)) / 4 ≠ 0 := by linarith
              rw [if_pos hle, heq, sub_self, zero_div, div_self hne12, sub_self]
            · exact if_neg hle
      refine continuousOn_union_closed (hS1c.inter (isClosed_le hu hp1))
        ((hS1c.inter ((isClosed_le hp1 hu).inter (isClosed_le hu hp2))).union
          (hS1c.inter (isClosed_le hp2 hu)))
        (fun q hqs => ?_) h1a
        (continuousOn_union_closed
          (hS1c.inter ((isClosed_le hp1 hu).inter (isClosed_le hu hp2)))
          (hS1c.inter (isClosed_le hp2 hu)) Subset.rfl h1b h1c)
      rcases le_total (q.2 0 : ℝ) (p1fn q) with h1 | h1
      · exact Or.inl ⟨hqs, h1⟩
      · rcases le_total (q.2 0 : ℝ) (p2fn q) with h2 | h2
        · exact Or.inr (Or.inl ⟨hqs, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hqs, h2⟩)
    -- Region 2: `1/3 ≤ s ≤ 2/3`
    let S2 : Set T := {q | (1 / 3 : ℝ) ≤ (q.1.2 : ℝ) ∧ (q.1.2 : ℝ) ≤ 2 / 3}
    have hS2c : IsClosed S2 := (isClosed_le continuous_const hs).inter (isClosed_le hs continuous_const)
    let g2 : T → Z := fun q =>
      let t := 3 * (q.1.2 : ℝ) - 1
      let u := (q.2 0 : ℝ)
      if u ≤ 1 / 2 then q.1.1.1 (Function.update q.2 0 (realClampI (2 * u)))
      else b.1 (Function.update q.2 0 (realClampI (t + (1 - t) * |4 * u - 3|)))
    have hg2 : ContinuousOn g2 S2 := by
      let R2a : Set T := S2 ∩ {q | (q.2 0 : ℝ) ≤ 1 / 2}
      let R2b : Set T := S2 ∩ {q | (1 / 2 : ℝ) ≤ (q.2 0 : ℝ)}
      have h2a : ContinuousOn g2 R2a :=
        (ha_eval (fun q => realClampI (2 * (q.2 0 : ℝ)))
          (continuous_realClampI.comp (continuous_const.mul hu))).continuousOn.congr
          fun q ⟨_, hqu⟩ => if_pos hqu
      have h2b : ContinuousOn g2 R2b :=
        (hb_eval (fun q => realClampI ((3 * (q.1.2 : ℝ) - 1) +
            (1 - (3 * (q.1.2 : ℝ) - 1)) * |4 * (q.2 0 : ℝ) - 3|))
          (continuous_realClampI.comp
            ((continuous_const.mul hs |>.sub continuous_const).add
              ((continuous_const.sub (continuous_const.mul hs |>.sub continuous_const)).mul
                ((continuous_const.mul hu).sub continuous_const).abs)))).continuousOn.congr
          fun q ⟨_, hqu⟩ => by
            dsimp only [g2]
            by_cases hle : (q.2 0 : ℝ) ≤ 1 / 2
            · have hu0 : (q.2 0 : ℝ) = 1 / 2 := le_antisymm hle hqu
              rw [if_pos hle, hu0, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
                show |(4 : ℝ) * (1 / 2) - 3| = 1 by norm_num, mul_one, add_sub_cancel,
                realClampI_one]
              exact (q.1.1.2 _ ⟨0, Or.inr (Function.update_self 0 1 q.2)⟩).trans
                (b.2 _ ⟨0, Or.inr (Function.update_self 0 1 q.2)⟩).symm
            · exact if_neg hle
      exact continuousOn_union_closed (hS2c.inter (isClosed_le hu continuous_const))
        (hS2c.inter (isClosed_le continuous_const hu))
        (fun q hq => (le_total (q.2 0 : ℝ) (1 / 2)).imp (fun h => ⟨hq, h⟩) (fun h => ⟨hq, h⟩))
        h2a h2b
    have hG2 : ContinuousOn G S2 := hg2.congr fun q ⟨hq1, hq2⟩ => by
      dsimp only [G, g2]
      by_cases hle : (q.1.2 : ℝ) ≤ 1 / 3
      · have hs0 : (q.1.2 : ℝ) = 1 / 3 := le_antisymm hle hq1
        rw [if_pos hle, hs0]
        norm_num
        by_cases hu1 : (q.2 0 : ℝ) ≤ 1 / 2
        · rw [if_pos hu1, if_pos hu1, show (q.2 0 : ℝ) / (1 / 2) = 2 * (q.2 0 : ℝ) by ring]
        · rw [if_neg hu1, if_neg hu1]
          push Not at hu1
          by_cases hu2 : (q.2 0 : ℝ) ≤ 3 / 4
          · rw [if_pos hu2, abs_of_nonpos (by linarith),
              show 1 - ((q.2 0 : ℝ) - 1 / 2) / (1 / 4) = -(4 * (q.2 0 : ℝ) - 3) by ring]
          · rw [if_neg hu2]; push Not at hu2
            rw [abs_of_pos (by linarith),
              show ((q.2 0 : ℝ) - 3 / 4) / (1 / 4) = 4 * (q.2 0 : ℝ) - 3 by ring]
      · rw [if_neg hle, if_pos hq2]
    -- Region 3: `2/3 ≤ s`
    let S3 : Set T := {q | (2 / 3 : ℝ) ≤ (q.1.2 : ℝ)}
    have hS3c : IsClosed S3 := isClosed_le continuous_const hs
    let p3fn : T → ℝ := fun q => (1 + (3 * (q.1.2 : ℝ) - 2)) / 2
    have hp3 : Continuous p3fn :=
      (continuous_const.add ((continuous_const.mul hs).sub continuous_const)).div_const 2
    let g3 : T → Z := fun q =>
      if (q.2 0 : ℝ) ≤ p3fn q then
        q.1.1.1 (Function.update q.2 0 (realClampI ((q.2 0 : ℝ) / p3fn q)))
      else z
    have hg3 : ContinuousOn g3 S3 := by
      let R3a : Set T := S3 ∩ {q | (q.2 0 : ℝ) ≤ p3fn q}
      let R3b : Set T := S3 ∩ {q | p3fn q ≤ (q.2 0 : ℝ)}
      have h3a : ContinuousOn g3 R3a :=
        (ha_eval (fun q => realClampI ((q.2 0 : ℝ) / max (1 / 4) (p3fn q)))
          (continuous_realClampI.comp (hu.div (continuous_const.max hp3) fun q =>
            ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4)
              (le_max_left _ _))))).continuousOn.congr
          fun q ⟨(hqs : (2 / 3 : ℝ) ≤ (q.1.2 : ℝ)), (hqu : (q.2 0 : ℝ) ≤ p3fn q)⟩ => by
            dsimp only [g3]
            rw [if_pos hqu]
            exact congr_arg (fun d : ℝ => q.1.1.1 (Function.update q.2 0 (realClampI ((q.2 0 : ℝ) / d))))
              (max_eq_right (by dsimp [p3fn]; linarith)).symm
      have h3b : ContinuousOn g3 R3b := continuousOn_const.congr fun q ⟨(hqs : (2 / 3 : ℝ) ≤ (q.1.2 : ℝ)), (hqu : p3fn q ≤ (q.2 0 : ℝ))⟩ => by
        dsimp only [g3]
        by_cases hle : (q.2 0 : ℝ) ≤ p3fn q
        · have heq : (q.2 0 : ℝ) = p3fn q := le_antisymm hle hqu
          have hpos : 0 < p3fn q := by dsimp [p3fn]; linarith
          rw [if_pos hle, heq, div_self hpos.ne', realClampI_one]
          exact q.1.1.2 _ ⟨0, Or.inr (Function.update_self 0 1 q.2)⟩
        · exact if_neg hle
      exact continuousOn_union_closed (hS3c.inter (isClosed_le hu hp3))
        (hS3c.inter (isClosed_le hp3 hu))
        (fun q hq => (le_total (q.2 0 : ℝ) (p3fn q)).imp (fun h => ⟨hq, h⟩) (fun h => ⟨hq, h⟩))
        h3a h3b
    have hG3 : ContinuousOn G S3 := hg3.congr fun q (hqs : (2 / 3 : ℝ) ≤ (q.1.2 : ℝ)) => by
      dsimp only [G, g3]
      rw [if_neg (by linarith)]
      by_cases hle : (q.1.2 : ℝ) ≤ 2 / 3
      · have hs0 : (q.1.2 : ℝ) = 2 / 3 := le_antisymm hle hqs
        have hp30 : p3fn q = 1 / 2 := by dsimp [p3fn]; rw [hs0]; norm_num
        rw [if_pos hle, hs0, hp30]; norm_num
        by_cases hu1 : (q.2 0 : ℝ) ≤ 1 / 2
        · rw [if_pos hu1, if_pos hu1, show 2 * (q.2 0 : ℝ) = (q.2 0 : ℝ) / (1 / 2) by ring]
        · rw [if_neg hu1, if_neg hu1]; exact b.2 _ ⟨0, Or.inr (Function.update_self 0 1 q.2)⟩
      · exact if_neg hle
    refine continuous_of_closed_cover hS1c (hS2c.union hS3c)
      (fun q _ => ?_) hG1 (continuousOn_union_closed hS2c hS3c Subset.rfl hG2 hG3)
    rcases le_total (q.1.2 : ℝ) (1 / 3) with h1 | h1
    · exact Or.inl h1
    · rcases le_total (q.1.2 : ℝ) (2 / 3) with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr h2)
  refine mkGenLoopFamily G hG fun ⟨a, s⟩ x ⟨j, hj⟩ => ?_
  by_cases hj0 : j = 0
  · subst hj0
    dsimp only [G]
    rcases hj with h0 | h1
    · have hx0 : (x 0 : ℝ) = 0 := congr_arg Subtype.val h0
      rw [hx0]
      have hp1 : (0 : ℝ) ≤ (1 + 3 * (s : ℝ)) / 4 := by linarith [s.2.1]
      by_cases hs1 : (s : ℝ) ≤ 1 / 3
      · rw [if_pos hs1, if_pos hp1, zero_div, realClampI_zero]
        exact a.2 _ ⟨0, Or.inl (Function.update_self 0 0 x)⟩
      · rw [if_neg hs1]
        by_cases hs2 : (s : ℝ) ≤ 2 / 3
        · rw [if_pos hs2, if_pos (by norm_num), mul_zero, realClampI_zero]
          exact a.2 _ ⟨0, Or.inl (Function.update_self 0 0 x)⟩
        · push Not at hs2
          rw [if_neg (not_le.2 hs2), if_pos (by linarith : (0 : ℝ) ≤ (1 + (3 * (s : ℝ) - 2)) / 2),
            zero_div, realClampI_zero]
          exact a.2 _ ⟨0, Or.inl (Function.update_self 0 0 x)⟩
    · have hx1 : (x 0 : ℝ) = 1 := congr_arg Subtype.val h1
      rw [hx1]
      by_cases hs1 : (s : ℝ) ≤ 1 / 3
      · rw [if_pos hs1, if_neg (by linarith), if_neg (by linarith),
          div_self (by linarith : (1 : ℝ) - (2 + 3 * (s : ℝ)) / 4 ≠ 0), realClampI_one]
        exact b.2 _ ⟨0, Or.inr (Function.update_self 0 1 x)⟩
      · rw [if_neg hs1]
        by_cases hs2 : (s : ℝ) ≤ 2 / 3
        · rw [if_pos hs2, if_neg (by norm_num), show |(4 : ℝ) * 1 - 3| = 1 by norm_num, mul_one,
            add_sub_cancel, realClampI_one]
          exact b.2 _ ⟨0, Or.inr (Function.update_self 0 1 x)⟩
        · rw [if_neg hs2]
          by_cases hle : (1 : ℝ) ≤ (1 + (3 * (s : ℝ) - 2)) / 2
          · have heq : (1 + (3 * (s : ℝ) - 2)) / 2 = 1 := le_antisymm (by linarith [s.2.2]) hle
            rw [if_pos hle, heq, div_one, realClampI_one]
            exact a.2 _ ⟨0, Or.inr (Function.update_self 0 1 x)⟩
          · exact if_neg hle
  · have hja : ∀ c : I, a.1 (Function.update x 0 c) = z :=
      fun c => a.2 _ ⟨j, by rwa [Function.update_of_ne hj0]⟩
    have hjb : ∀ c : I, b.1 (Function.update x 0 c) = z :=
      fun c => b.2 _ ⟨j, by rwa [Function.update_of_ne hj0]⟩
    dsimp only [G]
    split_ifs <;> simp [hja, hjb]

lemma gCancelMap_zero {Z : Type*} [TopologicalSpace Z] {z : Z} {m : ℕ}
    (b a : GenLoop (Fin (m + 1)) Z z) :
    gCancelMap b (a, 0) = gMul (gMul a (gInv b)) b := by
  ext x
  change (gCancelMap b (a, 0)).1 x = (gMul (gMul a (gInv b)) b).1 x
  dsimp only [gCancelMap, mkGenLoopFamily, gMul, gInv, ContinuousMap.coe_mk, Set.Icc.coe_zero]
  norm_num
  by_cases h2 : (x 0 : ℝ) ≤ 1 / 2
  · have h2x : (realClampI (2 * (x 0 : ℝ)) : ℝ) = 2 * (x 0 : ℝ) :=
      realClampI_eq (by linarith [(x 0).2.1]) (by linarith)
    by_cases h1 : (x 0 : ℝ) ≤ 1 / 4
    · rw [if_pos h1, if_pos h2, h2x, if_pos (by linarith)]
      exact congr_arg (fun r : ℝ => a.1 (Function.update x 0 (realClampI r))) (by ring)
    · rw [if_neg h1, if_pos h2, if_pos h2, h2x, if_neg (by linarith)]
      congr 2; apply Subtype.ext
      change (realClampI _ : ℝ) = 1 - (realClampI (2 * (2 * (x 0 : ℝ)) - 1) : ℝ)
      rw [realClampI_eq (by linarith) (by linarith),
        realClampI_eq (by linarith) (by linarith)]; ring
  · rw [if_neg (by linarith), if_neg h2, if_neg h2]
    exact congr_arg (fun r : ℝ => b.1 (Function.update x 0 (realClampI r))) (by ring)

lemma gCancelMap_one {Z : Type*} [TopologicalSpace Z] {z : Z} {m : ℕ}
    (b a : GenLoop (Fin (m + 1)) Z z) :
    gCancelMap b (a, 1) = a := by
  ext x
  change (gCancelMap b (a, 1)).1 x = a.1 x
  dsimp only [gCancelMap, mkGenLoopFamily, ContinuousMap.coe_mk, Set.Icc.coe_one]
  norm_num
  rw [if_pos (x 0).2.2, show realClampI (x 0 : ℝ) = x 0 from
    Subtype.ext (realClampI_eq (x 0).2.1 (x 0).2.2), Function.update_eq_self]

lemma gCancelMap_map {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : Y₁ → Y₂} (hg : Continuous g) {m : ℕ} {y : Y₁}
    (b a : GenLoop (Fin (m + 1)) Y₁ y) (s : I) :
    gMap hg (gCancelMap b (a, s)) = gCancelMap (gMap hg b) (gMap hg a, s) := by
  ext x
  change g ((gCancelMap b (a, s)).1 x) = (gCancelMap (gMap hg b) (gMap hg a, s)).1 x
  dsimp only [gCancelMap, mkGenLoopFamily, gMap, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
  split_ifs <;> rfl

/-- Naturality square: if `γ : Path x₀ x₀` and `c : X × I → X` is continuous with `c(x, 0) = f x`
and `c(x, 1) = x`, then `c₀.symm.trans ((γ.map hf).trans c₀)` is `Path.Homotopic` to `γ`. -/
lemma path_homotopic_conj_nat {X : Type*} [TopologicalSpace X] {x₀ : X}
    (γ : Path x₀ x₀) {f : X → X} (hf : Continuous f)
    {c : X × I → X} (hc : Continuous c)
    (hc0 : ∀ x, c (x, 0) = f x) (hc1 : ∀ x, c (x, 1) = x) :
    let c₀ : Path (f x₀) x₀ := ⟨⟨fun s => c (x₀, s), hc.comp ((continuous_const.prodMk continuous_id))⟩,
      hc0 x₀, hc1 x₀⟩
    Path.Homotopic (c₀.symm.trans ((γ.map hf).trans c₀)) γ := by
  intro c₀
  -- Define homotopy parametrized by `r ∈ I`: at `r`, run `s ↦ c(x₀, 1 - (1-r)*s)` backwards?
  -- Direct: `s ↦ c(x₀, 1 - s*(1-r))` from `x₀` to `c(x₀, r)`, then `t ↦ c(γ t, r)` from
  -- `c(x₀, r)` to `c(x₀, r)`, then `s ↦ c(x₀, r + s*(1-r))` from `c(x₀, r)` to `x₀`!
  let cr : I → Path x₀ x₀ := fun r =>
    let pL : Path x₀ (c (x₀, r)) :=
      ⟨⟨fun s => c (x₀, realClampI (1 - (s : ℝ) * (1 - (r : ℝ)))),
        hc.comp (continuous_const.prodMk (continuous_realClampI.comp
          (continuous_const.sub ((continuous_subtype_val.comp continuous_id).mul
            continuous_const))))⟩,
       by simp [hc1],
       by
        change c (x₀, realClampI (1 - 1 * (1 - (r : ℝ)))) = c (x₀, r)
        have h1 : 1 - 1 * (1 - (r : ℝ)) = (r : ℝ) := by ring
        rw [h1]; congr 2; exact Subtype.ext (realClampI_eq r.2.1 r.2.2)⟩
    let pM : Path (c (x₀, r)) (c (x₀, r)) :=
      ⟨⟨fun t => c (γ t, r), hc.comp (γ.continuous.prodMk continuous_const)⟩, by simp, by simp⟩
    let pR : Path (c (x₀, r)) x₀ :=
      ⟨⟨fun s => c (x₀, realClampI ((r : ℝ) + (s : ℝ) * (1 - (r : ℝ)))),
        hc.comp (continuous_const.prodMk (continuous_realClampI.comp
          (continuous_const.add ((continuous_subtype_val.comp continuous_id).mul
            continuous_const))))⟩,
       by
        change c (x₀, realClampI ((r : ℝ) + 0 * (1 - (r : ℝ)))) = c (x₀, r)
        rw [zero_mul, add_zero]
        congr 2; exact Subtype.ext (realClampI_eq r.2.1 r.2.2),
       by
        change c (x₀, realClampI ((r : ℝ) + 1 * (1 - (r : ℝ)))) = x₀
        rw [show (r : ℝ) + 1 * (1 - (r : ℝ)) = 1 by ring, realClampI_one, hc1]⟩
    pL.trans (pM.trans pR)
  have h0 : cr 0 = c₀.symm.trans ((γ.map hf).trans c₀) := by
    ext t
    simp only [cr, c₀, Path.trans_apply]
    split_ifs with h1 h2
    · change c (x₀, realClampI _) = c (x₀, unitInterval.symm _)
      congr 2; apply Subtype.ext
      rw [Set.Icc.coe_zero, sub_zero, mul_one]
      exact realClampI_eq (by linarith [h1]) (by linarith [t.2.1])
    · change c (γ _, 0) = f (γ _); exact hc0 _
    · change c (x₀, realClampI _) = c (x₀, _)
      congr 2; apply Subtype.ext
      rw [Set.Icc.coe_zero, zero_add, sub_zero, mul_one]
      exact realClampI_eq (by linarith) (by linarith [t.2.2])
  have h1 : cr 1 = (Path.refl x₀).trans (γ.trans (Path.refl x₀)) := by
    ext t
    simp only [cr, Path.trans_apply, Path.refl_apply]
    split_ifs with h1 h2
    · change c (x₀, realClampI (1 - _ * (1 - (1 : ℝ)))) = x₀
      rw [sub_self, mul_zero, sub_zero, realClampI_one, hc1]
    · exact hc1 _
    · change c (x₀, realClampI ((1 : ℝ) + _ * (1 - (1 : ℝ)))) = x₀
      rw [sub_self, mul_zero, add_zero, realClampI_one, hc1]
  have hH : Path.Homotopic (cr 0) (cr 1) := by
    refine ⟨{
      toFun := fun q => cr q.1 q.2
      continuous_toFun := by
        have hL : Continuous (fun q : I × I =>
            c (x₀, realClampI (1 - 2 * (q.2 : ℝ) * (1 - (q.1 : ℝ))))) :=
          hc.comp (continuous_const.prodMk (continuous_realClampI.comp
            (continuous_const.sub ((continuous_const.mul
              (continuous_subtype_val.comp continuous_snd)).mul
              (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))))
        have hM : Continuous (fun q : I × I =>
            c (γ (realClampI (4 * (q.2 : ℝ) - 2)), q.1)) :=
          hc.comp ((γ.continuous.comp (continuous_realClampI.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
              continuous_const))).prodMk continuous_fst)
        have hR : Continuous (fun q : I × I =>
            c (x₀, realClampI ((q.1 : ℝ) + (4 * (q.2 : ℝ) - 3) * (1 - (q.1 : ℝ))))) :=
          hc.comp (continuous_const.prodMk (continuous_realClampI.comp
            ((continuous_subtype_val.comp continuous_fst).add
              (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
                continuous_const).mul
                (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))))
        have hS1 : IsClosed {q : I × I | (q.2 : ℝ) ≤ 1 / 2} :=
          isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
        have hS2 : IsClosed {q : I × I | (1 / 2 : ℝ) ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 3 / 4} :=
          (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
            (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
        have hS3 : IsClosed {q : I × I | (3 / 4 : ℝ) ≤ (q.2 : ℝ)} :=
          isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
        refine continuous_of_closed_cover hS1 (hS2.union hS3)
          (fun q _ => by
            rcases le_total (q.2 : ℝ) (1 / 2) with h | h
            · exact Or.inl h
            · rcases le_total (q.2 : ℝ) (3 / 4) with h' | h'
              · exact Or.inr (Or.inl ⟨h, h'⟩)
              · exact Or.inr (Or.inr h'))
          (hL.continuousOn.congr fun q (hq : (q.2 : ℝ) ≤ 1 / 2) => by
            dsimp only [cr]; rw [Path.trans_apply, dif_pos hq]; rfl)
          (continuousOn_union_closed hS2 hS3 Subset.rfl
            (hM.continuousOn.congr fun q ⟨(hq1 : (1 / 2 : ℝ) ≤ (q.2 : ℝ)),
                (hq2 : (q.2 : ℝ) ≤ 3 / 4)⟩ => by
              dsimp only [cr]; rw [Path.trans_apply]
              by_cases hle : (q.2 : ℝ) ≤ 1 / 2
              · have ht : (q.2 : ℝ) = 1 / 2 := le_antisymm hle hq1
                rw [dif_pos hle]
                change c (x₀, realClampI (1 - (2 * (q.2 : ℝ)) * (1 - (q.1 : ℝ)))) =
                  c (γ (realClampI (4 * (q.2 : ℝ) - 2)), q.1)
                rw [ht]; norm_num
                rw [show realClampI (q.1 : ℝ) = q.1 from
                  Subtype.ext (realClampI_eq q.1.2.1 q.1.2.2)]
              · have h2 : 2 * (q.2 : ℝ) - 1 ≤ 1 / 2 := by linarith
                rw [dif_neg hle, Path.trans_apply, dif_pos h2]
                change c (γ ⟨2 * (2 * (q.2 : ℝ) - 1), _⟩, q.1) =
                  c (γ (realClampI (4 * (q.2 : ℝ) - 2)), q.1)
                refine congr_arg (fun s : I => c (γ s, q.1)) (Subtype.ext ?_)
                change 2 * (2 * (q.2 : ℝ) - 1) = (realClampI (4 * (q.2 : ℝ) - 2) : ℝ)
                rw [realClampI_eq (by linarith) (by linarith)]; ring)
            (hR.continuousOn.congr fun q (hq : (3 / 4 : ℝ) ≤ (q.2 : ℝ)) => by
              dsimp only [cr]
              rw [Path.trans_apply, dif_neg (by linarith), Path.trans_apply]
              by_cases hle : 2 * (q.2 : ℝ) - 1 ≤ 1 / 2
              · have ht : (q.2 : ℝ) = 3 / 4 := by linarith
                rw [dif_pos hle]
                have hs1 : (⟨2 * (2 * (q.2 : ℝ) - 1), by constructor <;> linarith⟩ : I) = 1 :=
                  Subtype.ext (by change 2 * (2 * (q.2 : ℝ) - 1) = 1; linarith)
                change c (γ ⟨2 * (2 * (q.2 : ℝ) - 1), _⟩, q.1) =
                  c (x₀, realClampI ((q.1 : ℝ) + (4 * (q.2 : ℝ) - 3) * (1 - (q.1 : ℝ))))
                rw [hs1, γ.target, ht]; norm_num
                rw [show realClampI (q.1 : ℝ) = q.1 from
                  Subtype.ext (realClampI_eq q.1.2.1 q.1.2.2)]
              · rw [dif_neg hle]
                exact congr_arg (fun v : ℝ => c (x₀, realClampI v)) (by ring)))
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := fun r t ht => by
        rcases Set.mem_insert_iff.1 ht with rfl | ht
        · exact (cr r).source.trans (cr 0).source.symm
        · rw [Set.mem_singleton_iff.1 ht]; exact (cr r).target.trans (cr 0).target.symm }⟩
  rw [h0, h1] at hH
  exact hH.trans ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl γ))

/-- Convert between `GenLoop.Homotopic a b` and `Path a b` in `GenLoop (Fin k) Z z`. -/
def pathOfGenLoopHomotopic {Z : Type*} [TopologicalSpace Z] {z : Z} {k : ℕ}
    {a b : GenLoop (Fin k) Z z} (H : a.1.HomotopyRel b.1 (Cube.boundary (Fin k))) :
    Path a b :=
  ⟨mkGenLoopFamily (fun q : I × CubeI k => H q) H.continuous_toFun
    (fun t x hx => (H.prop' t x hx).trans (a.2 x hx)),
   by ext x; exact H.map_zero_left x,
   by ext x; exact H.map_one_left x⟩

def genLoopHomotopyOfPath {Z : Type*} [TopologicalSpace Z] {z : Z} {k : ℕ}
    {a b : GenLoop (Fin k) Z z} (p : Path a b) :
    a.1.HomotopyRel b.1 (Cube.boundary (Fin k)) where
  toFun q := (p q.1).1 q.2
  continuous_toFun := continuous_eval.comp
    ((continuous_subtype_val.comp (p.continuous.comp continuous_fst)).prodMk continuous_snd)
  map_zero_left x := by change (p 0).1 x = a.1 x; rw [p.source]
  map_one_left x := by change (p 1).1 x = b.1 x; rw [p.target]
  prop' t x hx := ((p t).2 x hx).trans (a.2 x hx).symm

/-- Bridge between loops `Path GenLoop.const GenLoop.const` in `GenLoop (Fin k) Z z` and
`GenLoop (Fin (k + 1)) Z z` via `Fin.cons`. -/
def genLoopOfConstLoop {Z : Type*} [TopologicalSpace Z] {z : Z} {k : ℕ}
    (ξ : Path (GenLoop.const : GenLoop (Fin k) Z z) GenLoop.const) :
    GenLoop (Fin (k + 1)) Z z :=
  ⟨⟨fun w => (ξ (w 0)).1 (Fin.tail w),
    continuous_eval.comp
      ((continuous_subtype_val.comp (ξ.continuous.comp (continuous_apply 0))).prodMk
        (continuous_pi fun j => continuous_apply j.succ))⟩,
   fun w ⟨j, hj⟩ => by
    refine Fin.cases ?_ (fun i hi => ?_) j hj
    · rintro (h0 | h1)
      · change (ξ (w 0)).1 (Fin.tail w) = z; rw [h0, ξ.source]; rfl
      · change (ξ (w 0)).1 (Fin.tail w) = z; rw [h1, ξ.target]; rfl
    · exact (ξ (w 0)).2 (Fin.tail w) ⟨i, hi⟩⟩

def constLoopOfGenLoop {Z : Type*} [TopologicalSpace Z] {z : Z} {k : ℕ}
    (ω : GenLoop (Fin (k + 1)) Z z) :
    Path (GenLoop.const : GenLoop (Fin k) Z z) GenLoop.const :=
  ⟨mkGenLoopFamily (fun q : I × CubeI k => ω.1 (Fin.cons q.1 q.2))
    (ω.1.continuous.comp (continuous_pi fun j =>
      Fin.cases continuous_fst
        (fun i => (continuous_apply i).comp continuous_snd) j))
    (fun t x ⟨i, hi⟩ => ω.2 (Fin.cons t x) ⟨i.succ, hi⟩),
   by ext x; exact ω.2 (Fin.cons 0 x) ⟨0, Or.inl rfl⟩,
   by ext x; exact ω.2 (Fin.cons 1 x) ⟨0, Or.inr rfl⟩⟩

lemma constLoop_genLoop_homotopic {Z : Type*} [TopologicalSpace Z] {z : Z} {k : ℕ}
    {ω : GenLoop (Fin (k + 1)) Z z}
    {ξ : Path (GenLoop.const : GenLoop (Fin k) Z z) GenLoop.const}
    (h : GenLoop.Homotopic ω (genLoopOfConstLoop ξ)) :
    Path.Homotopic (constLoopOfGenLoop ω) ξ := by
  rcases h with ⟨H⟩
  refine ⟨{
    toFun := fun q =>
      mkGenLoopFamily (fun r : (I × I) × CubeI k => H (r.1.1, Fin.cons r.1.2 r.2))
        (H.continuous_toFun.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_pi fun j =>
            Fin.cases (continuous_snd.comp continuous_fst)
              (fun i => (continuous_apply i).comp continuous_snd) j)))
        (fun p x ⟨i, hi⟩ =>
          (H.prop' p.1 (Fin.cons p.2 x) ⟨i.succ, hi⟩).trans (ω.2 _ ⟨i.succ, hi⟩)) q
    continuous_toFun := map_continuous _
    map_zero_left := fun t => by ext x; exact H.map_zero_left (Fin.cons t x)
    map_one_left := fun t => by
      ext x
      exact H.map_one_left (Fin.cons t x)
    prop' := fun r t ht => by
      rcases Set.mem_insert_iff.1 ht with rfl | ht
      · ext x; exact H.prop' r (Fin.cons 0 x) ⟨0, Or.inl rfl⟩
      · rw [Set.mem_singleton_iff.1 ht]; ext x
        exact H.prop' r (Fin.cons 1 x) ⟨0, Or.inr rfl⟩ }⟩

/-- Loop-killing lemma: given `ℓ₀, ℓ₁ ∈ Ω^{m+1}(Y₁, y)` with `g ∘ ℓ₀ = g ∘ ℓ₁ = m₀`, injectivity
on `π_{m+1}` and surjectivity on `π_{m+2}` produce a path `K₁ : Path ℓ₀ ℓ₁` such that
`K₁.map (gMap hgc)` is `Path.Homotopic` to `Path.refl m₀`. -/
lemma kill_genLoop_path {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {g : Y₁ → Y₂}
    (hgc : Continuous g) (m : ℕ) {y : Y₁}
    (hinj : Function.Injective (inducedHomotopyGroup hgc (m + 1) y))
    (hsurj : Function.Surjective (inducedHomotopyGroup hgc (m + 2) y))
    (ℓ₀ ℓ₁ : GenLoop (Fin (m + 1)) Y₁ y)
    (heq : gMap hgc ℓ₁ = gMap hgc ℓ₀) :
    ∃ K₁ : Path ℓ₀ ℓ₁,
      Path.Homotopic ((K₁.map (continuous_gMap hgc)).cast rfl heq.symm) (Path.refl (gMap hgc ℓ₀)) := by
  set m₀ := gMap hgc ℓ₀
  have hq : (⟦ℓ₀⟧ : HomotopyGroup.Pi (m + 1) Y₁ y) = ⟦ℓ₁⟧ := by
    apply hinj
    change (⟦gMap hgc ℓ₀⟧ : HomotopyGroup.Pi (m + 1) Y₂ (g y)) = ⟦gMap hgc ℓ₁⟧
    rw [heq]
  obtain ⟨H₀⟩ := Quotient.exact hq
  let K₀ : Path ℓ₀ ℓ₁ := pathOfGenLoopHomotopic H₀
  let γ : Path m₀ m₀ := (K₀.map (continuous_gMap hgc)).cast rfl heq.symm
  let e₁ : GenLoop (Fin (m + 1)) Y₁ y := GenLoop.const
  let e₂ : GenLoop (Fin (m + 1)) Y₂ (g y) := GenLoop.const
  have hmulR1 : ∀ b : GenLoop (Fin (m + 1)) Y₁ y,
      Continuous (fun a : GenLoop (Fin (m + 1)) Y₁ y => gMul a b) :=
    fun b => continuous_gMul.comp (continuous_id.prodMk continuous_const)
  have hmulR : ∀ b : GenLoop (Fin (m + 1)) Y₂ (g y),
      Continuous (fun a : GenLoop (Fin (m + 1)) Y₂ (g y) => gMul a b) :=
    fun b => continuous_gMul.comp (continuous_id.prodMk continuous_const)
  let rinv₂ : Path (gMul m₀ (gInv m₀)) e₂ := gRinvPath m₀
  have hmulInv : Continuous (fun a : GenLoop (Fin (m + 1)) Y₂ (g y) => gMul a (gInv m₀)) :=
    hmulR (gInv m₀)
  let γm : Path (gMul m₀ (gInv m₀)) (gMul m₀ (gInv m₀)) := γ.map hmulInv
  let ξ : Path e₂ e₂ := rinv₂.symm.trans (γm.trans rinv₂)
  obtain ⟨qω, hqω⟩ := hsurj ⟦genLoopOfConstLoop ξ⟧
  obtain ⟨ω, rfl⟩ := Quotient.exists_rep qω
  have hωh : GenLoop.Homotopic (gMap hgc ω) (genLoopOfConstLoop ξ) := Quotient.exact hqω
  let ω₁ : Path e₁ e₁ := constLoopOfGenLoop ω
  have hω_map : ω₁.map (continuous_gMap hgc) = constLoopOfGenLoop (gMap hgc ω) := by
    ext t x; rfl
  have hω_htp : Path.Homotopic (ω₁.map (continuous_gMap hgc)) ξ := by
    rw [hω_map]; exact constLoop_genLoop_homotopic hωh
  let rinv₁ : Path (gMul ℓ₀ (gInv ℓ₀)) e₁ := gRinvPath ℓ₀
  let c₁₀ : Path (gMul (gMul ℓ₀ (gInv ℓ₀)) ℓ₀) ℓ₀ :=
    ⟨⟨fun s => gCancelMap ℓ₀ (ℓ₀, s), (gCancelMap ℓ₀).continuous.comp ((continuous_const.prodMk continuous_id))⟩,
     gCancelMap_zero ℓ₀ ℓ₀, gCancelMap_one ℓ₀ ℓ₀⟩
  let σ₁ : Path (gMul e₁ ℓ₀) ℓ₀ := (rinv₁.symm.map (hmulR1 ℓ₀)).trans c₁₀
  let K₁ : Path ℓ₀ ℓ₁ :=
    (σ₁.symm.trans (((ω₁.symm.map (hmulR1 ℓ₀)).trans σ₁))).trans K₀
  refine ⟨K₁, ?_⟩
  let c₂₀ : Path (gMul (gMul m₀ (gInv m₀)) m₀) m₀ :=
    ⟨⟨fun s => gCancelMap m₀ (m₀, s), (gCancelMap m₀).continuous.comp ((continuous_const.prodMk continuous_id))⟩,
     gCancelMap_zero m₀ m₀, gCancelMap_one m₀ m₀⟩
  let σ₂ : Path (gMul e₂ m₀) m₀ := (rinv₂.symm.map (hmulR m₀)).trans c₂₀
  have hσ_map : ∀ t : I, gMap hgc (σ₁ t) = σ₂ t := fun t => by
    dsimp only [σ₁, σ₂]; rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · change gMap hgc (gMul (gRinvPath ℓ₀ (unitInterval.symm _)) ℓ₀) =
        gMul (gRinvPath m₀ (unitInterval.symm _)) m₀
      rw [gMap_mul, gRinvPath_map]
    · exact gCancelMap_map hgc ℓ₀ ℓ₀ _
  -- Show `σ₂.symm.trans ((ξ.map (hmulR m₀)).trans σ₂)` is homotopic to `γ`.
  have hnat : Path.Homotopic
      (c₂₀.symm.trans ((γm.map (hmulR m₀)).trans c₂₀)) γ :=
    path_homotopic_conj_nat γ ((hmulR m₀).comp hmulInv)
      (gCancelMap m₀).continuous (gCancelMap_zero m₀) (gCancelMap_one m₀)
  let ρ : Path (gMul (gMul m₀ (gInv m₀)) m₀) (gMul e₂ m₀) := rinv₂.map (hmulR m₀)
  let μ : Path (gMul (gMul m₀ (gInv m₀)) m₀) (gMul (gMul m₀ (gInv m₀)) m₀) := γm.map (hmulR m₀)
  have hmap_trans : ∀ {a b d : GenLoop (Fin (m + 1)) Y₂ (g y)}
      (p : Path a b) (q : Path b d),
      (p.trans q).map (hmulR m₀) = (p.map (hmulR m₀)).trans (q.map (hmulR m₀)) :=
    fun p q => by ext t; simp [Path.trans_apply]
  have hmap_symm : ∀ {a b : GenLoop (Fin (m + 1)) Y₂ (g y)} (p : Path a b),
      p.symm.map (hmulR m₀) = (p.map (hmulR m₀)).symm := fun p => by ext t; rfl
  have hξm : Path.Homotopic (ξ.symm.map (hmulR m₀)) (ρ.symm.trans (μ.symm.trans ρ)) := by
    have he : ξ.symm.map (hmulR m₀) = (ρ.symm.trans μ.symm).trans ρ := by
      dsimp only [ξ, ρ, μ]
      rw [Path.trans_symm, Path.trans_symm, Path.symm_symm, hmap_trans, hmap_trans, hmap_symm,
        hmap_symm]
    rw [he]; exact Path.Homotopic.trans_assoc _ _ _
  have hσ_symm_eq : σ₂.symm = c₂₀.symm.trans ρ := by
    dsimp [σ₂, ρ]; rw [Path.trans_symm, hmap_symm, Path.symm_symm]
  have hσ_eq : σ₂ = ρ.symm.trans c₂₀ := by ext t; dsimp [σ₂, ρ]
  have hcancel_ρ : ∀ {x z : GenLoop (Fin (m + 1)) Y₂ (g y)}
      (p : Path x (gMul e₂ m₀)) (q : Path x z),
      Path.Homotopic (p.trans (p.symm.trans q)) q := fun p q =>
    (Path.Homotopic.trans_assoc p p.symm q).symm.trans
      ((Path.Homotopic.hcomp (Path.Homotopic.trans_symm p) (Path.Homotopic.refl q)).trans
        (Path.Homotopic.refl_trans q))
  have hconj_symm : Path.Homotopic
      (σ₂.symm.trans ((ξ.symm.map (hmulR m₀)).trans σ₂)) γ.symm := by
    have hstep0 : Path.Homotopic
        (σ₂.symm.trans ((ξ.symm.map (hmulR m₀)).trans σ₂))
        ((c₂₀.symm.trans ρ).trans ((ρ.symm.trans (μ.symm.trans ρ)).trans (ρ.symm.trans c₂₀))) := by
      rw [hσ_symm_eq, hσ_eq]
      exact Path.Homotopic.hcomp (Path.Homotopic.refl _)
        (Path.Homotopic.hcomp hξm (Path.Homotopic.refl _))
    have h1 : Path.Homotopic
        ((c₂₀.symm.trans ρ).trans ((ρ.symm.trans (μ.symm.trans ρ)).trans (ρ.symm.trans c₂₀)))
        (c₂₀.symm.trans (μ.symm.trans c₂₀)) := by
      have ha : Path.Homotopic
          ((ρ.symm.trans (μ.symm.trans ρ)).trans (ρ.symm.trans c₂₀))
          (ρ.symm.trans (μ.symm.trans c₂₀)) :=
        (Path.Homotopic.trans_assoc _ _ _).trans
          (Path.Homotopic.hcomp (Path.Homotopic.refl _)
            ((Path.Homotopic.trans_assoc _ _ _).trans
              (Path.Homotopic.hcomp (Path.Homotopic.refl _) (hcancel_ρ ρ c₂₀))))
      exact (Path.Homotopic.hcomp (Path.Homotopic.refl _) ha).trans
        ((Path.Homotopic.trans_assoc c₂₀.symm ρ _).trans
          (Path.Homotopic.hcomp (Path.Homotopic.refl _) (hcancel_ρ ρ _)))
    have h2 : Path.Homotopic (c₂₀.symm.trans (μ.symm.trans c₂₀)) γ.symm := by
      have hsym : (c₂₀.symm.trans (μ.trans c₂₀)).symm =
          (c₂₀.symm.trans μ.symm).trans c₂₀ := by
        rw [Path.trans_symm, Path.trans_symm, Path.symm_symm]
      exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
        (by
          rw [← hsym]
          obtain ⟨Hn⟩ := hnat
          exact ⟨{ toFun := fun q => Hn (q.1, unitInterval.symm q.2)
                   continuous_toFun := Hn.continuous_toFun.comp
                     (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
                   map_zero_left := fun t => Hn.map_zero_left _
                   map_one_left := fun t => Hn.map_one_left _
                   prop' := fun r t ht => by
                     rcases Set.mem_insert_iff.1 ht with rfl | ht
                     · change Hn (r, unitInterval.symm 0) = (c₂₀.symm.trans (μ.trans c₂₀)) (unitInterval.symm 0)
                       rw [unitInterval.symm_zero]; exact Hn.prop' r 1 (Or.inr rfl)
                     · rw [Set.mem_singleton_iff.1 ht]
                       change Hn (r, unitInterval.symm 1) = (c₂₀.symm.trans (μ.trans c₂₀)) (unitInterval.symm 1)
                       rw [unitInterval.symm_one]; exact Hn.prop' r 0 (Or.inl rfl) }⟩)
    exact hstep0.trans (h1.trans h2)
  have hω_sub : Path.Homotopic ((ω₁.map (continuous_gMap hgc)).symm.map (hmulR m₀))
      (ξ.symm.map (hmulR m₀)) :=
    (by
      obtain ⟨Hw⟩ := hω_htp
      have hrev : Path.Homotopic (ω₁.map (continuous_gMap hgc)).symm ξ.symm :=
        ⟨{ toFun := fun q => Hw (q.1, unitInterval.symm q.2)
           continuous_toFun := Hw.continuous_toFun.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
           map_zero_left := fun t => Hw.map_zero_left _
           map_one_left := fun t => Hw.map_one_left _
           prop' := fun r t ht => by
             rcases Set.mem_insert_iff.1 ht with rfl | ht
             · change Hw (r, unitInterval.symm 0) = (ω₁.map (continuous_gMap hgc)) (unitInterval.symm 0)
               rw [unitInterval.symm_zero]; exact Hw.prop' r 1 (Or.inr rfl)
             · rw [Set.mem_singleton_iff.1 ht]
               change Hw (r, unitInterval.symm 1) = (ω₁.map (continuous_gMap hgc)) (unitInterval.symm 1)
               rw [unitInterval.symm_one]; exact Hw.prop' r 0 (Or.inl rfl) }⟩
      exact hrev.map ⟨_, hmulR m₀⟩)
  have hK1_eq : (K₁.map (continuous_gMap hgc)).cast rfl heq.symm =
      (σ₂.symm.trans ((((ω₁.map (continuous_gMap hgc)).symm.map (hmulR m₀)).trans σ₂))).trans γ := by
    refine Path.ext (funext fun t => ?_)
    change gMap hgc (K₁ t) =
      ((σ₂.symm.trans (((ω₁.map (continuous_gMap hgc)).symm.map (hmulR m₀)).trans σ₂)).trans γ) t
    have htr : ∀ {a b d : GenLoop (Fin (m + 1)) Y₁ y} {a' b' d' : GenLoop (Fin (m + 1)) Y₂ (g y)}
        (p : Path a b) (q : Path b d) (p' : Path a' b') (q' : Path b' d'),
        (∀ s : I, gMap hgc (p s) = p' s) → (∀ s : I, gMap hgc (q s) = q' s) →
        ∀ s : I, gMap hgc ((p.trans q) s) = (p'.trans q') s := fun p q p' q' hp hq s => by
      rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> [exact hp _; exact hq _]
    exact htr _ K₀ _ γ
      (htr σ₁.symm _ σ₂.symm _ (fun s => hσ_map (unitInterval.symm s))
        (htr _ σ₁ _ σ₂ (fun s => gMap_mul hgc (ω₁ (unitInterval.symm s)) ℓ₀) hσ_map))
      (fun _ => rfl) t
  have hcast : Path.Homotopic ((K₁.map (continuous_gMap hgc)).cast rfl heq.symm) (Path.refl m₀) := by
    rw [hK1_eq]
    refine (Path.Homotopic.hcomp
      ((Path.Homotopic.hcomp (Path.Homotopic.refl _)
        (Path.Homotopic.hcomp hω_sub (Path.Homotopic.refl _))).trans hconj_symm)
      (Path.Homotopic.refl γ)).trans (Path.Homotopic.symm_trans γ)
  exact hcast

/-! ### Collar deformation and `acyclic_serre_rlp_cube` -/

def shellRad {k : ℕ} (x : CubeI k) : ℝ := ‖(cubeToBall x).1‖

lemma continuous_shellRad (k : ℕ) : Continuous (@shellRad k) :=
  (continuous_subtype_val.comp (continuous_cubeToBall k)).norm

lemma shellRad_mem {k : ℕ} (x : CubeI k) : shellRad x ∈ Icc (0 : ℝ) 1 :=
  ⟨norm_nonneg _, mem_closedBall_zero_iff.1 (cubeToBall x).2⟩

lemma shellRad_eq_one_iff {k : ℕ} (x : CubeI k) : shellRad x = 1 ↔ x ∈ Cube.boundary (Fin k) :=
  (mem_cubeBoundary_iff_norm x).symm

def scaleCenter {k : ℕ} (c : ℝ) (x : CubeI k) : CubeI k :=
  ballToCube (c • (cubeToBall x).1)

lemma continuous_scaleCenter (k : ℕ) : Continuous (fun p : ℝ × CubeI k => scaleCenter p.1 p.2) :=
  (continuous_ballToCube k).comp
    (continuous_fst.smul (continuous_subtype_val.comp
      ((continuous_cubeToBall k).comp continuous_snd)))

@[simp] lemma scaleCenter_one {k : ℕ} (x : CubeI k) : scaleCenter 1 x = x := by
  simp [scaleCenter, one_smul, ballToCube_cubeToBall]

def centerCube (k : ℕ) : CubeI k := ballToCube 0

@[simp] lemma scaleCenter_zero {k : ℕ} (x : CubeI k) : scaleCenter 0 x = centerCube k := by
  simp [scaleCenter, centerCube]

/-- Functorial collar deformation `collarCap ref p (x, s)` (`s ∈ [0, 1]`):
at `s = 0` it is `p x`; at `s = 1` it is a `GenLoop` based at `ref (centerCube k)`; and for every
`x ∈ ∂I^k` it is `ref (scaleCenter (1 - s) x)` (independent of `p`). -/
def collarCap {Z : Type*} [TopologicalSpace Z] {k : ℕ}
    (ref p : CubeI k → Z) (x : CubeI k) (s : ℝ) : Z :=
  let sc := max 0 (min 1 s)
  let r := shellRad x
  if r ≤ 1 - sc / 2 then p (scaleCenter (1 / (1 - sc / 2)) x)
  else ref (scaleCenter ((3 - sc - 2 * r) / r) x)

lemma continuous_collarCap {Z : Type*} [TopologicalSpace Z] {k : ℕ}
    {ref p : CubeI k → Z} (href : Continuous ref) (hp : Continuous p)
    (heq : ∀ x ∈ Cube.boundary (Fin k), p x = ref x) :
    Continuous (fun q : CubeI k × ℝ => collarCap ref p q.1 q.2) := by
  let scfn : CubeI k × ℝ → ℝ := fun q => max 0 (min 1 q.2)
  have hsc : Continuous scfn :=
    continuous_const.max (continuous_const.min continuous_snd)
  have hsc_mem : ∀ q, scfn q ∈ Icc (0 : ℝ) 1 :=
    fun q => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let rfn : CubeI k × ℝ → ℝ := fun q => shellRad q.1
  have hr : Continuous rfn := (continuous_shellRad k).comp continuous_fst
  let thfn : CubeI k × ℝ → ℝ := fun q => 1 - scfn q / 2
  have hth : Continuous thfn := continuous_const.sub (hsc.div_const 2)
  have hth_ge : ∀ q, 1 / 2 ≤ thfn q := fun q => by dsimp [thfn]; linarith [(hsc_mem q).2]
  have hA : IsClosed {q : CubeI k × ℝ | rfn q ≤ thfn q} := isClosed_le hr hth
  have hB : IsClosed {q : CubeI k × ℝ | thfn q ≤ rfn q} := isClosed_le hth hr
  have hfA : ContinuousOn (fun q : CubeI k × ℝ => collarCap ref p q.1 q.2)
      {q | rfn q ≤ thfn q} :=
    (hp.comp ((continuous_scaleCenter k).comp
      ((continuous_const.div hth fun q => by linarith [hth_ge q]).prodMk
        continuous_fst))).continuousOn.congr fun q (hq : rfn q ≤ thfn q) => if_pos hq
  have hcoef : ContinuousOn (fun q : CubeI k × ℝ => (3 - scfn q - 2 * rfn q) / rfn q)
      {q | thfn q ≤ rfn q} :=
    ((continuousOn_const.sub hsc.continuousOn).sub
      (continuousOn_const.mul hr.continuousOn)).div hr.continuousOn
      fun q (hq : thfn q ≤ rfn q) => by linarith [hth_ge q]
  have hfB : ContinuousOn (fun q : CubeI k × ℝ => collarCap ref p q.1 q.2)
      {q | thfn q ≤ rfn q} :=
    (href.comp_continuousOn ((continuous_scaleCenter k).comp_continuousOn
      (hcoef.prodMk continuous_fst.continuousOn))).congr
      fun q (hq : thfn q ≤ rfn q) => by
        dsimp only [collarCap]
        change (if rfn q ≤ thfn q then _ else _) = _
        by_cases hle : rfn q ≤ thfn q
        · have hreq : rfn q = thfn q := le_antisymm hle hq
          have hpos : 0 < thfn q := by linarith [hth_ge q]
          rw [if_pos hle]
          have hnum : 3 - scfn q - 2 * rfn q = 1 := by
            rw [hreq]; dsimp [thfn]; ring
          change p (scaleCenter (1 / thfn q) q.1) = ref (scaleCenter ((3 - scfn q - 2 * rfn q) / rfn q) q.1)
          rw [hnum, hreq]
          apply heq; rw [← shellRad_eq_one_iff]
          have hn : ‖(1 / thfn q) • (cubeToBall q.1).1‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            change (1 / thfn q) * rfn q = 1; rw [hreq]; field_simp
          dsimp [shellRad, scaleCenter]
          rw [cubeToBall_ballToCube (mem_closedBall_zero_iff.2 hn.le), hn]
        · exact if_neg hle
  exact continuous_of_closed_cover hA hB (fun q _ => le_total (rfn q) (thfn q)) hfA hfB

lemma collarCap_zero {Z : Type*} [TopologicalSpace Z] {k : ℕ}
    (ref p : CubeI k → Z) (x : CubeI k) : collarCap ref p x 0 = p x := by
  dsimp only [collarCap]
  change (if shellRad x ≤ 1 - max (0 : ℝ) (min 1 0) / 2 then _ else _) = p x
  have hsc : 1 - max (0 : ℝ) (min 1 0) / 2 = 1 := by norm_num
  rw [hsc, if_pos (shellRad_mem x).2, div_one, scaleCenter_one]

lemma collarCap_bdry {Z : Type*} [TopologicalSpace Z] {k : ℕ}
    {ref p : CubeI k → Z} (heq : ∀ x ∈ Cube.boundary (Fin k), p x = ref x)
    {x : CubeI k} (hx : x ∈ Cube.boundary (Fin k)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    collarCap ref p x s = ref (scaleCenter (1 - s) x) := by
  dsimp only [collarCap]
  have hsc : max (0 : ℝ) (min 1 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
  have hr : shellRad x = 1 := (shellRad_eq_one_iff x).2 hx
  rw [hsc, hr]
  by_cases hle : (1 : ℝ) ≤ 1 - s / 2
  · have hs0 : s = 0 := by linarith [hs.1]
    rw [if_pos hle, hs0]; norm_num; exact heq x hx
  · rw [if_neg hle]; congr 2; ring

lemma collarCap_comp {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂] {k : ℕ}
    (g : Y₁ → Y₂) (ref p : CubeI k → Y₁) (x : CubeI k) (s : ℝ) :
    g (collarCap ref p x s) = collarCap (g ∘ ref) (g ∘ p) x s := by
  dsimp only [collarCap]; split_ifs <;> rfl

def mkCollarLoop {Z : Type*} [TopologicalSpace Z] {k : ℕ}
    {ref p : CubeI k → Z} (href : Continuous ref) (hp : Continuous p)
    (heq : ∀ x ∈ Cube.boundary (Fin k), p x = ref x) :
    GenLoop (Fin k) Z (ref (centerCube k)) :=
  ⟨⟨fun x => collarCap ref p x 1,
    (continuous_collarCap href hp heq).comp (continuous_id.prodMk continuous_const)⟩,
   fun x hx => by
    change collarCap ref p x 1 = ref (centerCube k)
    rw [collarCap_bdry heq hx ⟨zero_le_one, le_rfl⟩, sub_self, scaleCenter_zero]⟩

/-- Every acyclic Serre fibration has the right lifting property against `∂I^n ↪ I^n` for all
`n : ℕ`. -/
lemma acyclic_serre_rlp_cube {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {g : Y₁ → Y₂}
    (hg : IsSerreFibration g) (hw : IsWeakHomotopyEquivalence g) (n : ℕ)
    (α : CubeI n → Y₁) (β : CubeI n → Y₂)
    (hα : ContinuousOn α (Cube.boundary (Fin n))) (hβ : Continuous β)
    (hcomm : ∀ x ∈ Cube.boundary (Fin n), g (α x) = β x) :
    ∃ f : CubeI n → Y₁,
      Continuous f ∧ (∀ x ∈ Cube.boundary (Fin n), f x = α x) ∧ ∀ x, g (f x) = β x := by
  obtain ⟨hgc, hpi0, hpin⟩ := hw
  revert α β hα hβ hcomm
  cases n with
  | zero =>
    intro α β hα hβ hcomm
    have hb0 : Cube.boundary (Fin 0) = ∅ := by ext x; simp [Cube.boundary]
    obtain ⟨qy, hqy⟩ := hpi0.2 ⟦β Fin.elim0⟧
    obtain ⟨y₀, rfl⟩ := Quotient.exists_rep qy
    obtain ⟨γ⟩ := Quotient.exact hqy
    obtain ⟨H', hH', _, hHg⟩ := hg.2 0 (fun _ => y₀) (fun q => γ q.2)
      continuous_const (γ.continuous.comp continuous_snd) (fun _ => γ.source.symm)
    refine ⟨fun x => H' (x, 1), hH'.comp (continuous_id.prodMk continuous_const),
      fun x hx => by rw [hb0] at hx; exact hx.elim,
      fun x => ?_⟩
    rw [hHg, γ.target]; congr 1; exact Subsingleton.elim _ _
  | succ k =>
    cases k with
    | zero =>
      intro α β hα hβ hcomm
      -- `n = 1`
      let c0 : CubeI 1 := fun _ => 0
      let c1 : CubeI 1 := fun _ => 1
      have hc0 : c0 ∈ Cube.boundary (Fin 1) := ⟨0, Or.inl rfl⟩
      have hc1 : c1 ∈ Cube.boundary (Fin 1) := ⟨0, Or.inr rfl⟩
      have hbd1 : ∀ x : CubeI 1, x ∈ Cube.boundary (Fin 1) ↔ x = c0 ∨ x = c1 := fun x => by
        simp only [Cube.boundary, Set.mem_ofPred]
        constructor
        · rintro ⟨i, hi⟩
          rw [Subsingleton.elim i 0] at hi
          exact hi.imp (fun h => funext fun j => by rw [Subsingleton.elim j 0]; exact h)
            (fun h => funext fun j => by rw [Subsingleton.elim j 0]; exact h)
        · rintro (rfl | rfl)
          · exact hc0
          · exact hc1
      set y₀ := α c0
      set y₁ := α c1
      let bPath : Path (g y₀) (g y₁) :=
        ⟨⟨fun t => β (fun _ => t), hβ.comp (continuous_pi fun _ => continuous_id)⟩,
         (hcomm c0 hc0).symm, (hcomm c1 hc1).symm⟩
      have hq0 : (⟦y₀⟧ : ZerothHomotopy Y₁) = ⟦y₁⟧ :=
        hpi0.1 (Quotient.sound ⟨bPath⟩)
      obtain ⟨p⟩ := Quotient.exact hq0
      let gp : Path (g y₀) (g y₁) := p.map hgc
      let loop₂ : Path (g y₀) (g y₀) := gp.trans bPath.symm
      let gl₂ : GenLoop (Fin 1) Y₂ (g y₀) :=
        ⟨⟨fun x => loop₂ (x 0), loop₂.continuous.comp (continuous_apply 0)⟩,
         fun x hx => by
          rcases (hbd1 x).1 hx with rfl | rfl
          · exact loop₂.source
          · exact loop₂.target⟩
      obtain ⟨qω, hqω⟩ := (hpin 0 y₀).2 ⟦gl₂⟧
      obtain ⟨ω, rfl⟩ := Quotient.exists_rep qω
      obtain ⟨Hω⟩ := Quotient.exact hqω
      let ωPath : Path y₀ y₀ :=
        ⟨⟨fun t => ω.1 (fun _ => t), ω.1.continuous.comp (continuous_pi fun _ => continuous_id)⟩,
         ω.2 c0 hc0, ω.2 c1 hc1⟩
      have hω_htp : Path.Homotopic (ωPath.map hgc) loop₂ :=
        ⟨{ toFun := fun q => Hω (q.1, fun _ => q.2)
           continuous_toFun := Hω.continuous_toFun.comp
             (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))
           map_zero_left := fun t => Hω.map_zero_left _
           map_one_left := fun t => Hω.map_one_left _
           prop' := fun r t ht => by
             rcases Set.mem_insert_iff.1 ht with rfl | ht
             · exact Hω.prop' r c0 hc0
             · rw [Set.mem_singleton_iff.1 ht]; exact Hω.prop' r c1 hc1 }⟩
      let p₁ : Path y₀ y₁ := ωPath.symm.trans p
      have hp1_map : p₁.map hgc = (ωPath.map hgc).symm.trans gp := by
        ext t; simp [p₁, gp, Path.trans_apply]
      have hp1_htp : Path.Homotopic (p₁.map hgc) bPath := by
        rw [hp1_map]
        have hls : loop₂.symm = bPath.trans gp.symm := by
          dsimp [loop₂]; rw [Path.trans_symm, Path.symm_symm]
        have hω_rev : Path.Homotopic (ωPath.map hgc).symm loop₂.symm := by
          obtain ⟨Hw⟩ := hω_htp
          exact ⟨{
            toFun := fun q => Hw (q.1, unitInterval.symm q.2)
            continuous_toFun := Hw.continuous_toFun.comp
              (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
            map_zero_left := fun t => Hw.map_zero_left _
            map_one_left := fun t => Hw.map_one_left _
            prop' := fun r t ht => by
              rcases Set.mem_insert_iff.1 ht with rfl | ht
              · change Hw (r, unitInterval.symm 0) = (ωPath.map hgc) (unitInterval.symm 0)
                rw [unitInterval.symm_zero]; exact Hw.prop' r 1 (Or.inr rfl)
              · rw [Set.mem_singleton_iff.1 ht]
                change Hw (r, unitInterval.symm 1) = (ωPath.map hgc) (unitInterval.symm 1)
                rw [unitInterval.symm_one]; exact Hw.prop' r 0 (Or.inl rfl) }⟩
        refine (Path.Homotopic.hcomp hω_rev (Path.Homotopic.refl gp)).trans ?_
        rw [hls]
        exact (Path.Homotopic.trans_assoc _ _ _).trans
          ((Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.symm_trans gp)).trans
            (Path.Homotopic.trans_refl bPath))
      obtain ⟨Hb⟩ := hp1_htp
      let f₀ : CubeI 1 × I → Y₁ := fun q => if q.2 = 0 then p₁ (q.1 0) else α q.1
      have hf₀ : ContinuousOn f₀ {q | q.2 = 0 ∨ q.1 ∈ Cube.boundary (Fin 1)} :=
        continuousOn_cup_paste (p₁.continuous.comp (continuous_apply 0))
          (hα.comp continuousOn_fst fun q hq => hq)
          fun x hx => by
            rcases (hbd1 x).1 hx with rfl | rfl
            · exact p₁.source
            · exact p₁.target
      let H : CubeI 1 × I → Y₂ := fun q => Hb (q.2, q.1 0)
      have hH : Continuous H :=
        Hb.continuous_toFun.comp (continuous_snd.prodMk ((continuous_apply 0).comp continuous_fst))
      obtain ⟨H', hH', hH'0, hH'g⟩ := serre_lift_cup hg 1 f₀ H hf₀ hH fun q hq => by
        dsimp only [f₀, H]
        by_cases h0 : q.2 = 0
        · rw [if_pos h0, h0]; exact (Hb.map_zero_left (q.1 0)).symm
        · rw [if_neg h0]
          rcases (hbd1 q.1).1 (hq.resolve_left h0) with hq1 | hq1 <;> rw [hq1]
          · have h0b : Hb (q.2, 0) = g y₀ :=
              (Hb.prop' q.2 0 (by simp)).trans (by change g (p₁ 0) = g y₀; rw [p₁.source])
            exact h0b.symm
          · have h1b : Hb (q.2, 1) = g y₁ :=
              (Hb.prop' q.2 1 (by simp)).trans (by change g (p₁ 1) = g y₁; rw [p₁.target])
            exact h1b.symm
      refine ⟨fun x => H' (x, 1), hH'.comp (continuous_id.prodMk continuous_const),
        fun x hx => by
          change H' (x, 1) = α x
          rw [hH'0 (x, 1) (Or.inr hx)]; dsimp [f₀]; rw [if_neg one_ne_zero],
        fun x => by
          rw [hH'g]; exact (Hb.map_one_left (x 0)).trans
            (congr_arg β (funext fun i : Fin 1 => by rw [Fin.eq_zero i]))⟩
    | succ m =>
      intro α β hα hβ hcomm
      -- `n = m + 2`; write `k = m + 1 ≥ 1`.
      let k : ℕ := m + 1
      have hsnoc_cont : Continuous (fun q : CubeI k × I => (Fin.snoc q.1 q.2 : CubeI (k + 1))) :=
        continuous_pi fun j => Fin.lastCases
          (continuous_snd.congr fun q => by simp)
          (fun i => ((continuous_apply i).comp continuous_fst).congr fun q => by simp) j
      have hsnoc_bdry : ∀ (x : CubeI k) (s : I),
          (Fin.snoc x s : CubeI (k + 1)) ∈ Cube.boundary (Fin (k + 1)) ↔
            s = 0 ∨ s = 1 ∨ x ∈ Cube.boundary (Fin k) := fun x s => by
        simp only [Cube.boundary, Set.mem_ofPred]
        constructor
        · rintro ⟨j, hj⟩
          refine Fin.lastCases (fun h => ?_) (fun i h => ?_) j hj
          · rw [Fin.snoc_last] at h; exact h.imp id Or.inl
          · rw [Fin.snoc_castSucc] at h; exact Or.inr (Or.inr ⟨i, h⟩)
        · rintro (h0 | h1 | ⟨i, hi⟩)
          · exact ⟨Fin.last k, Or.inl (by simp [h0])⟩
          · exact ⟨Fin.last k, Or.inr (by simp [h1])⟩
          · exact ⟨i.castSucc, by simpa using hi⟩
      -- Step 1: lift `β ∘ snoc` from the bottom+side cup `s = 0 ∨ x ∈ ∂I^k`.
      have hcup_snoc : ∀ q : CubeI k × I,
          (q.2 = 0 ∨ q.1 ∈ Cube.boundary (Fin k)) →
            (Fin.snoc q.1 q.2 : CubeI (k + 1)) ∈ Cube.boundary (Fin (k + 1)) :=
        fun q hq => (hsnoc_bdry q.1 q.2).2 (hq.elim Or.inl (fun h => Or.inr (Or.inr h)))
      obtain ⟨L, hL, hL0, hLg⟩ := serre_lift_cup hg k
        (fun q => α (Fin.snoc q.1 q.2)) (fun q => β (Fin.snoc q.1 q.2))
        (hα.comp hsnoc_cont.continuousOn hcup_snoc)
        (hβ.comp hsnoc_cont) (fun q hq => hcomm _ (hcup_snoc q hq))
      -- Step 2: compare `p₀ x = L (x, 1)` and `p₁ x = α (Fin.snoc x 1)` on `CubeI k`.
      let p₀ : CubeI k → Y₁ := fun x => L (x, 1)
      let p₁ : CubeI k → Y₁ := fun x => α (Fin.snoc x 1)
      have hp₀ : Continuous p₀ := hL.comp (continuous_id.prodMk continuous_const)
      have hp₁ : Continuous p₁ :=
        hα.comp_continuous (hsnoc_cont.comp (continuous_id.prodMk (continuous_const (y := (1 : I)))))
          fun x => (hsnoc_bdry x 1).2 (Or.inr (Or.inl rfl))
      have hp_bdry : ∀ x ∈ Cube.boundary (Fin k), p₁ x = p₀ x := fun x hx =>
        (hL0 (x, 1) (Or.inr hx)).symm
      have hp_g : ∀ x, g (p₁ x) = g (p₀ x) := fun x =>
        (hcomm (Fin.snoc x 1) ((hsnoc_bdry x 1).2 (Or.inr (Or.inl rfl)))).trans (hLg (x, 1)).symm
      -- Step 3: collar to `ℓ₀, ℓ₁ ∈ GenLoop (Fin (m + 1)) Y₁ y₀` and apply `kill_genLoop_path`.
      let ℓ₀ := mkCollarLoop hp₀ hp₀ (fun _ _ => rfl)
      let ℓ₁ := mkCollarLoop hp₀ hp₁ hp_bdry
      have hℓ_eq : gMap hgc ℓ₁ = gMap hgc ℓ₀ := by
        ext x
        change g (collarCap p₀ p₁ x 1) = g (collarCap p₀ p₀ x 1)
        rw [collarCap_comp g, collarCap_comp g]
        have : g ∘ p₁ = g ∘ p₀ := funext hp_g
        rw [this]
      obtain ⟨K₁, ⟨Γ⟩⟩ := kill_genLoop_path hgc m (hpin m _).1 (hpin (m + 1) _).2 ℓ₀ ℓ₁ hℓ_eq
      -- Step 4: uncollar + lift in one `serre_lift_cup hg (k + 1)` call to obtain a STRICTLY
      -- fiberwise homotopy `U' : CubeI k × I → Y₁` from `p₀` to `p₁` rel `∂I^k`!
      let φfn : ℝ → ℝ := fun t => max 0 (min 1 (min (3 * t) (3 - 3 * t)))
      have hφ : Continuous φfn :=
        continuous_const.max (continuous_const.min
          ((continuous_const.mul continuous_id).min
            (continuous_const.sub (continuous_const.mul continuous_id))))
      have hφ_mem : ∀ t, φfn t ∈ Icc (0 : ℝ) 1 :=
        fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hφ_case1 : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 / 3 → φfn t = 3 * t := fun {t} h0 h1 => by
        have hmin1 : min (3 * t) (3 - 3 * t) = 3 * t := min_eq_left (by linarith)
        change max 0 (min 1 (min (3 * t) (3 - 3 * t))) = 3 * t
        rw [hmin1, min_eq_right (by linarith), max_eq_right (by linarith)]
      have hφ_case2 : ∀ {t : ℝ}, 1 / 3 ≤ t → t ≤ 2 / 3 → φfn t = 1 := fun {t} h1 h2 => by
        change max 0 (min 1 (min (3 * t) (3 - 3 * t))) = 1
        rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
      have hφ_case3 : ∀ {t : ℝ}, 2 / 3 ≤ t → t ≤ 1 → φfn t = 3 - 3 * t := fun {t} h1 h2 => by
        have hmin1 : min (3 * t) (3 - 3 * t) = 3 - 3 * t := min_eq_right (by linarith)
        change max 0 (min 1 (min (3 * t) (3 - 3 * t))) = 3 - 3 * t
        rw [hmin1, min_eq_right (by linarith), max_eq_right (by linarith)]
      let V : CubeI k × I → Y₁ := fun q =>
        let t : ℝ := (q.2 : ℝ)
        if t ≤ 1 / 3 then collarCap p₀ p₀ q.1 (3 * t)
        else if t ≤ 2 / 3 then (K₁ (realClampI (3 * t - 1))).1 q.1
        else collarCap p₀ p₁ q.1 (3 - 3 * t)
      have hV : Continuous V := by
        have ht : Continuous (fun q : CubeI k × I => (q.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        have hS1 : IsClosed {q : CubeI k × I | (q.2 : ℝ) ≤ 1 / 3} :=
          isClosed_le ht continuous_const
        have hS2 : IsClosed {q : CubeI k × I | (1 / 3 : ℝ) ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 2 / 3} :=
          (isClosed_le continuous_const ht).inter (isClosed_le ht continuous_const)
        have hS3 : IsClosed {q : CubeI k × I | (2 / 3 : ℝ) ≤ (q.2 : ℝ)} :=
          isClosed_le continuous_const ht
        have h1 : ContinuousOn V {q | (q.2 : ℝ) ≤ 1 / 3} :=
          ((continuous_collarCap hp₀ hp₀ (fun _ _ => rfl)).comp
            (continuous_fst.prodMk (continuous_const.mul ht))).continuousOn.congr
            fun q (hq : (q.2 : ℝ) ≤ 1 / 3) => if_pos hq
        have h2 : ContinuousOn V {q | (1 / 3 : ℝ) ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 2 / 3} :=
          (continuous_eval.comp
            ((continuous_subtype_val.comp (K₁.continuous.comp (continuous_realClampI.comp
              ((continuous_const.mul ht).sub continuous_const)))).prodMk
              continuous_fst)).continuousOn.congr fun q ⟨hq1, hq2⟩ => by
            dsimp only [V]
            by_cases hle : (q.2 : ℝ) ≤ 1 / 3
            · have h0 : (q.2 : ℝ) = 1 / 3 := le_antisymm hle hq1
              change (if (q.2 : ℝ) ≤ 1 / 3 then collarCap p₀ p₀ q.1 (3 * (q.2 : ℝ)) else _) =
                (K₁ (realClampI (3 * (q.2 : ℝ) - 1))).1 q.1
              rw [if_pos hle, h0, show (3 : ℝ) * (1 / 3) = 1 by norm_num, sub_self,
                realClampI_zero, K₁.source]; rfl
            · rw [if_neg hle, if_pos hq2]; rfl
        have h3 : ContinuousOn V {q | (2 / 3 : ℝ) ≤ (q.2 : ℝ)} :=
          ((continuous_collarCap hp₀ hp₁ hp_bdry).comp
            (continuous_fst.prodMk (continuous_const.sub (continuous_const.mul ht)))).continuousOn.congr
            fun q (hq : (2 / 3 : ℝ) ≤ (q.2 : ℝ)) => by
              dsimp only [V]; rw [if_neg (by linarith)]
              by_cases hle : (q.2 : ℝ) ≤ 2 / 3
              · have h0 : (q.2 : ℝ) = 2 / 3 := le_antisymm hle hq
                change (if (q.2 : ℝ) ≤ 2 / 3 then (K₁ (realClampI (3 * (q.2 : ℝ) - 1))).1 q.1 else _) =
                  collarCap p₀ p₁ q.1 (3 - 3 * (q.2 : ℝ))
                rw [if_pos hle, h0, show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num,
                  show (3 : ℝ) - 3 * (2 / 3) = 1 by norm_num, realClampI_one, K₁.target]; rfl
              · exact if_neg hle
        refine continuous_of_closed_cover hS1 (hS2.union hS3)
          (fun q _ => by
            rcases le_total (q.2 : ℝ) (1 / 3) with h | h
            · exact Or.inl h
            · rcases le_total (q.2 : ℝ) (2 / 3) with h' | h'
              · exact Or.inr (Or.inl ⟨h, h'⟩)
              · exact Or.inr (Or.inr h'))
          h1 (continuousOn_union_closed hS2 hS3 Subset.rfl h2 h3)
      -- Combined base homotopy `G : CubeI (k + 1) × I → Y₂` from `g ∘ V` to `g (p₀ x)`.
      let initK : CubeI (k + 1) → CubeI k := fun w => fun i => w i.castSucc
      have hinitK : Continuous initK := continuous_pi fun i => continuous_apply i.castSucc
      let G : CubeI (k + 1) × I → Y₂ := fun q =>
        let x := initK q.1
        let t : ℝ := (q.1 (Fin.last k) : ℝ)
        let r : ℝ := (q.2 : ℝ)
        if r ≤ 1 / 2 then
          if t ≤ 1 / 3 then g (collarCap p₀ p₀ x (3 * t))
          else if t ≤ 2 / 3 then (Γ (realClampI (2 * r), realClampI (3 * t - 1))).1 x
          else g (collarCap p₀ p₁ x (3 - 3 * t))
        else
          g (collarCap p₀ p₀ x ((2 - 2 * r) * φfn t))
      have hG : Continuous G := by
        let T := CubeI (k + 1) × I
        have hx : Continuous (fun q : T => initK q.1) := hinitK.comp continuous_fst
        have ht : Continuous (fun q : T => (q.1 (Fin.last k) : ℝ)) :=
          continuous_subtype_val.comp ((continuous_apply (Fin.last k)).comp continuous_fst)
        have hr : Continuous (fun q : T => (q.2 : ℝ)) :=
          continuous_subtype_val.comp continuous_snd
        let R1 : Set T := {q | (q.2 : ℝ) ≤ 1 / 2}
        let R2 : Set T := {q | (1 / 2 : ℝ) ≤ (q.2 : ℝ)}
        have hR1c : IsClosed R1 := isClosed_le hr continuous_const
        have hR2c : IsClosed R2 := isClosed_le continuous_const hr
        have hG1 : ContinuousOn G R1 := by
          let A1 : Set T := R1 ∩ {q | (q.1 (Fin.last k) : ℝ) ≤ 1 / 3}
          let A2 : Set T := R1 ∩ {q | (1 / 3 : ℝ) ≤ (q.1 (Fin.last k) : ℝ) ∧
            (q.1 (Fin.last k) : ℝ) ≤ 2 / 3}
          let A3 : Set T := R1 ∩ {q | (2 / 3 : ℝ) ≤ (q.1 (Fin.last k) : ℝ)}
          have h1 : ContinuousOn G A1 :=
            (hgc.comp ((continuous_collarCap hp₀ hp₀ (fun _ _ => rfl)).comp
              (hx.prodMk ((continuous_const (y := (3 : ℝ))).mul ht)))).continuousOn.congr
              fun q ⟨(hqr : (q.2 : ℝ) ≤ 1 / 2), (hqt : (q.1 (Fin.last k) : ℝ) ≤ 1 / 3)⟩ => by
                dsimp only [G]; rw [if_pos hqr, if_pos hqt]; rfl
          have h2 : ContinuousOn G A2 :=
            (continuous_eval.comp
              ((continuous_subtype_val.comp (Γ.continuous_toFun.comp
                ((continuous_realClampI.comp (continuous_const.mul hr)).prodMk
                  (continuous_realClampI.comp
                    ((continuous_const.mul ht).sub continuous_const))))).prodMk
                hx)).continuousOn.congr fun q ⟨(hqr : (q.2 : ℝ) ≤ 1 / 2),
                  (hqt1 : (1 / 3 : ℝ) ≤ (q.1 (Fin.last k) : ℝ)),
                  (hqt2 : (q.1 (Fin.last k) : ℝ) ≤ 2 / 3)⟩ => by
              dsimp only [G]; rw [if_pos hqr]
              by_cases hle : (q.1 (Fin.last k) : ℝ) ≤ 1 / 3
              · have ht0 : (q.1 (Fin.last k) : ℝ) = 1 / 3 := le_antisymm hle hqt1
                change (if (q.1 (Fin.last k) : ℝ) ≤ 1 / 3 then _ else _) =
                  (Γ (realClampI (2 * (q.2 : ℝ)), realClampI (3 * (q.1 (Fin.last k) : ℝ) - 1))).1 (initK q.1)
                rw [if_pos hle, ht0, show (3 : ℝ) * (1 / 3) = 1 by norm_num, sub_self,
                  realClampI_zero]
                have hp : Γ (realClampI (2 * (q.2 : ℝ)), 0) = gMap hgc (K₁ 0) :=
                  Γ.prop' (realClampI (2 * (q.2 : ℝ))) 0 (Or.inl rfl)
                rw [hp, K₁.source]; rfl
              · rw [if_neg hle, if_pos hqt2]; rfl
          have h3 : ContinuousOn G A3 :=
            (hgc.comp ((continuous_collarCap hp₀ hp₁ hp_bdry).comp
              (hx.prodMk (continuous_const.sub (continuous_const.mul ht))))).continuousOn.congr
              fun q ⟨(hqr : (q.2 : ℝ) ≤ 1 / 2), (hqt : (2 / 3 : ℝ) ≤ (q.1 (Fin.last k) : ℝ))⟩ => by
                dsimp only [G]; rw [if_pos hqr, if_neg (by linarith)]
                by_cases hle : (q.1 (Fin.last k) : ℝ) ≤ 2 / 3
                · have ht0 : (q.1 (Fin.last k) : ℝ) = 2 / 3 := le_antisymm hle hqt
                  change (if (q.1 (Fin.last k) : ℝ) ≤ 2 / 3 then
                    (Γ (realClampI (2 * (q.2 : ℝ)), realClampI (3 * (q.1 (Fin.last k) : ℝ) - 1))).1 (initK q.1)
                    else _) = g (collarCap p₀ p₁ (initK q.1) (3 - 3 * (q.1 (Fin.last k) : ℝ)))
                  rw [if_pos hle, ht0, show (3 : ℝ) * (2 / 3) - 1 = 1 by norm_num,
                    show (3 : ℝ) - 3 * (2 / 3) = 1 by norm_num, realClampI_one]
                  have hp : Γ (realClampI (2 * (q.2 : ℝ)), 1) = gMap hgc (K₁ 1) :=
                    Γ.prop' (realClampI (2 * (q.2 : ℝ))) 1 (Or.inr rfl)
                  rw [hp, K₁.target]; rfl
                · exact if_neg hle
          exact continuousOn_union_closed (hR1c.inter (isClosed_le ht continuous_const))
            ((hR1c.inter ((isClosed_le continuous_const ht).inter
              (isClosed_le ht continuous_const))).union
              (hR1c.inter (isClosed_le continuous_const ht)))
            (fun q hqr => by
              rcases le_total (q.1 (Fin.last k) : ℝ) (1 / 3) with h | h
              · exact Or.inl ⟨hqr, h⟩
              · rcases le_total (q.1 (Fin.last k) : ℝ) (2 / 3) with h' | h'
                · exact Or.inr (Or.inl ⟨hqr, h, h'⟩)
                · exact Or.inr (Or.inr ⟨hqr, h'⟩))
            h1 (continuousOn_union_closed
              (hR1c.inter ((isClosed_le continuous_const ht).inter
                (isClosed_le ht continuous_const)))
              (hR1c.inter (isClosed_le continuous_const ht)) Subset.rfl h2 h3)
        have hG2 : ContinuousOn G R2 :=
          (hgc.comp ((continuous_collarCap hp₀ hp₀ (fun _ _ => rfl)).comp
            (hx.prodMk ((continuous_const.sub (continuous_const.mul hr)).mul
              (hφ.comp ht))))).continuousOn.congr fun q (hqr : (1 / 2 : ℝ) ≤ (q.2 : ℝ)) => by
            dsimp only [G]
            by_cases hle : (q.2 : ℝ) ≤ 1 / 2
            · have hr0 : (q.2 : ℝ) = 1 / 2 := le_antisymm hle hqr
              have h2r : 2 - 2 * (q.2 : ℝ) = 1 := by linarith
              have hrc1 : realClampI (2 * (q.2 : ℝ)) = 1 := by rw [hr0]; norm_num
              set t : ℝ := (q.1 (Fin.last k) : ℝ)
              have ht_mem : t ∈ Icc (0 : ℝ) 1 := (q.1 (Fin.last k)).2
              change _ = g (collarCap p₀ p₀ (initK q.1) ((2 - 2 * (q.2 : ℝ)) * φfn t))
              rw [if_pos hle, h2r, one_mul]
              by_cases ht1 : t ≤ 1 / 3
              · rw [if_pos ht1, hφ_case1 ht_mem.1 ht1]
              · rw [if_neg ht1]; push Not at ht1
                by_cases ht2 : t ≤ 2 / 3
                · rw [if_pos ht2]
                  have hγ1 := congr_arg (fun l : GenLoop (Fin k) Y₂ _ => l.1 (initK q.1))
                    (Γ.map_one_left (realClampI (3 * t - 1)))
                  rw [hrc1]; refine hγ1.trans ?_
                  rw [hφ_case2 (by linarith) (by linarith)]; rfl
                · rw [if_neg ht2]; push Not at ht2
                  have : φfn t = 3 - 3 * t := hφ_case3 (by linarith) (by linarith [ht_mem.2])
                  rw [this, collarCap_comp g, collarCap_comp g,
                    show g ∘ p₁ = g ∘ p₀ from funext hp_g]
            · exact if_neg hle
        exact continuous_of_closed_cover hR1c hR2c (fun q _ => le_total (q.2 : ℝ) (1 / 2)) hG1 hG2
      let ψfn : ℝ → ℝ := fun r => if r ≤ 1 / 2 then 1 else 2 - 2 * r
      have hψ : Continuous ψfn :=
        continuous_of_closed_cover (isClosed_le continuous_id continuous_const)
          (isClosed_le continuous_const continuous_id) (fun r _ => le_total r (1 / 2))
          (continuousOn_const.congr fun r (hr : r ≤ 1 / 2) => if_pos hr)
          (((continuous_const (y := (2 : ℝ))).sub ((continuous_const (y := (2 : ℝ))).mul continuous_id)).continuousOn.congr
            fun r (hr : 1 / 2 ≤ r) => by
              dsimp [ψfn]
              by_cases hle : r ≤ 1 / 2
              · have hreq : r = 1 / 2 := le_antisymm hle hr; rw [if_pos hle, hreq]; norm_num
              · exact if_neg hle)
      let bV : CubeI (k + 1) × I → Y₁ := fun q =>
        let x := initK q.1
        let ts := q.1 (Fin.last k)
        if q.2 = 0 then V (x, ts)
        else if ts = 0 then p₀ x
        else if ts = 1 then p₁ x
        else p₀ (scaleCenter (1 - ψfn (q.2 : ℝ) * φfn (ts : ℝ)) x)
      have hV_bdry : ∀ (x : CubeI k) (ts : I), x ∈ Cube.boundary (Fin k) →
          V (x, ts) = p₀ (scaleCenter (1 - φfn (ts : ℝ)) x) := fun x ts hx => by
        have htm := ts.2
        dsimp only [V]
        by_cases h1 : (ts : ℝ) ≤ 1 / 3
        · rw [if_pos h1, collarCap_bdry (fun _ _ => rfl) hx ⟨by linarith [htm.1], by linarith⟩,
            hφ_case1 htm.1 h1]
        · rw [if_neg h1]; push Not at h1
          by_cases h2 : (ts : ℝ) ≤ 2 / 3
          · rw [if_pos h2, hφ_case2 h1.le h2, sub_self, scaleCenter_zero]
            exact (K₁ (realClampI (3 * (ts : ℝ) - 1))).2 x hx
          · rw [if_neg h2]; push Not at h2
            rw [collarCap_bdry hp_bdry hx ⟨by linarith [htm.2], by linarith⟩,
              hφ_case3 h2.le htm.2]
      have hφ0 : φfn 0 = 0 := by simp [φfn]
      have hφ1 : φfn 1 = 0 := by norm_num [φfn]
      have hbV_side : ContinuousOn bV {q | q.1 ∈ Cube.boundary (Fin (k + 1))} := by
        let T := CubeI (k + 1) × I
        let B0 : Set T := {q | q.1 (Fin.last k) = 0}
        let B1 : Set T := {q | q.1 (Fin.last k) = 1}
        let Bs : Set T := {q | initK q.1 ∈ Cube.boundary (Fin k)}
        have hB0c : IsClosed B0 :=
          isClosed_eq ((continuous_apply (Fin.last k)).comp continuous_fst) continuous_const
        have hB1c : IsClosed B1 :=
          isClosed_eq ((continuous_apply (Fin.last k)).comp continuous_fst) continuous_const
        have hBsc : IsClosed Bs :=
          (isClosed_cubeBoundary k).preimage (hinitK.comp continuous_fst)
        have hf0 : ContinuousOn bV B0 :=
          (hp₀.comp (hinitK.comp continuous_fst)).continuousOn.congr fun q (hq : q.1 (Fin.last k) = 0) => by
            dsimp only [bV]
            by_cases hr : q.2 = 0
            · rw [if_pos hr, hq]; dsimp only [V]
              rw [Set.Icc.coe_zero, if_pos (by norm_num), mul_zero]; exact collarCap_zero p₀ p₀ _
            · rw [if_neg hr, if_pos hq]; rfl
        have hf1 : ContinuousOn bV B1 :=
          (hp₁.comp (hinitK.comp continuous_fst)).continuousOn.congr fun q (hq : q.1 (Fin.last k) = 1) => by
            dsimp only [bV]
            by_cases hr : q.2 = 0
            · rw [if_pos hr, hq]; dsimp only [V]
              rw [Set.Icc.coe_one, if_neg (by norm_num), if_neg (by norm_num), mul_one, sub_self]
              exact collarCap_zero p₀ p₁ _
            · rw [if_neg hr, if_neg (by rw [hq]; exact one_ne_zero), if_pos hq]; rfl
        have hfs : ContinuousOn bV Bs :=
          (hp₀.comp ((continuous_scaleCenter k).comp
            ((continuous_const.sub ((hψ.comp (continuous_subtype_val.comp continuous_snd)).mul
              (hφ.comp (continuous_subtype_val.comp
                ((continuous_apply (Fin.last k)).comp continuous_fst))))).prodMk
              (hinitK.comp continuous_fst)))).continuousOn.congr
            fun q (hq : initK q.1 ∈ Cube.boundary (Fin k)) => by
              dsimp only [bV]
              change _ = p₀ (scaleCenter (1 - ψfn (q.2 : ℝ) * φfn (q.1 (Fin.last k) : ℝ)) (initK q.1))
              split_ifs with hr ht0 ht1
              · rw [hr, show ψfn ((0 : I) : ℝ) = 1 from if_pos (by norm_num), one_mul]
                exact hV_bdry (initK q.1) (q.1 (Fin.last k)) hq
              · rw [ht0, Set.Icc.coe_zero, hφ0, mul_zero, sub_zero, scaleCenter_one]
              · rw [ht1, Set.Icc.coe_one, hφ1, mul_zero, sub_zero, scaleCenter_one]
                exact hp_bdry _ hq
              · rfl
        refine continuousOn_union_closed hB0c (hB1c.union hBsc)
          (fun q hq => ?_) hf0 (continuousOn_union_closed hB1c hBsc Subset.rfl hf1 hfs)
        have hsn : Fin.snoc (initK q.1) (q.1 (Fin.last k)) = q.1 := Fin.snoc_init_self q.1
        have hq' : q.1 ∈ Cube.boundary (Fin (k + 1)) := hq
        rw [← hsn, hsnoc_bdry] at hq'
        exact hq'
      have hbV : ContinuousOn bV {q | q.2 = 0 ∨ q.1 ∈ Cube.boundary (Fin (k + 1))} :=
        continuousOn_union_closed (isClosed_eq continuous_snd continuous_const)
          ((isClosed_cubeBoundary (k + 1)).preimage continuous_fst) Subset.rfl
          ((hV.comp ((hinitK.comp continuous_fst).prodMk
            ((continuous_apply (Fin.last k)).comp continuous_fst))).continuousOn.congr
            fun q (hq : q.2 = 0) => if_pos hq)
          hbV_side
      obtain ⟨HV, hHV, hHV0, hHVg⟩ := serre_lift_cup hg (k + 1) bV G hbV hG fun q hq => by
        dsimp only [bV, G]
        set x := initK q.1
        set ts := q.1 (Fin.last k)
        by_cases hr0 : q.2 = 0
        · have hr0r : (q.2 : ℝ) = 0 := congr_arg Subtype.val hr0
          rw [if_pos hr0, hr0r, if_pos (by norm_num)]
          dsimp only [V]
          split_ifs with ht1 ht2
          · rfl
          · rw [mul_zero, realClampI_zero]
            exact (congr_arg (fun l : GenLoop (Fin k) Y₂ _ => l.1 x)
              (Γ.map_zero_left (realClampI (3 * (ts : ℝ) - 1)))).symm
          · rfl
        · rw [if_neg hr0]
          have hqb : ts = 0 ∨ ts = 1 ∨ x ∈ Cube.boundary (Fin k) := by
            have := hq.resolve_left hr0
            rw [← Fin.snoc_init_self q.1, hsnoc_bdry] at this
            exact this
          by_cases ht0 : ts = 0
          · have ht0r : (ts : ℝ) = 0 := congr_arg Subtype.val ht0
            rw [if_pos ht0]
            by_cases hr1 : (q.2 : ℝ) ≤ 1 / 2
            · rw [if_pos hr1]
              change g (p₀ x) = if (ts : ℝ) ≤ 1 / 3 then _ else _
              rw [ht0r, if_pos (by norm_num), mul_zero, collarCap_zero]
            · rw [if_neg hr1]
              change g (p₀ x) = g (collarCap p₀ p₀ x ((2 - 2 * (q.2 : ℝ)) * φfn (ts : ℝ)))
              rw [ht0r, hφ0, mul_zero, collarCap_zero]
          · rw [if_neg ht0]
            by_cases ht1 : ts = 1
            · have ht1r : (ts : ℝ) = 1 := congr_arg Subtype.val ht1
              rw [if_pos ht1]
              by_cases hr1 : (q.2 : ℝ) ≤ 1 / 2
              · rw [if_pos hr1]
                change g (p₁ x) = if (ts : ℝ) ≤ 1 / 3 then _ else if (ts : ℝ) ≤ 2 / 3 then _ else _
                rw [ht1r, if_neg (by norm_num), if_neg (by norm_num), mul_one, sub_self, collarCap_zero]
              · rw [if_neg hr1]
                change g (p₁ x) = g (collarCap p₀ p₀ x ((2 - 2 * (q.2 : ℝ)) * φfn (ts : ℝ)))
                rw [ht1r, hφ1, mul_zero, collarCap_zero, hp_g]
            · rw [if_neg ht1]
              have hxb : x ∈ Cube.boundary (Fin k) :=
                (hqb.resolve_left ht0).resolve_left ht1
              by_cases hr1 : (q.2 : ℝ) ≤ 1 / 2
              · rw [if_pos hr1, show ψfn (q.2 : ℝ) = 1 from if_pos hr1, one_mul]
                set t : ℝ := (ts : ℝ)
                have htm := ts.2
                by_cases h1 : t ≤ 1 / 3
                · rw [if_pos h1, collarCap_bdry (fun _ _ => rfl) hxb
                    ⟨by linarith [htm.1], by linarith⟩]
                  have : φfn t = 3 * t := hφ_case1 htm.1 h1
                  rw [this]
                · rw [if_neg h1]; push Not at h1
                  by_cases h2 : t ≤ 2 / 3
                  · rw [if_pos h2]
                    have : φfn t = 1 := hφ_case2 (by linarith) (by linarith)
                    rw [this, sub_self, scaleCenter_zero]
                    exact ((Γ _).2 x hxb).symm
                  · rw [if_neg h2]; push Not at h2
                    rw [collarCap_bdry hp_bdry hxb ⟨by linarith [htm.2], by linarith⟩]
                    have : φfn t = 3 - 3 * t := hφ_case3 h2.le htm.2
                    rw [this]
              · rw [if_neg hr1, show ψfn (q.2 : ℝ) = 2 - 2 * (q.2 : ℝ) from if_neg hr1]
                have hsm : (2 - 2 * (q.2 : ℝ)) * φfn (ts : ℝ) ∈ Icc (0 : ℝ) 1 := by
                  have h1 : 0 ≤ 2 - 2 * (q.2 : ℝ) := by linarith [q.2.2.2]
                  have h2 : 2 - 2 * (q.2 : ℝ) ≤ 1 := by linarith
                  exact ⟨mul_nonneg h1 (hφ_mem _).1,
                    mul_le_one₀ h2 (hφ_mem _).1 (hφ_mem _).2⟩
                rw [collarCap_bdry (fun _ _ => rfl) hxb hsm]
      let U' : CubeI k × I → Y₁ := fun q => HV (Fin.snoc q.1 q.2, 1)
      have hU' : Continuous U' :=
        hHV.comp ((hsnoc_cont.comp continuous_id).prodMk continuous_const)
      have hU'0 : ∀ x, U' (x, 0) = p₀ x := fun x => by
        dsimp [U']; rw [hHV0 (Fin.snoc x 0, 1) (Or.inr ((hsnoc_bdry x 0).2 (Or.inl rfl)))]
        simp [bV, initK]
      have hU'1 : ∀ x, U' (x, 1) = p₁ x := fun x => by
        dsimp [U']; rw [hHV0 (Fin.snoc x 1, 1) (Or.inr ((hsnoc_bdry x 1).2 (Or.inr (Or.inl rfl))))]
        simp [bV, initK]
      have hU'b : ∀ x ∈ Cube.boundary (Fin k), ∀ t : I, U' (x, t) = p₀ x := fun x hx t => by
        dsimp [U']
        rw [hHV0 _ (Or.inr ((hsnoc_bdry x t).2 (Or.inr (Or.inr hx))))]
        have hinit : initK (Fin.snoc x t) = x := funext fun i => Fin.snoc_castSucc _ _ _
        have hlast : (Fin.snoc x t : CubeI (k + 1)) (Fin.last k) = t := Fin.snoc_last _ _
        dsimp only [bV]; rw [if_neg one_ne_zero]; simp only [hlast, hinit]
        split_ifs with ht0 ht1
        · rfl
        · exact hp_bdry x hx
        · have : ψfn ((1 : I) : ℝ) = 0 := by dsimp [ψfn]; norm_num
          rw [this, zero_mul, sub_zero, scaleCenter_one]
      have hU'g : ∀ x t, g (U' (x, t)) = β (Fin.snoc x 1) := fun x t => by
        have hinit : initK (Fin.snoc x t) = x := funext fun i => Fin.snoc_castSucc _ _ _
        dsimp only [U']; rw [hHVg]; dsimp only [G]
        rw [if_neg (by rw [Set.Icc.coe_one]; norm_num), Set.Icc.coe_one,
          show (2 : ℝ) - 2 * 1 = 0 by norm_num, zero_mul, hinit, collarCap_zero]
        exact hLg (x, 1)
      -- Step 5: concatenate `L` with `U'` and slide boundary parameter `min 1 ((2 - r) * s)` to `s`.
      let F₀ : CubeI (k + 1) → Y₁ := fun w =>
        let x := initK w
        let s : ℝ := (w (Fin.last k) : ℝ)
        if s ≤ 1 / 2 then L (x, realClampI (2 * s))
        else U' (x, realClampI (2 * s - 1))
      have hF₀ : Continuous F₀ := by
        have hs : Continuous (fun w : CubeI (k + 1) => (w (Fin.last k) : ℝ)) :=
          continuous_subtype_val.comp (continuous_apply (Fin.last k))
        exact continuous_of_closed_cover (isClosed_le hs continuous_const)
          (isClosed_le continuous_const hs)
          (fun w _ => le_total (w (Fin.last k) : ℝ) (1 / 2))
          ((hL.comp (hinitK.prodMk (continuous_realClampI.comp
            (continuous_const.mul hs)))).continuousOn.congr
            fun w (hw : (w _ : ℝ) ≤ 1 / 2) => if_pos hw)
          ((hU'.comp (hinitK.prodMk (continuous_realClampI.comp
            ((continuous_const.mul hs).sub continuous_const)))).continuousOn.congr
            fun w (hw : (1 / 2 : ℝ) ≤ (w _ : ℝ)) => by
              dsimp only [F₀]
              by_cases hle : (w (Fin.last k) : ℝ) ≤ 1 / 2
              · have h0 : (w (Fin.last k) : ℝ) = 1 / 2 := le_antisymm hle hw
                change (if (w (Fin.last k) : ℝ) ≤ 1 / 2 then
                  L (initK w, realClampI (2 * (w (Fin.last k) : ℝ))) else _) =
                  U' (initK w, realClampI (2 * (w (Fin.last k) : ℝ) - 1))
                rw [if_pos hle, h0]; norm_num; exact (hU'0 (initK w)).symm
              · exact if_neg hle)
      let θ : I → I → I := fun s r => realClampI ((2 - (r : ℝ)) * (s : ℝ))
      have hθ : Continuous (fun p : I × I => θ p.1 p.2) :=
        continuous_realClampI.comp
          ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
            (continuous_subtype_val.comp continuous_fst))
      let wθ : CubeI (k + 1) × I → CubeI (k + 1) :=
        fun q => Fin.snoc (initK q.1) (θ (q.1 (Fin.last k)) q.2)
      have hwθ : Continuous wθ :=
        hsnoc_cont.comp ((hinitK.comp continuous_fst).prodMk
          (hθ.comp (((continuous_apply (Fin.last k)).comp continuous_fst).prodMk continuous_snd)))
      have hwθ_bdry : ∀ q : CubeI (k + 1) × I,
          q.1 ∈ Cube.boundary (Fin (k + 1)) → wθ q ∈ Cube.boundary (Fin (k + 1)) := fun q hq => by
        rw [← Fin.snoc_init_self q.1, hsnoc_bdry] at hq
        dsimp only [wθ]; rw [hsnoc_bdry]
        rcases hq with h0 | h1 | hxb
        · left; simp [θ, h0]
        · right; left; rw [h1]; dsimp [θ]; apply Subtype.ext
          rw [Set.Icc.coe_one, mul_one]
          change max (0 : ℝ) (min 1 (2 - (q.2 : ℝ))) = 1
          rw [min_eq_left (by linarith [q.2.2.2]), max_eq_right zero_le_one]
        · exact Or.inr (Or.inr hxb)
      let fFin : CubeI (k + 1) × I → Y₁ := fun q => if q.2 = 0 then F₀ q.1 else α (wθ q)
      have hfFin : ContinuousOn fFin {q | q.2 = 0 ∨ q.1 ∈ Cube.boundary (Fin (k + 1))} :=
        continuousOn_cup_paste hF₀ (hα.comp hwθ.continuousOn hwθ_bdry) fun w hw => by
          have hwb : w (Fin.last k) = 0 ∨ w (Fin.last k) = 1 ∨ initK w ∈ Cube.boundary (Fin k) := by
            rw [← Fin.snoc_init_self w, hsnoc_bdry] at hw; exact hw
          dsimp only [F₀, wθ, θ]
          rw [Set.Icc.coe_zero, sub_zero]
          rcases hwb with h0 | h1 | hxb
          · rw [h0, Set.Icc.coe_zero, if_pos (by norm_num), mul_zero, realClampI_zero]
            exact hL0 (initK w, 0) (Or.inl rfl)
          · rw [h1, Set.Icc.coe_one, if_neg (by norm_num),
              show (2 : ℝ) * 1 - 1 = 1 by norm_num, realClampI_one, hU'1]
            have : realClampI ((2 : ℝ) * 1) = 1 :=
              Subtype.ext (by change max (0 : ℝ) (min 1 (2 * 1)) = 1; norm_num)
            rw [this]
          · split_ifs with hs
            · exact hL0 (initK w, realClampI (2 * (w (Fin.last k) : ℝ))) (Or.inr hxb)
            · push Not at hs
              rw [hU'b (initK w) hxb]
              have h1 : realClampI (2 * (w (Fin.last k) : ℝ)) = 1 := Subtype.ext (by
                change max (0 : ℝ) (min 1 _) = 1
                rw [min_eq_left (by linarith), max_eq_right zero_le_one])
              rw [h1]; exact hL0 (initK w, 1) (Or.inr hxb)
      obtain ⟨HF, hHF, hHF0, hHFg⟩ := serre_lift_cup hg (k + 1) fFin (β ∘ wθ) hfFin
        (hβ.comp hwθ) fun q hq => by
          dsimp only [fFin, Function.comp_apply]
          by_cases hr0 : q.2 = 0
          · rw [if_pos hr0]; dsimp only [F₀, wθ, θ]
            rw [hr0, Set.Icc.coe_zero, sub_zero]
            split_ifs with hs
            · exact hLg _
            · push Not at hs
              have h1 : realClampI (2 * (q.1 (Fin.last k) : ℝ)) = 1 := Subtype.ext (by
                change max (0 : ℝ) (min 1 _) = 1
                rw [min_eq_left (by linarith), max_eq_right zero_le_one])
              rw [h1]; exact hU'g _ _
          · rw [if_neg hr0]; exact hcomm _ (hwθ_bdry q (hq.resolve_left hr0))
      have hwθ1 : ∀ w, wθ (w, 1) = w := fun w => by
        dsimp only [wθ, θ, Set.Icc.coe_one]
        have : realClampI ((2 - (1 : ℝ)) * (w (Fin.last k) : ℝ)) = w (Fin.last k) := by
          rw [show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
          exact Subtype.ext (realClampI_eq (w _).2.1 (w _).2.2)
        rw [this]; exact Fin.snoc_init_self w
      exact ⟨fun w => HF (w, 1), hHF.comp (continuous_id.prodMk continuous_const),
        fun w hw => by
          change HF (w, 1) = α w
          rw [hHF0 (w, 1) (Or.inr hw)]; dsimp [fFin]; rw [if_neg one_ne_zero, hwθ1],
        fun w => by rw [hHFg]; change β (wθ (w, 1)) = β w; rw [hwθ1]⟩

/-- Sphere-boundary right lifting property `S^{n-1} ↪ D^n` (for `ℓ_∞` closed unit ball). -/
lemma acyclic_serre_rlp_ball {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {g : Y₁ → Y₂}
    (hg : IsSerreFibration g) (hw : IsWeakHomotopyEquivalence g) (n : ℕ)
    (α : (Fin n → ℝ) → Y₁) (β : (Fin n → ℝ) → Y₂)
    (hα : ContinuousOn α (sphere 0 1)) (hβ : ContinuousOn β (closedBall 0 1))
    (hcomm : ∀ u ∈ sphere (0 : Fin n → ℝ) 1, g (α u) = β u) :
    ∃ f : (Fin n → ℝ) → Y₁,
      ContinuousOn f (closedBall 0 1) ∧
      (∀ u ∈ sphere (0 : Fin n → ℝ) 1, f u = α u) ∧
      ∀ u ∈ closedBall (0 : Fin n → ℝ) 1, g (f u) = β u := by
  have hcb_bd : ∀ x ∈ Cube.boundary (Fin n), (cubeToBall x).1 ∈ sphere (0 : Fin n → ℝ) 1 :=
    fun x hx => mem_sphere_zero_iff_norm.2 ((mem_cubeBoundary_iff_norm x).1 hx)
  obtain ⟨f₀, hf₀, hf₀b, hf₀g⟩ := acyclic_serre_rlp_cube hg hw n
    (fun x => α (cubeToBall x).1) (fun x => β (cubeToBall x).1)
    (hα.comp (continuous_subtype_val.comp (continuous_cubeToBall n)).continuousOn hcb_bd)
    (hβ.comp_continuous (continuous_subtype_val.comp (continuous_cubeToBall n))
      fun x => (cubeToBall x).2)
    (fun x hx => hcomm _ (hcb_bd x hx))
  refine ⟨fun u => f₀ (ballToCube u), (hf₀.comp (continuous_ballToCube n)).continuousOn,
    fun u hu => ?_, fun u hu => ?_⟩
  · have hbu : ballToCube u ∈ Cube.boundary (Fin n) :=
      (ballToCube_mem_boundary_iff (sphere_subset_closedBall hu)).2 hu
    change f₀ (ballToCube u) = α u
    rw [hf₀b _ hbu, cubeToBall_ballToCube (sphere_subset_closedBall hu)]
  · rw [hf₀g, cubeToBall_ballToCube hu]

/-! ### Cell-by-cell induction on finite Hausdorff CW complexes, global section, and contraction -/

/-- Cell-by-cell induction principle on a finite Hausdorff CW complex. -/
lemma finite_cw_induction {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [Topology.CWComplex (univ : Set Y)] [Topology.CWComplex.Finite (univ : Set Y)]
    (P : Set Y → Prop)
    (hempty : P ∅)
    (hcell : ∀ (K : Set Y) (n : ℕ) (i : Topology.RelCWComplex.cell (univ : Set Y) n),
      IsClosed K → IsCompact K →
      Topology.RelCWComplex.cellFrontier n i ⊆ K →
      Disjoint K (Topology.RelCWComplex.openCell n i) →
      P K → P (K ∪ Topology.RelCWComplex.closedCell n i)) :
    P univ := by
  classical
  have : _root_.Finite (Σ n, Topology.RelCWComplex.cell (univ : Set Y) n) :=
    RelCWComplex.finite_cells_of_finite (C := (univ : Set Y))
  let : Fintype (Σ n, Topology.RelCWComplex.cell (univ : Set Y) n) := Fintype.ofFinite _
  let N : ℕ := (Finset.univ : Finset (Σ n, Topology.RelCWComplex.cell (univ : Set Y) n)).sup (fun c => c.1 + 1)
  have hltN : ∀ (n : ℕ) (i : Topology.RelCWComplex.cell (univ : Set Y) n), n < N := fun n i => by
    have hle : n + 1 ≤ N :=
      Finset.le_sup (f := fun c : Σ m, Topology.RelCWComplex.cell (univ : Set Y) m => c.1 + 1)
        (Finset.mem_univ (⟨n, i⟩ : Σ m, Topology.RelCWComplex.cell (univ : Set Y) m))
    omega
  let sk : ℕ → Set Y := fun n => (Topology.RelCWComplex.skeletonLT (univ : Set Y) n : Set Y)
  have hsk_compact : ∀ n : ℕ, IsClosed (sk n) ∧ IsCompact (sk n) := by
    intro n
    induction n with
    | zero =>
      have h0 : sk 0 = ∅ := by
        ext y; simp [sk, Topology.CWComplex.mem_skeletonLT_iff]
      rw [h0]; exact ⟨isClosed_empty, isCompact_empty⟩
    | succ n ih =>
      have _hfin : _root_.Finite (Topology.RelCWComplex.cell (univ : Set Y) n) :=
        Finite.of_injective (fun i => (⟨n, i⟩ : Σ m, Topology.RelCWComplex.cell (univ : Set Y) m))
          fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
      have heq : sk (n + 1) = sk n ∪ ⋃ i : Topology.RelCWComplex.cell (univ : Set Y) n,
          Topology.RelCWComplex.closedCell n i := by
        ext y
        simp only [sk, mem_union, mem_iUnion]
        constructor
        · intro hy
          obtain ⟨m, hm, j, hj⟩ := Topology.CWComplex.mem_skeletonLT_iff.1 hy
          have hmn : m ≤ n := Nat.lt_succ_iff.1 (by exact_mod_cast hm)
          rcases lt_or_eq_of_le hmn with hlt | rfl
          · left; exact Topology.CWComplex.mem_skeletonLT_iff.2 ⟨m, by exact_mod_cast hlt, j, hj⟩
          · right; exact ⟨j, Topology.RelCWComplex.openCell_subset_closedCell m j hj⟩
        · rintro (hy | ⟨j, hj⟩)
          · exact Topology.RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.le_succ n) hy
          · exact Topology.RelCWComplex.closedCell_subset_skeletonLT n j hj
      have hcc : IsCompact (⋃ i : Topology.RelCWComplex.cell (univ : Set Y) n, Topology.RelCWComplex.closedCell n i) :=
        isCompact_iUnion fun i => Topology.RelCWComplex.isCompact_closedCell
      rw [heq]; exact ⟨ih.1.union hcc.isClosed, ih.2.union hcc⟩
  have hfr_sub : ∀ (n : ℕ) (i : Topology.RelCWComplex.cell (univ : Set Y) n),
      Topology.RelCWComplex.cellFrontier n i ⊆ sk n := fun n i =>
    Topology.RelCWComplex.cellFrontier_subset_skeletonLT n i
  have hPsk : ∀ n : ℕ, P (sk n) := by
    intro n
    induction n with
    | zero =>
      have h0 : sk 0 = ∅ := by ext y; simp [sk, Topology.CWComplex.mem_skeletonLT_iff]
      rwa [h0]
    | succ n ih =>
      have _hfin : _root_.Finite (Topology.RelCWComplex.cell (univ : Set Y) n) :=
        Finite.of_injective (fun i => (⟨n, i⟩ : Σ m, Topology.RelCWComplex.cell (univ : Set Y) m))
          fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
      let : Fintype (Topology.RelCWComplex.cell (univ : Set Y) n) := Fintype.ofFinite _
      have hstep : ∀ S : Finset (Topology.RelCWComplex.cell (univ : Set Y) n),
          P (sk n ∪ ⋃ j ∈ S, Topology.RelCWComplex.closedCell n j) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using ih
        | @insert i S hi ihS =>
          set K := sk n ∪ ⋃ j ∈ S, Topology.RelCWComplex.closedCell n j
          have hKc : IsCompact K := (hsk_compact n).2.union
            (S.finite_toSet.isCompact_biUnion fun j _ => Topology.RelCWComplex.isCompact_closedCell)
          have hdisj : Disjoint K (Topology.RelCWComplex.openCell n i) := by
            refine Disjoint.union_left
              (RelCWComplex.disjoint_skeletonLT_openCell (le_rfl : (n : ℕ∞) ≤ n)) ?_
            refine disjoint_iUnion₂_left.2 fun j hj => ?_
            have hne : j ≠ i := fun h => hi (h ▸ hj)
            rw [← Topology.RelCWComplex.cellFrontier_union_openCell_eq_closedCell]
            refine Disjoint.union_left
              (Disjoint.mono_left (hfr_sub n j)
                (RelCWComplex.disjoint_skeletonLT_openCell (le_rfl : (n : ℕ∞) ≤ n)))
              (RelCWComplex.disjoint_openCell_of_ne (by intro h; exact hne (eq_of_heq (Sigma.mk.inj h).2)))
          have hunion : K ∪ Topology.RelCWComplex.closedCell n i =
              sk n ∪ ⋃ j ∈ insert i S, Topology.RelCWComplex.closedCell n j := by
            ext y
            constructor
            · rintro ((hy | hy) | hi')
              · exact Or.inl hy
              · simp only [mem_iUnion] at hy
                rcases hy with ⟨j, hj, hyj⟩
                exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_insert_of_mem hj, hyj⟩)
              · exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_insert_self i S, hi'⟩)
            · rintro (hy | hy)
              · exact Or.inl (Or.inl hy)
              · simp only [mem_iUnion, Finset.mem_insert] at hy
                rcases hy with ⟨j, rfl | hj, hyj⟩
                · exact Or.inr hyj
                · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, hyj⟩))
          rw [← hunion]
          exact hcell K n i hKc.isClosed hKc (subset_union_of_subset_left (hfr_sub n i) _)
            hdisj ihS
      have heq : sk n ∪ ⋃ j ∈ (Finset.univ : Finset (Topology.RelCWComplex.cell (univ : Set Y) n)),
          Topology.RelCWComplex.closedCell n j = sk (n + 1) := by
        ext y; simp only [mem_union, mem_iUnion, Finset.mem_univ, exists_true_left]
        constructor
        · rintro (hy | ⟨j, hj⟩)
          · exact Topology.RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.le_succ n) hy
          · exact Topology.RelCWComplex.closedCell_subset_skeletonLT n j hj
        · intro hy
          obtain ⟨m, hm, j, hj⟩ := Topology.CWComplex.mem_skeletonLT_iff.1 hy
          have hmn : m ≤ n := Nat.lt_succ_iff.1 (by exact_mod_cast hm)
          rcases lt_or_eq_of_le hmn with hlt | rfl
          · left; exact Topology.CWComplex.mem_skeletonLT_iff.2 ⟨m, by exact_mod_cast hlt, j, hj⟩
          · right; exact ⟨j, Topology.RelCWComplex.openCell_subset_closedCell m j hj⟩
      have hfin := hstep Finset.univ; rwa [heq] at hfin
  have hskN : sk N = univ := by
    ext y
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hy : y ∈ (univ : Set Y) := trivial
    rw [← Topology.CWComplex.iUnion_openCell_eq_complex (C := (univ : Set Y))] at hy
    simp only [mem_iUnion] at hy
    obtain ⟨n, i, hni⟩ := hy
    exact Topology.CWComplex.mem_skeletonLT_iff.2 ⟨n, by exact_mod_cast hltN n i, i, hni⟩
  rw [← hskN]; exact hPsk N

/-- Characteristic-map gluing helper: extend a continuous map from a closed set `K` to
`K ∪ closedCell n i` using a map on `closedBall 0 1` agreeing on `sphere 0 1`. -/
lemma extend_over_closedCell {Y : Type u} {Z : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [Topology.CWComplex (univ : Set Y)]
    {K : Set Y} (hKc : IsClosed K) {n : ℕ} (i : Topology.RelCWComplex.cell (univ : Set Y) n)
    (hfr : Topology.RelCWComplex.cellFrontier n i ⊆ K)
    (hdisj : Disjoint K (Topology.RelCWComplex.openCell n i))
    {fK : Y → Z} (hfK : ContinuousOn fK K)
    {fB : (Fin n → ℝ) → Z} (hfB : ContinuousOn fB (closedBall 0 1))
    (hagree : ∀ u ∈ sphere (0 : Fin n → ℝ) 1, fB u = fK (Topology.RelCWComplex.map n i u)) :
    ∃ f' : Y → Z,
      ContinuousOn f' (K ∪ Topology.RelCWComplex.closedCell n i) ∧
      (∀ y ∈ K, f' y = fK y) ∧
      ∀ u ∈ closedBall (0 : Fin n → ℝ) 1, f' (Topology.RelCWComplex.map n i u) = fB u := by
  classical
  let φ := Topology.RelCWComplex.map n i
  have hφ_cont : ContinuousOn φ (closedBall 0 1) := Topology.RelCWComplex.continuousOn n i
  let f' : Y → Z := fun y =>
    if y ∈ K then fK y
    else if h : ∃ u ∈ ball (0 : Fin n → ℝ) 1, φ u = y then fB h.choose
    else fK y
  have hball_inj : Set.InjOn φ (ball 0 1) := (φ.injOn).mono (by
    change ball 0 1 ⊆ (Topology.RelCWComplex.map n i).source
    rw [Topology.RelCWComplex.source_eq n i])
  have hball_notK : ∀ u ∈ ball (0 : Fin n → ℝ) 1, φ u ∉ K := fun u hu hK =>
    hdisj.le_bot ⟨hK, ⟨u, hu, rfl⟩⟩
  have hf'_K : ∀ y ∈ K, f' y = fK y := fun y hy => if_pos hy
  have hf'_B : ∀ u ∈ closedBall (0 : Fin n → ℝ) 1, f' (φ u) = fB u := fun u hu => by
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hu) with h1 | hlt
    · have hs : u ∈ sphere (0 : Fin n → ℝ) 1 := mem_sphere_zero_iff_norm.2 h1
      have hK : φ u ∈ K := hfr ⟨u, hs, rfl⟩
      rw [hf'_K _ hK, hagree u hs]
    · have hb : u ∈ ball (0 : Fin n → ℝ) 1 := mem_ball_zero_iff.2 hlt
      have hex : ∃ v ∈ ball (0 : Fin n → ℝ) 1, φ v = φ u := ⟨u, hb, rfl⟩
      dsimp only [f']; rw [if_neg (hball_notK u hb), dif_pos hex]
      congr 1; exact hball_inj hex.choose_spec.1 hb hex.choose_spec.2
  -- Continuity on `closedCell n i` via compactness of `closedBall 0 1` and Hausdorff `Y`!
  have hf'_cell : ContinuousOn f' (Topology.RelCWComplex.closedCell n i) := by
    let D := closedBall (0 : Fin n → ℝ) 1
    let C := Topology.RelCWComplex.closedCell n i
    let q : D → C := fun u => ⟨φ u.1, ⟨u.1, u.2, rfl⟩⟩
    have hq_cont : Continuous q :=
      Continuous.subtype_mk (hφ_cont.comp_continuous continuous_subtype_val fun u => u.2) _
    have hq_surj : Function.Surjective q := by
      rintro ⟨y, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
    have : CompactSpace D := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have hq_quot : Topology.IsQuotientMap q :=
      hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
    rw [continuousOn_iff_continuous_domRestrict]
    refine hq_quot.continuous_iff.2 ?_
    exact (continuousOn_iff_continuous_domRestrict.1 hfB).congr
      fun u => (hf'_B u.1 u.2).symm
  exact ⟨f',
    continuousOn_union_closed hKc Topology.RelCWComplex.isClosed_closedCell Subset.rfl
      (hfK.congr fun y hy => hf'_K y hy) hf'_cell,
    hf'_K, hf'_B⟩

/-- Every acyclic Serre fibration onto a finite Hausdorff CW complex admits a continuous global
section `s : Y₂ → Y₁` with `g ∘ s = id`. -/
lemma exists_global_section {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [T2Space Y₂]
    [Topology.CWComplex (univ : Set Y₂)] [Topology.CWComplex.Finite (univ : Set Y₂)]
    {g : Y₁ → Y₂} (hg : IsSerreFibration g) (hw : IsWeakHomotopyEquivalence g) :
    ∃ s : Y₂ → Y₁, Continuous s ∧ ∀ z, g (s z) = z := by
  suffices h : ∃ s : Y₂ → Y₁, ContinuousOn s univ ∧ ∀ z ∈ (univ : Set Y₂), g (s z) = z by
    rcases h with ⟨s, hs, hsg⟩
    exact ⟨s, continuousOn_univ.1 hs, fun z => hsg z trivial⟩
  refine finite_cw_induction
    (fun K => ∃ s : Y₂ → Y₁, ContinuousOn s K ∧ ∀ z ∈ K, g (s z) = z) ?_ ?_
  · by_cases hne : Nonempty Y₁
    · obtain ⟨y₀⟩ := hne
      exact ⟨fun _ => y₀, continuousOn_empty _, fun _ h => h.elim⟩
    · have : IsEmpty Y₁ := not_nonempty_iff.1 hne
      have : IsEmpty Y₂ := ⟨fun z => by
        obtain ⟨q, _⟩ := hw.2.1.2 ⟦z⟧
        obtain ⟨y, _⟩ := Quotient.exists_rep q
        exact isEmptyElim y⟩
      exact ⟨isEmptyElim, continuousOn_empty _, fun z => isEmptyElim z⟩
  · rintro K n i hKc _ hfr hdisj ⟨s, hs, hsg⟩
    let φ := Topology.RelCWComplex.map n i
    have hφ : ContinuousOn φ (closedBall 0 1) := Topology.RelCWComplex.continuousOn n i
    have hφs : MapsTo φ (sphere 0 1) K := fun u hu => hfr ⟨u, hu, rfl⟩
    obtain ⟨fB, hfB, hfBs, hfBg⟩ := acyclic_serre_rlp_ball hg hw n
      (s ∘ φ) φ (hs.comp (hφ.mono sphere_subset_closedBall) hφs) hφ
      (fun u hu => hsg _ (hφs hu))
    obtain ⟨s', hs', hs'K, hs'B⟩ := extend_over_closedCell hKc i hfr hdisj hs hfB hfBs
    refine ⟨s', hs', fun z hz => ?_⟩
    rcases hz with hzK | ⟨u, hu, rfl⟩
    · rw [hs'K z hzK]; exact hsg z hzK
    · rw [hs'B u hu]; exact hfBg u hu

/-- Strict fiberwise contraction `K : Y₁ × I → Y₁` from `id` to `s ∘ g` with `g (K (y, t)) = g y`. -/
lemma exists_fiberwise_contraction {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [T2Space Y₁]
    [Topology.CWComplex (univ : Set Y₁)] [Topology.CWComplex.Finite (univ : Set Y₁)]
    {g : Y₁ → Y₂} (hg : IsSerreFibration g) (hw : IsWeakHomotopyEquivalence g)
    {s : Y₂ → Y₁} (hs : Continuous s) (hsg : ∀ z, g (s z) = z) :
    ∃ K : Y₁ × I → Y₁,
      Continuous K ∧
      (∀ y, K (y, 0) = y) ∧
      (∀ y, K (y, 1) = s (g y)) ∧
      ∀ y t, g (K (y, t)) = g y := by
  suffices h : ∃ K : Y₁ → C(I, Y₁),
      ContinuousOn K univ ∧
      (∀ y ∈ (univ : Set Y₁), K y 0 = y ∧ K y 1 = s (g y) ∧ ∀ t, g (K y t) = g y) by
    rcases h with ⟨K, hK, hKp⟩
    have hKc : Continuous K := continuousOn_univ.1 hK
    exact ⟨fun p => K p.1 p.2,
      continuous_eval.comp ((hKc.comp continuous_fst).prodMk continuous_snd),
      fun y => (hKp y trivial).1,
      fun y => (hKp y trivial).2.1,
      fun y t => (hKp y trivial).2.2 t⟩
  refine finite_cw_induction
    (fun A => ∃ K : Y₁ → C(I, Y₁),
      ContinuousOn K A ∧
      ∀ y ∈ A, K y 0 = y ∧ K y 1 = s (g y) ∧ ∀ t, g (K y t) = g y) ?_ ?_
  · exact ⟨fun y => ContinuousMap.const I y, continuousOn_empty _, fun _ h => h.elim⟩
  · rintro A n i hAc _ hfr hdisj ⟨K, hK, hKp⟩
    let φ := Topology.RelCWComplex.map n i
    have hφ : ContinuousOn φ (closedBall 0 1) := Topology.RelCWComplex.continuousOn n i
    have hφs : MapsTo φ (sphere 0 1) A := fun u hu => hfr ⟨u, hu, rfl⟩
    -- Build cube boundary map on `CubeI (n + 1)` via `(init, last)`.
    let initN : CubeI (n + 1) → Fin n → ℝ :=
      fun w => (cubeToBall (fun j => w j.castSucc)).1
    have hinitN : Continuous initN :=
      continuous_subtype_val.comp
        ((continuous_cubeToBall n).comp (continuous_pi fun j => continuous_apply j.castSucc))
    let α : CubeI (n + 1) → Y₁ := fun w =>
      let u := initN w
      let t := w (Fin.last n)
      if t = 0 then φ u
      else if t = 1 then s (g (φ u))
      else K (φ u) t
    have hα : ContinuousOn α (Cube.boundary (Fin (n + 1))) := by
      let B0 : Set (CubeI (n + 1)) := {w | w (Fin.last n) = 0}
      let B1 : Set (CubeI (n + 1)) := {w | w (Fin.last n) = 1}
      let Bs : Set (CubeI (n + 1)) := {w | initN w ∈ sphere (0 : Fin n → ℝ) 1}
      have hφw : Continuous (fun w : CubeI (n + 1) => φ (initN w)) :=
        hφ.comp_continuous hinitN fun w => (cubeToBall _).2
      have hf0 : ContinuousOn α B0 :=
        hφw.continuousOn.congr fun w (hw : w _ = 0) => if_pos hw
      have hf1 : ContinuousOn α B1 :=
        (hs.comp (hg.1.comp hφw)).continuousOn.congr fun w (hw : w _ = 1) => by
          dsimp only [α]; rw [hw, if_neg one_ne_zero, if_pos rfl]; rfl
      have hKw : ContinuousOn (fun w : CubeI (n + 1) => K (φ (initN w))) Bs :=
        hK.comp hφw.continuousOn (fun w (hw : initN w ∈ sphere 0 1) => hφs hw)
      have htw : ContinuousOn (fun w : CubeI (n + 1) => w (Fin.last n)) Bs :=
        Continuous.continuousOn (continuous_apply (Fin.last n))
      have hpair_s : ContinuousOn (fun w : CubeI (n + 1) => (K (φ (initN w)), w (Fin.last n))) Bs :=
        fun w hw => ContinuousWithinAt.prodMk (hKw w hw) (htw w hw)
      have hfs : ContinuousOn α Bs :=
        (continuous_eval.comp_continuousOn hpair_s).congr
          fun w (hw : initN w ∈ sphere 0 1) => by
            dsimp only [α]
            have hA : φ (initN w) ∈ A := hφs hw
            by_cases h0 : w (Fin.last n) = 0
            · rw [if_pos h0]; change _ = K (φ (initN w)) (w (Fin.last n))
              rw [h0]; exact (hKp _ hA).1.symm
            · rw [if_neg h0]
              by_cases h1 : w (Fin.last n) = 1
              · rw [if_pos h1]; change _ = K (φ (initN w)) (w (Fin.last n))
                rw [h1]; exact (hKp _ hA).2.1.symm
              · exact if_neg h1
      refine continuousOn_union_closed
        (isClosed_eq (continuous_apply (Fin.last n)) continuous_const)
        ((isClosed_eq (continuous_apply (Fin.last n)) continuous_const).union
          (isClosed_sphere.preimage hinitN))
        (fun w ⟨j, hj⟩ => ?_) hf0
        (continuousOn_union_closed
          (isClosed_eq (continuous_apply (Fin.last n)) continuous_const)
          (isClosed_sphere.preimage hinitN) Subset.rfl hf1 hfs)
      refine Fin.lastCases (fun h => h.imp id Or.inl) (fun j' h => Or.inr (Or.inr ?_)) j hj
      exact mem_sphere_zero_iff_norm.2 ((mem_cubeBoundary_iff_norm _).1 ⟨j', h⟩)
    let β : CubeI (n + 1) → Y₂ := fun w => g (φ (initN w))
    have hβ : Continuous β := hg.1.comp (hφ.comp_continuous hinitN fun w => (cubeToBall _).2)
    obtain ⟨F, hF, hFb, hFg⟩ := acyclic_serre_rlp_cube hg hw (n + 1) α β hα hβ fun w hw => by
      dsimp only [α, β]
      split_ifs with h0 h1
      · rfl
      · exact hsg _
      · have hus : initN w ∈ sphere (0 : Fin n → ℝ) 1 := by
          rcases hw with ⟨j, hj⟩
          refine Fin.lastCases (fun h => (h.elim h0 h1).elim) (fun j' h => ?_) j hj
          exact mem_sphere_zero_iff_norm.2 ((mem_cubeBoundary_iff_norm _).1 ⟨j', h⟩)
        exact (hKp _ (hφs hus)).2.2 _
    let fB : (Fin n → ℝ) → C(I, Y₁) :=
      fun u => (ContinuousMap.curry ⟨fun p : (Fin n → ℝ) × I =>
        F (Fin.snoc (ballToCube p.1) p.2),
        hF.comp (continuous_pi fun j => Fin.lastCases
          (continuous_snd.congr fun p => by simp)
          (fun j' => (((continuous_apply j').comp
            ((continuous_ballToCube n).comp continuous_fst)).congr fun p => by simp)) j)⟩) u
    have hfB : ContinuousOn fB (closedBall 0 1) := (map_continuous _).continuousOn
    have hinit_snoc : ∀ u ∈ closedBall (0 : Fin n → ℝ) 1, ∀ t : I,
        initN (Fin.snoc (ballToCube u) t) = u := fun u hu t => by
      dsimp [initN]
      have : (fun j : Fin n => (Fin.snoc (ballToCube u) t : CubeI (n + 1)) j.castSucc) =
          ballToCube u := funext fun j => Fin.snoc_castSucc _ _ j
      rw [this]; exact cubeToBall_ballToCube hu
    have hfBs : ∀ u ∈ sphere (0 : Fin n → ℝ) 1, fB u = K (φ u) := fun u hu => by
      ext t
      change F (Fin.snoc (ballToCube u) t) = K (φ u) t
      have hcb : u ∈ closedBall (0 : Fin n → ℝ) 1 := sphere_subset_closedBall hu
      obtain ⟨j', hj'⟩ := (ballToCube_mem_boundary_iff hcb).2 hu
      rw [hFb _ ⟨j'.castSucc, by simpa using hj'⟩]
      dsimp only [α]; rw [hinit_snoc u hcb t, Fin.snoc_last]
      have hA : φ u ∈ A := hφs hu
      split_ifs with h0 h1
      · rw [h0]; exact (hKp _ hA).1.symm
      · rw [h1]; exact (hKp _ hA).2.1.symm
      · rfl
    obtain ⟨K', hK', hK'A, hK'B⟩ := extend_over_closedCell hAc i hfr hdisj hK hfB hfBs
    refine ⟨K', hK', fun y hy => ?_⟩
    rcases hy with hyA | ⟨u, hu, rfl⟩
    · rw [hK'A y hyA]; exact hKp y hyA
    · rw [hK'B u hu]
      refine ⟨?_, ?_, fun t => ?_⟩
      · change F (Fin.snoc (ballToCube u) 0) = φ u
        rw [hFb _ ⟨Fin.last n, Or.inl (by simp)⟩]
        simp [α, hinit_snoc u hu 0]
      · change F (Fin.snoc (ballToCube u) 1) = s (g (φ u))
        rw [hFb _ ⟨Fin.last n, Or.inr (by simp)⟩]
        simp [α, hinit_snoc u hu 1]
      · change g (F (Fin.snoc (ballToCube u) t)) = g (φ u)
        rw [hFg]; dsimp [β]; rw [hinit_snoc u hu t]

/-! ## Section 2: Every finite Hausdorff CW complex is a compact Euclidean neighborhood retract -/

/-- A compact Euclidean neighborhood retract structure on a topological space `X`. -/
structure CompactENR (X : Type u) [TopologicalSpace X] where
  dim : ℕ
  emb : X → (Fin dim → ℝ)
  isEmbedding : Topology.IsEmbedding emb
  isCompact_range : IsCompact (range emb)
  nbhd : Set (Fin dim → ℝ)
  isOpen_nbhd : IsOpen nbhd
  range_subset : range emb ⊆ nbhd
  ret : nbhd → X
  continuous_ret : Continuous ret
  ret_emb : ∀ x : X, ret ⟨emb x, range_subset ⟨x, rfl⟩⟩ = x

/-- Clamp any vector in `Fin n → ℝ` radially onto `closedBall 0 1`. -/
def clampUnitBall {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  if ‖x‖ ≤ 1 then x else ‖x‖⁻¹ • x

lemma continuous_clampUnitBall (n : ℕ) : Continuous (@clampUnitBall n) :=
  continuous_of_closed_cover (isClosed_le continuous_norm continuous_const)
    (isClosed_le continuous_const continuous_norm) (fun x _ => le_total ‖x‖ 1)
    (continuousOn_id.congr fun x (hx : ‖x‖ ≤ 1) => if_pos hx)
    (((continuousOn_id.norm.inv₀ fun x (hx : 1 ≤ ‖x‖) => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)).smul
      continuousOn_id).congr fun x (hx : 1 ≤ ‖x‖) => by
      change (if ‖x‖ ≤ 1 then x else ‖x‖⁻¹ • x) = ‖x‖⁻¹ • x
      by_cases hle : ‖x‖ ≤ 1
      · rw [if_pos hle, le_antisymm hle hx, inv_one, one_smul]
      · exact if_neg hle)

lemma clampUnitBall_mem {n : ℕ} (x : Fin n → ℝ) :
    clampUnitBall x ∈ closedBall (0 : Fin n → ℝ) 1 := by
  dsimp only [clampUnitBall]; rw [mem_closedBall_zero_iff]
  split_ifs with h
  · exact h
  · push Not at h
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

lemma clampUnitBall_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ closedBall (0 : Fin n → ℝ) 1) :
    clampUnitBall x = x := if_pos (mem_closedBall_zero_iff.1 hx)

lemma norm_clampUnitBall {n : ℕ} (x : Fin n → ℝ) : ‖clampUnitBall x‖ = min 1 ‖x‖ := by
  dsimp only [clampUnitBall]
  split_ifs with h
  · exact (min_eq_right h).symm
  · push Not at h
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith), min_eq_left h.le]

/-- Single `0`-cell attachment preserves `CompactENR`. -/
lemma compactENR_attach_zero {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {K : Set Y} (hKc : IsClosed K) (hKcomp : IsCompact K) (E : CompactENR K)
    {y₀ : Y} (hy₀ : y₀ ∉ K) :
    Nonempty (CompactENR (K ∪ {y₀} : Set Y)) := by
  classical
  let K' : Set Y := K ∪ {y₀}
  let emb' : K' → (Fin (E.dim + 1) → ℝ) := fun x =>
    if hx : x.1 ∈ K then Fin.snoc (E.emb ⟨x.1, hx⟩) 0 else Fin.snoc 0 1
  have hK_clopen : IsClosed {x : K' | x.1 ∈ K} ∧ IsClosed {x : K' | x.1 = y₀} :=
    ⟨hKc.preimage continuous_subtype_val, isClosed_singleton.preimage continuous_subtype_val⟩
  have hemb'_cont : Continuous emb' := by
    have h1 : ContinuousOn emb' {x : K' | x.1 ∈ K} := by
      intro x (hx : x.1 ∈ K)
      have ho : {z : K' | z.1 ≠ y₀} ∈ nhds x :=
        hK_clopen.2.isOpen_compl.mem_nhds (fun h => hy₀ (h ▸ hx))
      have hmap : Continuous emb' := by
        refine continuous_iff_continuousAt.2 fun z => ?_
        by_cases hz : z.1 ∈ K
        · have hoz : IsOpen {w : K' | w.1 ≠ y₀} := hK_clopen.2.isOpen_compl
          let inc : {w : K' | w.1 ≠ y₀} → K :=
            fun w => ⟨w.1.1, w.1.2.resolve_right w.2⟩
          have hinc : Continuous inc := Continuous.subtype_mk
            (continuous_subtype_val.comp continuous_subtype_val) _
          let snoc0 : (Fin E.dim → ℝ) → (Fin (E.dim + 1) → ℝ) :=
            fun u => @Fin.snoc E.dim (fun _ => ℝ) u (0 : ℝ)
          have hsnoc0 : Continuous snoc0 := continuous_pi fun j => by
            refine Fin.lastCases ?_ (fun i => ?_) j
            · have h : (fun u : Fin E.dim → ℝ => snoc0 u (Fin.last E.dim)) = fun _ => 0 :=
                funext fun u => Fin.snoc_last _ _
              rw [h]; exact continuous_const
            · have h : (fun u : Fin E.dim → ℝ => snoc0 u i.castSucc) = fun u => u i :=
                funext fun u => Fin.snoc_castSucc _ _ _
              rw [h]; exact continuous_apply i
          have hg : Continuous (fun w : {w : K' | w.1 ≠ y₀} => snoc0 (E.emb (inc w))) :=
            hsnoc0.comp (E.isEmbedding.continuous.comp hinc)
          have hmem : z.1 ≠ y₀ := fun h => hy₀ (h ▸ hz)
          have hca : ContinuousAt (fun w : {w : K' | w.1 ≠ y₀} => emb' w.1) ⟨z, hmem⟩ :=
            (hg.congr fun w => by
              dsimp only [emb', snoc0, inc]
              rw [dif_pos (w.1.2.resolve_right w.2)]).continuousAt
          have hnh : Filter.map (Subtype.val : {w : K' | w.1 ≠ y₀} → K') (nhds ⟨z, hmem⟩) =
              nhds z := hoz.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨z, hmem⟩
          rw [ContinuousAt, ← hnh, Filter.tendsto_map'_iff]; exact hca
        · refine (continuousAt_const : ContinuousAt (fun _ : K' =>
              (@Fin.snoc E.dim (fun _ => ℝ) 0 1)) z).congr (Filter.eventually_of_mem
            (hK_clopen.1.isOpen_compl.mem_nhds hz) fun w (hw : w.1 ∉ K) => by
              dsimp only [emb']; rw [dif_neg hw])
      exact hmap.continuousAt.continuousWithinAt
    exact continuous_of_closed_cover hK_clopen.1 hK_clopen.2
      (fun x _ => x.2) h1
      (continuousOn_const.congr fun x (hx : x.1 = y₀) => dif_neg (hx.symm ▸ hy₀))
  have hemb'_inj : Function.Injective emb' := fun x₁ x₂ h => by
    dsimp only [emb'] at h
    by_cases h1 : x₁.1 ∈ K <;> by_cases h2 : x₂.1 ∈ K
    · rw [dif_pos h1, dif_pos h2] at h
      have hi : E.emb ⟨x₁.1, h1⟩ = E.emb ⟨x₂.1, h2⟩ :=
        funext fun i => by simpa using congr_fun h i.castSucc
      exact Subtype.ext (congr_arg (Subtype.val : K → Y) (E.isEmbedding.injective hi))
    · rw [dif_pos h1, dif_neg h2] at h
      have := congr_fun h (Fin.last E.dim); simp at this
    · rw [dif_neg h1, dif_pos h2] at h
      have := congr_fun h (Fin.last E.dim); simp at this
    · exact Subtype.ext ((x₁.2.resolve_left h1).trans (x₂.2.resolve_left h2).symm)
  have : CompactSpace K' := isCompact_iff_compactSpace.1 (hKcomp.union isCompact_singleton)
  have hemb' : Topology.IsEmbedding emb' := hemb'_cont.isClosedEmbedding hemb'_inj |>.isEmbedding
  let initE : (Fin (E.dim + 1) → ℝ) → (Fin E.dim → ℝ) := fun v => fun i => v i.castSucc
  have hinitE : Continuous initE := continuous_pi fun i => continuous_apply i.castSucc
  let U1 : Set (Fin (E.dim + 1) → ℝ) := {v | v (Fin.last E.dim) < 1 / 2 ∧ initE v ∈ E.nbhd}
  let U2 : Set (Fin (E.dim + 1) → ℝ) := {v | (1 / 2 : ℝ) < v (Fin.last E.dim)}
  have hU1 : IsOpen U1 :=
    (isOpen_lt (continuous_apply _) continuous_const).inter (E.isOpen_nbhd.preimage hinitE)
  have hU2 : IsOpen U2 := isOpen_lt continuous_const (continuous_apply _)
  let U' := U1 ∪ U2
  have hsub : range emb' ⊆ U' := by
    rintro _ ⟨x, rfl⟩; dsimp only [emb']
    by_cases hx : x.1 ∈ K
    · rw [dif_pos hx]; left
      refine ⟨by norm_num, ?_⟩
      have : initE (Fin.snoc (E.emb ⟨x.1, hx⟩) 0) = E.emb ⟨x.1, hx⟩ :=
        funext fun i => Fin.snoc_castSucc _ _ i
      rw [this]; exact E.range_subset ⟨⟨x.1, hx⟩, rfl⟩
    · rw [dif_neg hx]; right
      change (1 / 2 : ℝ) < Fin.snoc (α := fun _ => ℝ) (0 : Fin E.dim → ℝ) (1 : ℝ) (Fin.last E.dim)
      rw [Fin.snoc_last]; norm_num
  let ret' : U' → K' := fun v =>
    if hv : v.1 ∈ U1 then ⟨(E.ret ⟨initE v.1, hv.2⟩).1, Or.inl (E.ret _).2⟩
    else ⟨y₀, Or.inr rfl⟩
  have hret' : Continuous ret' := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    by_cases hv : v.1 ∈ U1
    · have ho : IsOpen {w : U' | w.1 ∈ U1} := hU1.preimage continuous_subtype_val
      let g1 : {w : U' | w.1 ∈ U1} → K' :=
        fun w => ⟨(E.ret ⟨initE w.1.1, w.2.2⟩).1, Or.inl (E.ret _).2⟩
      have hg1 : Continuous g1 := Continuous.subtype_mk
        (continuous_subtype_val.comp (E.continuous_ret.comp (Continuous.subtype_mk
          (hinitE.comp (continuous_subtype_val.comp continuous_subtype_val)) _))) _
      have hca : ContinuousAt (fun w : {w : U' | w.1 ∈ U1} => ret' w.1) ⟨v, hv⟩ :=
        (hg1.congr fun w => by
          dsimp only [ret', g1]; split_ifs with h
          · rfl
          · exact (h w.2).elim).continuousAt
      have hnh := ho.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨v, hv⟩
      rw [ContinuousAt, ← hnh, Filter.tendsto_map'_iff]; exact hca
    · have hv2 : v.1 ∈ U2 := v.2.resolve_left hv
      have ho : {w : U' | w.1 ∈ U2} ∈ nhds v :=
        (hU2.preimage continuous_subtype_val).mem_nhds hv2
      refine (continuousAt_const : ContinuousAt (fun _ : U' => (⟨y₀, Or.inr rfl⟩ : K')) v).congr
        (Filter.eventually_of_mem ho fun w (hw : (1 / 2 : ℝ) < w.1 (Fin.last E.dim)) => ?_)
      have hnot : w.1 ∉ U1 := fun hw1 => by linarith [hw1.1]
      dsimp only [ret']; rw [dif_neg hnot]
  refine ⟨{
    dim := E.dim + 1
    emb := emb'
    isEmbedding := hemb'
    isCompact_range := isCompact_range hemb'_cont
    nbhd := U'
    isOpen_nbhd := hU1.union hU2
    range_subset := hsub
    ret := ret'
    continuous_ret := hret'
    ret_emb := fun x => by
      dsimp only [ret', emb']
      by_cases hx : x.1 ∈ K
      · have hu1 : (if h : x.1 ∈ K then Fin.snoc (E.emb ⟨x.1, h⟩) (0 : ℝ) else Fin.snoc 0 1) ∈ U1 := by
          rw [dif_pos hx]; refine ⟨by norm_num, ?_⟩
          have : initE (Fin.snoc (E.emb ⟨x.1, hx⟩) 0) = E.emb ⟨x.1, hx⟩ :=
            funext fun i => Fin.snoc_castSucc _ _ i
          rw [this]; exact E.range_subset ⟨⟨x.1, hx⟩, rfl⟩
        rw [dif_pos hu1]; apply Subtype.ext
        have hinit : initE (if h : x.1 ∈ K then Fin.snoc (E.emb ⟨x.1, h⟩) (0 : ℝ)
            else Fin.snoc 0 1) = E.emb ⟨x.1, hx⟩ := by
          rw [dif_pos hx]; exact funext fun i => Fin.snoc_castSucc _ _ i
        have : (⟨initE _, hu1.2⟩ : E.nbhd) = ⟨E.emb ⟨x.1, hx⟩, E.range_subset ⟨_, rfl⟩⟩ :=
          Subtype.ext hinit
        rw [this, E.ret_emb]
      · have hnu1 : ¬ (if h : x.1 ∈ K then Fin.snoc (E.emb ⟨x.1, h⟩) (0 : ℝ)
            else Fin.snoc 0 1) ∈ U1 := by
          rw [dif_neg hx]; intro h; have := h.1; simp at this; linarith
        rw [dif_neg hnu1]; exact Subtype.ext (x.2.resolve_left hx).symm }⟩

/-- Positive-dimension single cell attachment (`n = m + 1`) preserves `CompactENR`. -/
lemma compactENR_attach_succ {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    [Topology.CWComplex (univ : Set Y)]
    {K : Set Y} (hKc : IsClosed K) (hKcomp : IsCompact K) (E : CompactENR K)
    (m : ℕ) (i : Topology.RelCWComplex.cell (univ : Set Y) (m + 1))
    (hfr : Topology.RelCWComplex.cellFrontier (m + 1) i ⊆ K)
    (hdisj : Disjoint K (Topology.RelCWComplex.openCell (m + 1) i)) :
    Nonempty (CompactENR (K ∪ Topology.RelCWComplex.closedCell (m + 1) i : Set Y)) := by
  classical
  let n : ℕ := m + 1
  let K' : Set Y := K ∪ Topology.RelCWComplex.closedCell n i
  let φ := Topology.RelCWComplex.map n i
  have hφ : ContinuousOn φ (closedBall 0 1) := Topology.RelCWComplex.continuousOn n i
  let P := (Fin E.dim → ℝ) × (Fin n → ℝ) × ℝ
  -- Continuous homeomorphism `P ≃ₜ (Fin (E.dim + n + 1) → ℝ)`.
  let pToFin : P → (Fin (E.dim + n + 1) → ℝ) :=
    fun p => Fin.snoc (Fin.addCases p.1 p.2.1) p.2.2
  let finToP : (Fin (E.dim + n + 1) → ℝ) → P :=
    fun v => (fun a => v (Fin.castSucc (Fin.castAdd n a)),
      fun b => v (Fin.castSucc (Fin.natAdd E.dim b)),
      v (Fin.last (E.dim + n)))
  have hpToFin : Continuous pToFin :=
    continuous_pi fun j => by
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have h : (fun p : P => pToFin p (Fin.last (E.dim + n))) = fun p => p.2.2 :=
          funext fun p => Fin.snoc_last _ _
        rw [h]; exact continuous_snd.comp continuous_snd
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) j'
        · have h : (fun p : P => pToFin p (Fin.castSucc (Fin.castAdd n a))) = fun p => p.1 a :=
            funext fun p => (Fin.snoc_castSucc _ _ (Fin.castAdd n a)).trans (Fin.addCases_left a)
          rw [h]; exact (continuous_apply a).comp continuous_fst
        · have h : (fun p : P => pToFin p (Fin.castSucc (Fin.natAdd E.dim b))) = fun p => p.2.1 b :=
            funext fun p => (Fin.snoc_castSucc _ _ (Fin.natAdd E.dim b)).trans (Fin.addCases_right b)
          rw [h]; exact (continuous_apply b).comp (continuous_fst.comp continuous_snd)
  have hfinToP : Continuous finToP :=
    (continuous_pi fun a => continuous_apply _).prodMk
      ((continuous_pi fun b => continuous_apply _).prodMk (continuous_apply _))
  have hfin_left : ∀ p, finToP (pToFin p) = p := fun ⟨v, w, t⟩ =>
    Prod.ext (by dsimp [finToP, pToFin]; exact funext fun a => (Fin.snoc_castSucc _ _ (Fin.castAdd n a)).trans (Fin.addCases_left a))
      (Prod.ext (by dsimp [finToP, pToFin]; exact funext fun b => (Fin.snoc_castSucc _ _ (Fin.natAdd E.dim b)).trans (Fin.addCases_right b))
        (by dsimp [finToP, pToFin]; exact Fin.snoc_last _ _))
  have hfin_right : ∀ v, pToFin (finToP v) = v := fun v => funext fun j => by
    refine Fin.lastCases (Fin.snoc_last _ _) (fun j' => ?_) j
    refine Fin.addCases
      (fun a => (Fin.snoc_castSucc _ _ (Fin.castAdd n a)).trans (Fin.addCases_left a))
      (fun b => (Fin.snoc_castSucc _ _ (Fin.natAdd E.dim b)).trans (Fin.addCases_right b)) j'
  -- Attaching map `fS : Fin n → ℝ → Fin E.dim → ℝ` on rays and its radial cone `Fcone`.
  have hnorm_unit : ∀ w : Fin n → ℝ, w ≠ 0 → ‖w‖⁻¹ • w ∈ sphere (0 : Fin n → ℝ) 1 :=
    fun w hw => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  have hφ_fr : ∀ {u : Fin n → ℝ}, u ∈ sphere (0 : Fin n → ℝ) 1 → φ u ∈ K :=
    fun {u} hu => hfr (mem_image_of_mem φ hu)
  let fS : (Fin n → ℝ) → (Fin E.dim → ℝ) := fun w =>
    if hw : w = 0 then 0 else E.emb ⟨φ (‖w‖⁻¹ • w), hφ_fr (hnorm_unit w hw)⟩
  have hfS_cont : ContinuousOn fS {w : Fin n → ℝ | w ≠ 0} := by
    have hunit : ContinuousOn (fun w : Fin n → ℝ => ‖w‖⁻¹ • w) {w | w ≠ 0} :=
      (continuousOn_id.norm.inv₀ fun w (hw : w ≠ 0) => norm_ne_zero_iff.2 hw).smul continuousOn_id
    have hφu : ContinuousOn (fun w : Fin n → ℝ => φ (‖w‖⁻¹ • w)) {w | w ≠ 0} :=
      (hφ.mono sphere_subset_closedBall).comp hunit fun w (hw : w ≠ 0) => hnorm_unit w hw
    rw [continuousOn_iff_continuous_domRestrict]
    exact (E.isEmbedding.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 hφu).subtype_mk
      fun w => hφ_fr (hnorm_unit w.1 w.2))).congr fun w => by simp [fS]; exact fun h => (w.2 h).elim
  -- Uniform bound `‖fS w‖ ≤ M` from compactness of `range E.emb`.
  obtain ⟨M, hM⟩ := E.isCompact_range.isBounded.exists_pos_norm_le
  have hfS_bound : ∀ w, ‖fS w‖ ≤ M := fun w => by
    dsimp only [fS]
    split_ifs with hw
    · rw [norm_zero]; exact hM.1.le
    · exact hM.2 _ ⟨_, rfl⟩
  let Fcone : (Fin n → ℝ) → (Fin E.dim → ℝ) := fun u => ‖u‖ • fS u
  have hFcone : Continuous Fcone := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    by_cases hu : u = 0
    · subst hu
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / M, div_pos hε hM.1, fun w hw => ?_⟩
      rw [dist_zero_right] at hw
      have : Fcone 0 = 0 := by simp [Fcone]
      rw [this, dist_zero_right, norm_smul, Real.norm_of_nonneg (norm_nonneg w)]
      calc ‖w‖ * ‖fS w‖ ≤ ‖w‖ * M := mul_le_mul_of_nonneg_left (hfS_bound w) (norm_nonneg w)
        _ < (ε / M) * M := mul_lt_mul_of_pos_right hw hM.1
        _ = ε := div_mul_cancel₀ ε hM.1.ne'
    · exact (continuous_norm.continuousAt.smul
        (hfS_cont.continuousAt (isOpen_ne.mem_nhds hu)))
  have hFcone_sphere : ∀ u, ∀ hu : u ∈ sphere (0 : Fin n → ℝ) 1,
      Fcone u = E.emb ⟨φ u, hfr ⟨u, hu, rfl⟩⟩ := fun u hu => by
    have hnu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hnu; norm_num at hnu
    have h1u : ‖u‖⁻¹ • u = u := by rw [hnu, inv_one, one_smul]
    dsimp only [Fcone]; rw [hnu, one_smul]; dsimp only [fS]; rw [dif_neg hu0]
    exact congr_arg E.emb (Subtype.ext (congr_arg φ h1u))
  -- Build embedding `embP : K' → P`.
  obtain ⟨embRaw, hembRaw, hembK, hembB⟩ := extend_over_closedCell hKc i hfr hdisj
    (fK := fun y => if hy : y ∈ K then (E.emb ⟨y, hy⟩, (0 : Fin n → ℝ), (0 : ℝ)) else (0, 0, 0))
    (by
      have h1 : Continuous (fun k : K => (E.emb k, (0 : Fin n → ℝ), (0 : ℝ))) :=
        E.isEmbedding.continuous.prodMk continuous_const
      rw [continuousOn_iff_continuous_domRestrict]
      exact h1.congr fun k => by simp [k.2])
    (fB := fun u => (Fcone u, (1 - ‖u‖) • u, 1 - ‖u‖))
    (hFcone.prodMk (((continuous_const.sub continuous_norm).smul continuous_id).prodMk
      (continuous_const.sub continuous_norm))).continuousOn
    (fun u hu => by
      have hnu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      rw [hFcone_sphere u hu, dif_pos (hfr ⟨u, hu, rfl⟩), hnu, sub_self, zero_smul])
  let embP : K' → P := K'.domRestrict embRaw
  have hembP_cont : Continuous embP := continuousOn_iff_continuous_domRestrict.1 hembRaw
  have hball_inj : Set.InjOn φ (ball 0 1) := φ.injOn.mono (by
    change ball 0 1 ⊆ (Topology.RelCWComplex.map n i).source
    rw [Topology.RelCWComplex.source_eq n i])
  have hembP_inj : Function.Injective embP := by
    have hform : ∀ x : K', (∃ hx : x.1 ∈ K, embP x = (E.emb ⟨x.1, hx⟩, 0, 0)) ∨
        ∃ u ∈ ball (0 : Fin n → ℝ) 1, x.1 = φ u ∧ embP x = (Fcone u, (1 - ‖u‖) • u, 1 - ‖u‖) := by
      intro x
      rcases x.2 with hxK | ⟨u, hu, hxu⟩
      · left; exact ⟨hxK, (hembK x.1 hxK).trans (dif_pos hxK)⟩
      · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hu) with h1 | hlt
        · have hs : u ∈ sphere (0 : Fin n → ℝ) 1 := mem_sphere_zero_iff_norm.2 h1
          have hxK : x.1 ∈ K := hxu ▸ hfr ⟨u, hs, rfl⟩
          left; exact ⟨hxK, (hembK x.1 hxK).trans (dif_pos hxK)⟩
        · right; exact ⟨u, mem_ball_zero_iff.2 hlt, hxu.symm, (congr_arg embRaw hxu.symm).trans (hembB u hu)⟩
    intro x₁ x₂ heq
    rcases hform x₁ with ⟨h1, e1⟩ | ⟨u₁, hu₁, x1e, e1⟩ <;>
      rcases hform x₂ with ⟨h2, e2⟩ | ⟨u₂, hu₂, x2e, e2⟩
    · rw [e1, e2] at heq
      exact Subtype.ext (congr_arg (Subtype.val : K → Y)
        (E.isEmbedding.injective (congr_arg Prod.fst heq)))
    · rw [e1, e2] at heq
      have ht : (0 : ℝ) = 1 - ‖u₂‖ := congr_arg (fun p : P => p.2.2) heq
      linarith [mem_ball_zero_iff.1 hu₂]
    · rw [e1, e2] at heq
      have ht : 1 - ‖u₁‖ = (0 : ℝ) := congr_arg (fun p : P => p.2.2) heq
      linarith [mem_ball_zero_iff.1 hu₁]
    · rw [e1, e2] at heq
      have ht : 1 - ‖u₁‖ = 1 - ‖u₂‖ := congr_arg (fun p : P => p.2.2) heq
      have hw : (1 - ‖u₁‖) • u₁ = (1 - ‖u₂‖) • u₂ := congr_arg (fun p : P => p.2.1) heq
      have hpos : 0 < 1 - ‖u₁‖ := by linarith [mem_ball_zero_iff.1 hu₁]
      rw [← ht] at hw
      have hu : u₁ = u₂ := smul_right_injective _ hpos.ne' hw
      exact Subtype.ext (x1e.trans (hu ▸ x2e.symm))
  have hK'comp : IsCompact K' := hKcomp.union Topology.RelCWComplex.isCompact_closedCell
  have : CompactSpace K' := isCompact_iff_compactSpace.1 hK'comp
  have hembP : Topology.IsEmbedding embP := (hembP_cont.isClosedEmbedding hembP_inj).isEmbedding
  -- Uniform safety margin `4 * η` around `E₀ = range E.emb` inside `E.nbhd`.
  let E₀ : Set (Fin E.dim → ℝ) := range E.emb
  have hu0 : (fun _ : Fin n => (1 : ℝ)) ∈ sphere (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, pi_norm_const]; norm_num
  have hE₀_ne : E₀.Nonempty := ⟨E.emb ⟨φ _, hfr ⟨_, hu0, rfl⟩⟩, _, rfl⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ v₀ ∈ E₀, closedBall v₀ ε₀ ⊆ E.nbhd := by
    have : ∃ ε₀ > 0, thickening ε₀ E₀ ⊆ E.nbhd :=
      E.isCompact_range.exists_thickening_subset_open E.isOpen_nbhd E.range_subset
    obtain ⟨ε₁, hε₁, hsub₁⟩ := this
    refine ⟨ε₁ / 2, half_pos hε₁, fun v₀ hv₀ v hv => hsub₁ ?_⟩
    rw [mem_thickening_iff]
    exact ⟨v₀, hv₀, lt_of_le_of_lt (mem_closedBall.1 hv) (half_lt_self hε₁)⟩
  set η : ℝ := ε₀ / 4
  have hη_pos : 0 < η := by positivity
  let V₀ : Set (Fin E.dim → ℝ) := ⋃ v₀ ∈ E₀, ball v₀ η
  have hV₀_open : IsOpen V₀ := isOpen_biUnion fun _ _ => isOpen_ball
  have hE₀_V₀ : E₀ ⊆ V₀ := fun v₀ hv₀ => mem_biUnion hv₀ (mem_ball_self hη_pos)
  have hV₀_seg : ∀ v ∈ V₀, ∀ x : Fin E.dim → ℝ, ‖x - v‖ ≤ 2 * η → x ∈ E.nbhd := by
    intro v hv x hx
    simp only [V₀, mem_iUnion] at hv
    obtain ⟨v₀, hv₀, hvv₀⟩ := hv
    refine hε₀_sub v₀ hv₀ (mem_closedBall.2 ?_)
    rw [mem_ball, dist_eq_norm] at hvv₀; rw [dist_eq_norm]
    calc ‖x - v₀‖ = ‖(x - v) + (v - v₀)‖ := by congr 1; abel
      _ ≤ ‖x - v‖ + ‖v - v₀‖ := norm_add_le _ _
      _ ≤ 2 * η + η := by linarith
      _ ≤ ε₀ := by dsimp [η]; linarith
  -- Choose `t₁ ∈ (0, 1/4]` with `2 * t₁ * (M + 1) < η`.
  set t₁ : ℝ := min (1 / 4) (η / (3 * (M + 1)))
  have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (div_pos hη_pos (by linarith [hM.1]))
  have ht₁_le : t₁ ≤ 1 / 4 := min_le_left _ _
  have ht₁_M : 2 * t₁ * (M + 1) < η := by
    have h1 : t₁ ≤ η / (3 * (M + 1)) := min_le_right _ _
    have h2 : 3 * (M + 1) > 0 := by linarith [hM.1]
    have h3 : t₁ * (3 * (M + 1)) ≤ η := (le_div_iff₀ h2).1 h1
    nlinarith [hM.1]
  -- Helper scales `δfn t = (1/4) * min 1 √(t / t₁)` and `ηfn t = min 1 √(t / t₁) * η`.
  let sfn : ℝ → ℝ := fun t => min 1 (Real.sqrt (t / t₁))
  have hsfn : Continuous sfn :=
    continuous_const.min (Real.continuous_sqrt.comp (continuous_id.div_const t₁))
  have hsfn_pos : ∀ {t : ℝ}, 0 < t → 0 < sfn t :=
    fun ht => lt_min zero_lt_one (Real.sqrt_pos.2 (div_pos ht ht₁_pos))
  have hsfn_le : ∀ t : ℝ, sfn t ≤ 1 := fun t => min_le_left _ _
  let δfn : ℝ → ℝ := fun t => (1 / 4) * sfn t
  let ηfn : ℝ → ℝ := fun t => sfn t * η
  -- Positive-`t` retraction `ρPos p = φ (clampUnitBall (t⁻¹ • w))`.
  let φK' : (Fin n → ℝ) → K' := fun x =>
    ⟨φ (clampUnitBall x), Or.inr ⟨clampUnitBall x, clampUnitBall_mem x, rfl⟩⟩
  have hφK' : Continuous φK' := Continuous.subtype_mk
    (hφ.comp_continuous (continuous_clampUnitBall n) clampUnitBall_mem) _
  let retV : (Fin E.dim → ℝ) → K' := fun v =>
    if hv : v ∈ E.nbhd then ⟨(E.ret ⟨v, hv⟩).1, Or.inl (E.ret ⟨v, hv⟩).2⟩
    else ⟨φ (fun _ => 1), Or.inl (hfr ⟨_, hu0, rfl⟩)⟩
  have hretV : ContinuousOn retV E.nbhd := by
    intro v hv
    have hg : Continuous (fun u : E.nbhd =>
        (⟨(E.ret u).1, Or.inl (E.ret u).2⟩ : K')) :=
      Continuous.subtype_mk (continuous_subtype_val.comp E.continuous_ret) _
    have hrestrict : Continuous (E.nbhd.domRestrict retV) :=
      hg.congr fun u => by simp [retV, u.2]
    exact (continuousOn_iff_continuous_domRestrict.2 hrestrict) v hv
  -- Transition parameter `μfn p ∈ [0, 2]` and lower retraction `R₁ : P → K'`.
  let clamp2 : ℝ → ℝ := fun r => max 0 (min 2 r)
  have hclamp2 : Continuous clamp2 := continuous_const.max (continuous_const.min continuous_id)
  let μw : P → ℝ := fun p =>
    let t := p.2.2
    clamp2 ((1 - δfn t - ‖p.2.1‖ / (t * (1 - t))) / δfn t)
  let μd : P → ℝ := fun p =>
    clamp2 (2 * ‖fS p.2.1 - p.1‖ / ηfn p.2.2 - 2)
  let μfn : P → ℝ := fun p => max (μw p) (μd p)
  let R₁ : P → K' := fun p =>
    let v := p.1; let w := p.2.1; let t := p.2.2
    if t ≤ 0 then retV v
    else
      let μ := μfn p
      if μ ≤ 1 then
        let u := clampUnitBall (t⁻¹ • w)
        if w = 0 then retV v
        else φK' (((1 - μ) * ‖u‖ + μ) • (‖w‖⁻¹ • w))
      else if μ < 2 then
        retV ((2 - μ) • fS w + (μ - 1) • v)
      else retV v
  -- Continuity of `R₁` on `W₁ = {p : p.1 ∈ V₀ ∧ p.2.2 < t₁}`!
  let W₁ : Set P := {p | p.1 ∈ V₀ ∧ p.2.2 < t₁}
  have hW₁_open : IsOpen W₁ :=
    (hV₀_open.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
  have hμw_lt2_w : ∀ p : P, 0 < p.2.2 → p.2.2 < 1 → μw p < 2 →
      (1 - 3 * δfn p.2.2) * (p.2.2 * (1 - p.2.2)) < ‖p.2.1‖ ∧ p.2.1 ≠ 0 := by
    intro p ht0 ht1 hlt
    have hδp : 0 < δfn p.2.2 := mul_pos (by norm_num) (hsfn_pos ht0)
    have hδle : δfn p.2.2 ≤ 1 / 4 := by
      dsimp [δfn]; linarith [hsfn_le p.2.2]
    have hraw : (1 - δfn p.2.2 - ‖p.2.1‖ / (p.2.2 * (1 - p.2.2))) / δfn p.2.2 < 2 := by
      dsimp only [μw, clamp2] at hlt
      by_contra hge; push Not at hge
      rw [min_eq_left hge, max_eq_right (by norm_num)] at hlt
      exact lt_irrefl _ hlt
    have h1 := (div_lt_iff₀ hδp).1 hraw
    have h2 : 1 - 3 * δfn p.2.2 < ‖p.2.1‖ / (p.2.2 * (1 - p.2.2)) := by linarith
    have htp : 0 < p.2.2 * (1 - p.2.2) := mul_pos ht0 (by linarith)
    have h3 : (1 - 3 * δfn p.2.2) * (p.2.2 * (1 - p.2.2)) < ‖p.2.1‖ := (lt_div_iff₀ htp).1 h2
    have h4 : 0 < ‖p.2.1‖ := lt_of_lt_of_le (mul_pos (by linarith) htp) h3.le
    exact ⟨h3, norm_ne_zero_iff.1 h4.ne'⟩
  have hμd_lt2_d : ∀ p : P, 0 < p.2.2 → μd p < 2 →
      ‖fS p.2.1 - p.1‖ < 2 * ηfn p.2.2 := by
    intro p ht0 hlt
    have hηp : 0 < ηfn p.2.2 := mul_pos (hsfn_pos ht0) hη_pos
    have hraw : 2 * ‖fS p.2.1 - p.1‖ / ηfn p.2.2 - 2 < 2 := by
      dsimp only [μd, clamp2] at hlt
      by_contra hge; push Not at hge
      rw [min_eq_left hge, max_eq_right (by norm_num)] at hlt
      exact lt_irrefl _ hlt
    have := (div_lt_iff₀ hηp).1 (by linarith : 2 * ‖fS p.2.1 - p.1‖ / ηfn p.2.2 < 4)
    linarith
  have hμ_cont_pos : ContinuousOn μfn {p : P | 0 < p.2.2 ∧ p.2.2 < 1 ∧ p.2.1 ≠ 0} := by
    let S : Set P := {p | 0 < p.2.2 ∧ p.2.2 < 1 ∧ p.2.1 ≠ 0}
    have ht : ContinuousOn (fun p : P => p.2.2) S := (continuous_snd.comp continuous_snd).continuousOn
    have hw : ContinuousOn (fun p : P => p.2.1) S := (continuous_fst.comp continuous_snd).continuousOn
    have hδ : ContinuousOn (fun p : P => δfn p.2.2) S :=
      continuousOn_const.mul (hsfn.continuousOn.comp ht (mapsTo_univ _ _))
    have hηc : ContinuousOn (fun p : P => ηfn p.2.2) S :=
      (hsfn.continuousOn.comp ht (mapsTo_univ _ _)).mul continuousOn_const
    have hμwc : ContinuousOn μw S :=
      hclamp2.comp_continuousOn
        (((continuousOn_const.sub hδ).sub
          (hw.norm.div (ht.mul ((continuousOn_const (c := (1 : ℝ))).sub ht))
            fun p ⟨h1, h2, _⟩ => mul_ne_zero h1.ne' (sub_ne_zero.2 h2.ne'))).div hδ
          fun p ⟨h1, _, _⟩ => (mul_pos (by norm_num) (hsfn_pos h1)).ne')
    have hμdc : ContinuousOn μd S :=
      hclamp2.comp_continuousOn
        (((continuousOn_const.mul ((hfS_cont.comp hw fun p hp => hp.2.2).sub
          continuousOn_fst).norm).div hηc
          fun p ⟨h1, _, _⟩ => (mul_pos (hsfn_pos h1) hη_pos).ne').sub continuousOn_const)
    exact hμwc.sup hμdc
  have hμw_cont_pos : ContinuousOn μw {p : P | 0 < p.2.2 ∧ p.2.2 < 1} := by
    let S : Set P := {p | 0 < p.2.2 ∧ p.2.2 < 1}
    have ht : ContinuousOn (fun p : P => p.2.2) S := (continuous_snd.comp continuous_snd).continuousOn
    have hw : ContinuousOn (fun p : P => p.2.1) S := (continuous_fst.comp continuous_snd).continuousOn
    have hδ : ContinuousOn (fun p : P => δfn p.2.2) S :=
      continuousOn_const.mul (hsfn.continuousOn.comp ht (mapsTo_univ _ _))
    exact hclamp2.comp_continuousOn
      (((continuousOn_const.sub hδ).sub
        (hw.norm.div (ht.mul ((continuousOn_const (c := (1 : ℝ))).sub ht))
          fun p ⟨h1, h2⟩ => mul_ne_zero h1.ne' (sub_ne_zero.2 h2.ne'))).div hδ
        fun p ⟨h1, _⟩ => (mul_pos (by norm_num) (hsfn_pos h1)).ne')
  have hR₁_pos : ContinuousOn R₁ {p : P | p.1 ∈ V₀ ∧ 0 < p.2.2 ∧ p.2.2 < 1 / 2} := by
    intro p ⟨hpv, hpt0, hpt1⟩
    have hpt_lt1 : p.2.2 < 1 := by linarith
    by_cases hpw : p.2.1 = 0
    · -- On an open neighborhood, `μw = 2` hence `μfn = 2` and `R₁ q = retV q.1`!
      have hδle : δfn p.2.2 ≤ 1 / 4 := by dsimp [δfn]; linarith [hsfn_le p.2.2]
      let O : Set P := {q | q.1 ∈ V₀ ∧ 0 < q.2.2 ∧ q.2.2 < 1 / 2 ∧
        ‖q.2.1‖ < (1 - 3 * δfn q.2.2) * (q.2.2 * (1 - q.2.2))}
      have hOo : IsOpen O :=
        (hV₀_open.preimage continuous_fst).inter
          ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
            ((isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).inter
              (isOpen_lt (continuous_fst.comp continuous_snd).norm
                (((continuous_const (y := (1 : ℝ))).sub ((continuous_const (y := (3 : ℝ))).mul
                  ((continuous_const (y := (1 / 4 : ℝ))).mul
                    (hsfn.comp (continuous_snd.comp continuous_snd))))).mul
                  ((continuous_snd.comp continuous_snd).mul
                    ((continuous_const (y := (1 : ℝ))).sub (continuous_snd.comp continuous_snd)))))))
      have hpO : p ∈ O := ⟨hpv, hpt0, hpt1, by
        rw [hpw, norm_zero]; exact mul_pos (by linarith) (mul_pos hpt0 (by linarith))⟩
      have hcongr : ∀ q ∈ O, R₁ q = retV q.1 := fun q ⟨_, hq0, hq1, hqw⟩ => by
        have hnot : ¬ μw q < 2 := fun hlt =>
          not_lt_of_ge hqw.le (hμw_lt2_w q hq0 (by linarith) hlt).1
        have hμ2 : ¬ μfn q < 2 := fun hlt => hnot (lt_of_le_of_lt (le_max_left _ _) hlt)
        dsimp only [R₁]
        rw [if_neg (by linarith), if_neg (fun h => hμ2 (by linarith)), if_neg hμ2]
      have hca : ContinuousAt (fun q : P => retV q.1) p :=
        (hretV.continuousAt (E.isOpen_nbhd.mem_nhds
          (hV₀_seg p.1 hpv p.1 (by rw [sub_self, norm_zero]; positivity)))).comp
          continuous_fst.continuousAt
      exact (hca.congr (Filter.eventually_of_mem (hOo.mem_nhds hpO)
        fun q hq => (hcongr q hq).symm)).continuousWithinAt
    · -- `p.2.1 ≠ 0`: `μfn` is continuous on the open neighborhood `S0`!
      let S0 : Set P := {q | q.1 ∈ V₀ ∧ 0 < q.2.2 ∧ q.2.2 < 1 / 2 ∧ q.2.1 ≠ 0}
      have hS0o : IsOpen S0 :=
        (hV₀_open.preimage continuous_fst).inter
          ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
            ((isOpen_lt (continuous_snd.comp continuous_snd) continuous_const).inter
              (isOpen_ne.preimage (continuous_fst.comp continuous_snd))))
      have hpS0 : p ∈ S0 := ⟨hpv, hpt0, hpt1, hpw⟩
      have hμS0 : ContinuousOn μfn S0 :=
        hμ_cont_pos.mono fun q ⟨_, h1, h2, h3⟩ => ⟨h1, by linarith, h3⟩
      let b1 : P → K' := fun q =>
        let μ := μfn q
        let u := clampUnitBall (q.2.2⁻¹ • q.2.1)
        φK' (((1 - μ) * ‖u‖ + μ) • (‖q.2.1‖⁻¹ • q.2.1))
      let b2 : P → K' := fun q =>
        let μ := min 2 (max 1 (μfn q))
        retV ((2 - μ) • fS q.2.1 + (μ - 1) • q.1)
      have hb1 : ContinuousOn b1 (S0 ∩ {q | μfn q ≤ 1}) := by
        have hS : ∀ q ∈ S0 ∩ {q | μfn q ≤ 1}, q ∈ S0 := fun _ h => h.1
        have hμc : ContinuousOn μfn (S0 ∩ {q | μfn q ≤ 1}) := hμS0.mono inter_subset_left
        have htc : ContinuousOn (fun q : P => q.2.2) (S0 ∩ {q | μfn q ≤ 1}) :=
          (continuous_snd.comp continuous_snd).continuousOn
        have hwc : ContinuousOn (fun q : P => q.2.1) (S0 ∩ {q | μfn q ≤ 1}) :=
          (continuous_fst.comp continuous_snd).continuousOn
        have huc : ContinuousOn (fun q : P => ‖clampUnitBall (q.2.2⁻¹ • q.2.1)‖)
            (S0 ∩ {q | μfn q ≤ 1}) :=
          ((continuous_clampUnitBall n).comp_continuousOn
            ((htc.inv₀ fun q hq => hq.1.2.1.ne').smul hwc)).norm
        exact hφK'.comp_continuousOn
          ((((continuousOn_const.sub hμc).mul huc).add hμc).smul
            ((hwc.norm.inv₀ fun q hq => norm_ne_zero_iff.2 hq.1.2.2.2).smul hwc))
      have hb2_in : ∀ q ∈ S0, 1 ≤ μfn q →
          (2 - min 2 (max 1 (μfn q))) • fS q.2.1 + (min 2 (max 1 (μfn q)) - 1) • q.1 ∈ E.nbhd := by
        intro q ⟨hqv, hq0, _, _⟩ hq1
        set μ := min 2 (max 1 (μfn q))
        have hμ1 : 1 ≤ μ := le_min (by norm_num) (le_max_left _ _)
        have hμ2 : μ ≤ 2 := min_le_left _ _
        apply hV₀_seg q.1 hqv
        have hsub : ((2 - μ) • fS q.2.1 + (μ - 1) • q.1) - q.1 = (2 - μ) • (fS q.2.1 - q.1) := by
          ext j; simp; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
        by_cases hlt2 : μfn q < 2
        · have hd := hμd_lt2_d q hq0 (lt_of_le_of_lt (le_max_right _ _) hlt2)
          have hηle : ηfn q.2.2 ≤ η := by
            dsimp [ηfn]; exact mul_le_of_le_one_left hη_pos.le (hsfn_le q.2.2)
          nlinarith
        · have : μ = 2 := le_antisymm hμ2 (le_min le_rfl (le_trans (not_lt.1 hlt2) (le_max_right _ _)))
          rw [this]; simp; positivity
      have hb2 : ContinuousOn b2 (S0 ∩ {q | 1 ≤ μfn q}) := by
        have hμc : ContinuousOn (fun q => min 2 (max 1 (μfn q))) (S0 ∩ {q | 1 ≤ μfn q}) :=
          continuousOn_const.inf (continuousOn_const.sup (hμS0.mono inter_subset_left))
        have hseg : ContinuousOn (fun q : P =>
            (2 - min 2 (max 1 (μfn q))) • fS q.2.1 + (min 2 (max 1 (μfn q)) - 1) • q.1)
            (S0 ∩ {q | 1 ≤ μfn q}) :=
          ((continuousOn_const.sub hμc).smul
            (hfS_cont.comp (continuous_fst.comp continuous_snd).continuousOn
              fun q hq => hq.1.2.2.2)).add
            ((hμc.sub continuousOn_const).smul continuousOn_fst)
        exact hretV.comp hseg fun q hq => hb2_in q hq.1 hq.2
      have hR₁_b1 : ∀ q ∈ S0 ∩ {q | μfn q ≤ 1}, R₁ q = b1 q := fun q ⟨hqS, hqμ⟩ => by
        dsimp only [R₁, b1]
        have hμ1 : μfn q ≤ 1 := hqμ
        rw [if_neg (by linarith [hqS.2.1]), if_pos hμ1, if_neg hqS.2.2.2]
      have hR₁_b2 : ∀ q ∈ S0 ∩ {q | 1 ≤ μfn q}, R₁ q = b2 q := fun q ⟨hqS, hqμ⟩ => by
        dsimp only [R₁, b2]
        rw [if_neg (by linarith [hqS.2.1]), max_eq_right hqμ]
        by_cases hle : μfn q ≤ 1
        · have heq : μfn q = 1 := le_antisymm hle hqμ
          rw [if_pos hle, if_neg hqS.2.2.2, heq]; norm_num
          have hs : ‖q.2.1‖⁻¹ • q.2.1 ∈ sphere (0 : Fin n → ℝ) 1 := hnorm_unit q.2.1 hqS.2.2.2
          have hfSe : fS q.2.1 = E.emb ⟨φ (‖q.2.1‖⁻¹ • q.2.1), hfr ⟨_, hs, rfl⟩⟩ :=
            dif_neg hqS.2.2.2
          apply Subtype.ext; dsimp only [φK', retV]
          rw [clampUnitBall_of_mem (sphere_subset_closedBall hs), hfSe,
            dif_pos (E.range_subset ⟨_, rfl⟩)]
          dsimp only; rw [E.ret_emb]
        · rw [if_neg hle]
          by_cases hlt2 : μfn q < 2
          · rw [if_pos hlt2, min_eq_right hlt2.le]
          · rw [if_neg hlt2, min_eq_left (not_lt.1 hlt2)]; norm_num
      have hRS0 : ContinuousOn R₁ S0 := by
        intro q hq
        have h1w := (hb1.congr hR₁_b1)
        have h2w := (hb2.congr hR₁_b2)
        by_cases hlt : μfn q < 1
        · have ho : {z : P | z ∈ S0 ∧ μfn z < 1} ∈ nhdsWithin q S0 := by
            have := (hμS0 q hq).eventually (gt_mem_nhds hlt)
            exact Filter.inter_mem self_mem_nhdsWithin this
          exact (h1w q ⟨hq, hlt.le⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset ho fun z ⟨hz1, hz2⟩ => ⟨hz1, hz2.le⟩)
        · push Not at hlt
          by_cases hgt : 1 < μfn q
          · have ho : {z : P | z ∈ S0 ∧ 1 < μfn z} ∈ nhdsWithin q S0 :=
              Filter.inter_mem self_mem_nhdsWithin ((hμS0 q hq).eventually (lt_mem_nhds hgt))
            exact (h2w q ⟨hq, hgt.le⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset ho fun z ⟨hz1, hz2⟩ => ⟨hz1, hz2.le⟩)
          · have heq : μfn q = 1 := le_antisymm (not_lt.1 hgt) hlt
            have hunion : S0 ⊆ (S0 ∩ {z | μfn z ≤ 1}) ∪ (S0 ∩ {z | 1 ≤ μfn z}) :=
              fun z hz => (le_total (μfn z) 1).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩)
            have ht := Filter.Tendsto.sup (h1w q ⟨hq, heq.le⟩) (h2w q ⟨hq, heq.ge⟩)
            rw [← nhdsWithin_union] at ht
            exact ht.mono_left (nhdsWithin_mono q hunion)
      exact (hRS0.continuousAt (hS0o.mem_nhds hpS0)).continuousWithinAt
  -- Continuity of `R₁` on all of `W₁` (including `t ≤ 0`, especially `t = 0` via sequential
  -- compactness of `S^{n-1}` and `K'`!).
  have hR₁_W₁ : ContinuousOn R₁ W₁ := by
    intro p ⟨hpv, hpt⟩
    have hpU : p.1 ∈ E.nbhd :=
      hV₀_seg p.1 hpv p.1 (by rw [sub_self, norm_zero]; positivity)
    rcases lt_trichotomy p.2.2 0 with hneg | hzero | hpos
    · have ho : IsOpen {q : P | q.1 ∈ E.nbhd ∧ q.2.2 < 0} :=
        (E.isOpen_nbhd.preimage continuous_fst).inter
          (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
      have hca : ContinuousAt (fun q : P => retV q.1) p :=
        (hretV.continuousAt (E.isOpen_nbhd.mem_nhds hpU)).comp continuous_fst.continuousAt
      exact (hca.congr (Filter.eventually_of_mem (ho.mem_nhds ⟨hpU, hneg⟩)
        fun q ⟨_, hq⟩ => (if_pos hq.le).symm)).continuousWithinAt
    · -- Crucial case `p.2.2 = 0`: prove `ContinuousAt R₁ p` using `tendsto_of_subseq_tendsto`.
      -- Notice `P` is a metric space (`FirstCountableTopology P`) and `R₁ p = retV p.1`.
      have hRp : R₁ p = retV p.1 := if_pos hzero.le
      suffices hca : ContinuousAt R₁ p from hca.continuousWithinAt
      rw [ContinuousAt, hRp]
      refine Filter.tendsto_of_subseq_tendsto fun q hq => ?_
      -- Since `q : ℕ → P` tends to `p`, split into `{k | q k is retV}` vs `{k | 0 < t_k ∧ μ_k < 2}`.
      by_cases hfin : ∀ᶠ k in Filter.atTop, R₁ (q k) = retV (q k).1
      · refine ⟨id, ?_⟩
        exact ((hretV.continuousAt (E.isOpen_nbhd.mem_nhds hpU)).tendsto.comp
          (continuous_fst.continuousAt.tendsto.comp hq)).congr' (hfin.mono fun k hk => hk.symm)
      · rw [Filter.not_eventually] at hfin
        obtain ⟨ψ, hψ_mono, hψ_ne⟩ := Filter.extraction_of_frequently_atTop hfin
        have hqψ : Filter.Tendsto (q ∘ ψ) Filter.atTop (nhds p) :=
          hq.comp hψ_mono.tendsto_atTop
        have htψ : Filter.Tendsto (fun k => (q (ψ k)).2.2) Filter.atTop (nhds 0) := by
          simpa [Function.comp_def, hzero] using (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hqψ
        have hvψ : Filter.Tendsto (fun k => (q (ψ k)).1) Filter.atTop (nhds p.1) :=
          continuous_fst.continuousAt.tendsto.comp hqψ
        have ht_ev : ∀ᶠ k in Filter.atTop, (q (ψ k)).2.2 < t₁ :=
          htψ.eventually (gt_mem_nhds ht₁_pos)
        obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 ht_ev
        let q1 : ℕ → P := fun k => q (ψ (k + K₀))
        have hq1_ne : ∀ k, R₁ (q1 k) ≠ retV (q1 k).1 := fun k => hψ_ne (k + K₀)
        have hq1_pos : ∀ k, 0 < (q1 k).2.2 ∧ (q1 k).2.2 < t₁ ∧ μfn (q1 k) < 2 ∧ (q1 k).2.1 ≠ 0 := by
          intro k
          have hne := hq1_ne k
          have hlt1 : (q1 k).2.2 < t₁ := hK₀ (k + K₀) (Nat.le_add_left _ _)
          have hgt0 : 0 < (q1 k).2.2 := by
            by_contra hle; push Not at hle; exact hne (if_pos hle)
          have hμlt : μfn (q1 k) < 2 := by
            by_contra hge; push Not at hge
            dsimp only [R₁] at hne
            rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)] at hne
            exact hne rfl
          have hwne := (hμw_lt2_w (q1 k) hgt0 (by linarith [ht₁_le])
            (lt_of_le_of_lt (le_max_left _ _) hμlt)).2
          exact ⟨hgt0, hlt1, hμlt, hwne⟩
        have ht1_lim : Filter.Tendsto (fun k => (q1 k).2.2) Filter.atTop (nhds 0) :=
          htψ.comp (Filter.tendsto_add_atTop_nat K₀)
        have hv1_lim : Filter.Tendsto (fun k => (q1 k).1) Filter.atTop (nhds p.1) :=
          hvψ.comp (Filter.tendsto_add_atTop_nat K₀)
        have hs1_lim : Filter.Tendsto (fun k => sfn (q1 k).2.2) Filter.atTop (nhds 0) := by
          have := (hsfn.continuousAt.tendsto.comp ht1_lim)
          simpa [Function.comp_def, sfn] using this
        -- Unit vectors `e_k = ‖w_k‖⁻¹ • w_k ∈ sphere 0 1` have a convergent subsequence `e_{α k} → e₀`.
        let ek : ℕ → Fin n → ℝ := fun k => ‖(q1 k).2.1‖⁻¹ • (q1 k).2.1
        have hek : ∀ k, ek k ∈ sphere (0 : Fin n → ℝ) 1 :=
          fun k => hnorm_unit _ (hq1_pos k).2.2.2
        obtain ⟨e₀, he₀, α, hα_mono, hα_lim⟩ :=
          (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq hek
        have hfS_lim : Filter.Tendsto (fun k => fS (q1 (α k)).2.1) Filter.atTop (nhds p.1) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have h1 := Metric.tendsto_atTop.1 (hv1_lim.comp hα_mono.tendsto_atTop) (ε / 2) (half_pos hε)
          have h2 := Metric.tendsto_atTop.1 (hs1_lim.comp hα_mono.tendsto_atTop)
            (ε / (4 * η)) (by positivity)
          obtain ⟨N1, hN1⟩ := h1; obtain ⟨N2, hN2⟩ := h2
          refine ⟨max N1 N2, fun k hk => ?_⟩
          obtain ⟨hgt0, _, hμlt, _⟩ := hq1_pos (α k)
          have hd := hμd_lt2_d (q1 (α k)) hgt0 (lt_of_le_of_lt (le_max_right _ _) hμlt)
          have hv := hN1 k (le_trans (le_max_left _ _) hk)
          have hs := hN2 k (le_trans (le_max_right _ _) hk)
          change dist (sfn (q1 (α k)).2.2) 0 < _ at hs
          rw [dist_zero_right, Real.norm_of_nonneg (hsfn_pos hgt0).le] at hs
          have hηk : 2 * ηfn (q1 (α k)).2.2 < ε / 2 := by
            dsimp [ηfn]
            have := mul_lt_mul_of_pos_right hs hη_pos
            have heq : ε / (4 * η) * η = ε / 4 := by field_simp
            linarith
          rw [dist_eq_norm] at hv ⊢
          calc ‖fS (q1 (α k)).2.1 - p.1‖
              ≤ ‖fS (q1 (α k)).2.1 - (q1 (α k)).1‖ + ‖(q1 (α k)).1 - p.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ < ε / 2 + ε / 2 := add_lt_add (lt_trans hd hηk) hv
            _ = ε := add_halves ε
        -- Meanwhile `fS (q1 (α k)).2.1 = E.emb ⟨φ (ek (α k)), _⟩ → E.emb ⟨φ e₀, _⟩`, so `p.1 = E.emb ⟨φ e₀, _⟩`!
        have hfS_eq : ∀ k, fS (q1 (α k)).2.1 =
            E.emb ⟨φ (ek (α k)), hfr ⟨_, hek (α k), rfl⟩⟩ :=
          fun k => by
            dsimp only [fS, ek]; rw [dif_neg (hq1_pos (α k)).2.2.2]
        have hfS_e0 : Filter.Tendsto (fun k => fS (q1 (α k)).2.1) Filter.atTop
            (nhds (E.emb ⟨φ e₀, hfr ⟨e₀, he₀, rfl⟩⟩)) := by
          have hφ_lim : Filter.Tendsto (fun k => (⟨φ (ek (α k)), hfr ⟨_, hek (α k), rfl⟩⟩ : K))
              Filter.atTop (nhds ⟨φ e₀, hfr ⟨e₀, he₀, rfl⟩⟩) := by
            rw [tendsto_subtype_rng]
            exact (hφ e₀ (sphere_subset_closedBall he₀)).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hα_lim
                (Filter.Eventually.of_forall fun k => sphere_subset_closedBall (hek (α k))))
          exact (E.isEmbedding.continuous.continuousAt.tendsto.comp hφ_lim).congr
            fun k => (hfS_eq k).symm
        have hp_eq : p.1 = E.emb ⟨φ e₀, hfr ⟨e₀, he₀, rfl⟩⟩ :=
          tendsto_nhds_unique hfS_lim hfS_e0
        have hret_e0 : retV p.1 = ⟨φ e₀, Or.inl (hfr ⟨e₀, he₀, rfl⟩)⟩ := by
          dsimp only [retV]; rw [dif_pos hpU]
          have : (⟨p.1, hpU⟩ : E.nbhd) = ⟨E.emb ⟨φ e₀, hfr ⟨e₀, he₀, rfl⟩⟩, E.range_subset ⟨_, rfl⟩⟩ :=
            Subtype.ext hp_eq
          rw [this, E.ret_emb]
        -- Both branches `μ ≤ 1` and `1 < μ < 2` along `q1 ∘ α` converge to `retV p.1`!
        let bA : ℕ → K' := fun k =>
          let z := q1 (α k)
          let μ := min 1 (max 0 (μfn z))
          let u := clampUnitBall (z.2.2⁻¹ • z.2.1)
          φK' (((1 - μ) * ‖u‖ + μ) • ek (α k))
        let bB : ℕ → K' := fun k =>
          let z := q1 (α k)
          let μ := min 2 (max 1 (μfn z))
          retV ((2 - μ) • fS z.2.1 + (μ - 1) • z.1)
        have hbA_lim : Filter.Tendsto bA Filter.atTop (nhds (retV p.1)) := by
          have hu_lim : Filter.Tendsto (fun k =>
              let z := q1 (α k)
              let μ := min 1 (max 0 (μfn z))
              (1 - μ) * ‖clampUnitBall (z.2.2⁻¹ • z.2.1)‖ + μ) Filter.atTop (nhds 1) := by
            have hlo : Filter.Tendsto (fun k =>
                (1 - (3 / 4 : ℝ) * sfn (q1 (α k)).2.2) * (1 - (q1 (α k)).2.2))
                Filter.atTop (nhds 1) := by
              have : Filter.Tendsto (fun k =>
                  (1 - (3 / 4 : ℝ) * sfn (q1 (α k)).2.2) * (1 - (q1 (α k)).2.2))
                  Filter.atTop (nhds ((1 - (3 / 4 : ℝ) * 0) * (1 - 0))) :=
                ((tendsto_const_nhds.sub
                  (((hs1_lim.comp hα_mono.tendsto_atTop)).const_mul (3 / 4 : ℝ))).mul
                  (tendsto_const_nhds.sub (ht1_lim.comp hα_mono.tendsto_atTop)))
              simpa using this
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
              (Filter.Eventually.of_forall fun k => ?_)
              (Filter.Eventually.of_forall fun k => ?_)
            · set z := q1 (α k)
              obtain ⟨hgt0, hlt1, hμlt, _⟩ := hq1_pos (α k)
              have hw := (hμw_lt2_w z hgt0 (by linarith [ht₁_le])
                (lt_of_le_of_lt (le_max_left _ _) hμlt)).1
              have hnu : (1 - 3 * δfn z.2.2) * (1 - z.2.2) ≤ ‖clampUnitBall (z.2.2⁻¹ • z.2.1)‖ := by
                rw [norm_clampUnitBall, norm_smul, norm_inv, Real.norm_of_nonneg hgt0.le]
                refine le_min ?_ ?_
                · have hδ0 : 0 ≤ δfn z.2.2 := mul_nonneg (by norm_num) (hsfn_pos hgt0).le
                  nlinarith
                · refine (le_inv_mul_iff₀ hgt0).2 ?_
                  change z.2.2 * ((1 - 3 * δfn z.2.2) * (1 - z.2.2)) ≤ ‖z.2.1‖
                  linarith [hw]
              set μ := min 1 (max 0 (μfn z))
              have hμ0 : 0 ≤ μ := le_min zero_le_one (le_max_left _ _)
              have hμ1 : μ ≤ 1 := min_le_left _ _
              have hbase_le : (1 - 3 * δfn z.2.2) * (1 - z.2.2) ≤ 1 := by
                have hδ0 : 0 ≤ δfn z.2.2 := mul_nonneg (by norm_num) (hsfn_pos hgt0).le
                nlinarith
              calc (1 - (3 / 4 : ℝ) * sfn z.2.2) * (1 - z.2.2)
                  = (1 - 3 * δfn z.2.2) * (1 - z.2.2) := by dsimp [δfn]; ring
                _ ≤ (1 - μ) * ((1 - 3 * δfn z.2.2) * (1 - z.2.2)) + μ := by nlinarith
                _ ≤ (1 - μ) * ‖clampUnitBall (z.2.2⁻¹ • z.2.1)‖ + μ := by nlinarith
            · set μ := min 1 (max 0 (μfn (q1 (α k))))
              have hμ1 : μ ≤ 1 := min_le_left _ _
              have hnu1 : ‖clampUnitBall ((q1 (α k)).2.2⁻¹ • (q1 (α k)).2.1)‖ ≤ 1 :=
                min_le_left _ _ |> fun h => (norm_clampUnitBall _).trans_le h
              nlinarith
          have harg : Filter.Tendsto (fun k =>
              (let z := q1 (α k); let μ := min 1 (max 0 (μfn z))
               ((1 - μ) * ‖clampUnitBall (z.2.2⁻¹ • z.2.1)‖ + μ)) • ek (α k))
              Filter.atTop (nhds ((1 : ℝ) • e₀)) := hu_lim.smul hα_lim
          rw [one_smul] at harg
          have hφ_lim := hφK'.continuousAt.tendsto.comp harg
          have hφe0 : φK' e₀ = retV p.1 := by
            rw [hret_e0]; apply Subtype.ext
            dsimp [φK']; rw [clampUnitBall_of_mem (sphere_subset_closedBall he₀)]
          rwa [hφe0] at hφ_lim
        have hbB_lim : Filter.Tendsto bB Filter.atTop (nhds (retV p.1)) := by
          have hseg_lim : Filter.Tendsto (fun k =>
              let z := q1 (α k); let μ := min 2 (max 1 (μfn z))
              (2 - μ) • fS z.2.1 + (μ - 1) • z.1) Filter.atTop (nhds p.1) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hfS_lim (ε / 2) (half_pos hε)
            obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1
              (hv1_lim.comp hα_mono.tendsto_atTop) (ε / 2) (half_pos hε)
            refine ⟨max N1 N2, fun k hk => ?_⟩
            set z := q1 (α k)
            set μ := min 2 (max 1 (μfn z))
            have hμ1 : 1 ≤ μ := le_min (by norm_num) (le_max_left _ _)
            have hμ2 : μ ≤ 2 := min_le_left _ _
            have h1 := hN1 k (le_trans (le_max_left _ _) hk)
            have h2 := hN2 k (le_trans (le_max_right _ _) hk)
            rw [dist_eq_norm] at h1 h2 ⊢
            have hdecomp : ((2 - μ) • fS z.2.1 + (μ - 1) • z.1) - p.1 =
                (2 - μ) • (fS z.2.1 - p.1) + (μ - 1) • (z.1 - p.1) := by
              ext j; simp; ring
            rw [hdecomp]
            calc ‖(2 - μ) • (fS z.2.1 - p.1) + (μ - 1) • (z.1 - p.1)‖
                ≤ ‖(2 - μ) • (fS z.2.1 - p.1)‖ + ‖(μ - 1) • (z.1 - p.1)‖ := norm_add_le _ _
              _ = (2 - μ) * ‖fS z.2.1 - p.1‖ + (μ - 1) * ‖z.1 - p.1‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                    Real.norm_of_nonneg (by linarith)]
              _ < (2 - μ) * ε + (μ - 1) * ε := by
                  have ha : ‖fS z.2.1 - p.1‖ < ε := by linarith
                  have hb : ‖z.1 - p.1‖ < ε := by change ‖z.1 - p.1‖ < ε / 2 at h2; linarith
                  rcases eq_or_lt_of_le hμ1 with h1e | h1lt
                  · rw [← h1e]; norm_num; exact ha
                  · exact add_lt_add_of_le_of_lt
                      (mul_le_mul_of_nonneg_left ha.le (by linarith))
                      (mul_lt_mul_of_pos_left hb (by linarith))
              _ = ε := by ring
          exact (hretV.continuousAt (E.isOpen_nbhd.mem_nhds hpU)).tendsto.comp hseg_lim
        refine ⟨fun k => ψ (α k + K₀), ?_⟩
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro N hN
        filter_upwards [hbA_lim.eventually hN, hbB_lim.eventually hN] with k hkA hkB
        change R₁ (q1 (α k)) ∈ N
        obtain ⟨hgt0, _, hμlt, hwne⟩ := hq1_pos (α k)
        have hμ0 : 0 ≤ μfn (q1 (α k)) := le_trans (le_max_left _ _) (le_max_left _ _)
        dsimp only [R₁]
        rw [if_neg (by linarith)]
        by_cases hle : μfn (q1 (α k)) ≤ 1
        · rw [if_pos hle, if_neg hwne]
          have : min 1 (max 0 (μfn (q1 (α k)))) = μfn (q1 (α k)) := by
            rw [max_eq_right hμ0, min_eq_right hle]
          change bA k ∈ N at hkA; dsimp only [bA] at hkA; rwa [this] at hkA
        · rw [if_neg hle]; push Not at hle
          rw [if_pos hμlt]
          have : min 2 (max 1 (μfn (q1 (α k)))) = μfn (q1 (α k)) := by
            rw [max_eq_right hle.le, min_eq_right hμlt.le]
          change bB k ∈ N at hkB; dsimp only [bB] at hkB; rwa [this] at hkB
    · have ho : IsOpen {q : P | q.1 ∈ V₀ ∧ 0 < q.2.2 ∧ q.2.2 < 1 / 2} :=
        (hV₀_open.preimage continuous_fst).inter
          ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
            (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const))
      exact (hR₁_pos.continuousAt (ho.mem_nhds ⟨hpv, hpos, by linarith [ht₁_le]⟩)).continuousWithinAt
  -- Glue `W₁`, `W₂ = {t₁ < t}`, and `Wmid` around `C_+ ∩ {t = t₁}`!
  let W₂ : Set P := {p | t₁ < p.2.2}
  have hW₂_open : IsOpen W₂ := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  let Wmid : Set P := {p | p.1 ∈ V₀ ∧ t₁ / 2 < p.2.2 ∧ p.2.2 < (3 / 2) * t₁ ∧
    (1 - δfn p.2.2) * (p.2.2 * (1 - p.2.2)) < ‖p.2.1‖ ∧
    ‖fS p.2.1 - p.1‖ < ηfn p.2.2}
  have hWmid_open : IsOpen Wmid := by
    let Wbase : Set P := {p | p.1 ∈ V₀ ∧ t₁ / 2 < p.2.2 ∧ p.2.2 < (3 / 2) * t₁ ∧
      (1 - δfn p.2.2) * (p.2.2 * (1 - p.2.2)) < ‖p.2.1‖}
    have hδc : Continuous (fun q : P => δfn q.2.2) :=
      continuous_const.mul (hsfn.comp (continuous_snd.comp continuous_snd))
    have htc : Continuous (fun q : P => q.2.2) := continuous_snd.comp continuous_snd
    have hwc : Continuous (fun q : P => q.2.1) := continuous_fst.comp continuous_snd
    have hWb : IsOpen Wbase :=
      (hV₀_open.preimage continuous_fst).inter
        ((isOpen_lt continuous_const htc).inter
          ((isOpen_lt htc continuous_const).inter
            (isOpen_lt ((continuous_const.sub hδc).mul
              (htc.mul (continuous_const.sub htc))) hwc.norm)))
    have hWbw : ∀ p ∈ Wbase, p.2.1 ≠ 0 := fun p ⟨_, h1, h2, h3⟩ => by
      have hδle : δfn p.2.2 ≤ 1 / 4 := by dsimp [δfn]; linarith [hsfn_le p.2.2]
      have hpos : 0 < ‖p.2.1‖ := lt_trans
        (mul_pos (by linarith) (mul_pos (by linarith) (by linarith [ht₁_le]))) h3
      exact norm_ne_zero_iff.1 hpos.ne'
    have hηc : Continuous (fun q : P => ηfn q.2.2) := (hsfn.comp htc).mul continuous_const
    refine isOpen_iff_mem_nhds.2 fun p ⟨h1, h2, h3, h4, h5⟩ => ?_
    have hpB : p ∈ Wbase := ⟨h1, h2, h3, h4⟩
    have hfSp : ContinuousAt fS p.2.1 :=
      hfS_cont.continuousAt (isOpen_ne.mem_nhds (hWbw p hpB))
    have hfSq : ContinuousAt (fun q : P => fS q.2.1) p := ContinuousAt.comp (g := fS) (f := fun q : P => q.2.1) hfSp hwc.continuousAt
    have hgc : ContinuousAt (fun q : P => ηfn q.2.2 - ‖fS q.2.1 - q.1‖) p :=
      hηc.continuousAt.sub (hfSq.sub continuous_fst.continuousAt).norm
    filter_upwards [hWb.mem_nhds hpB, hgc.eventually (lt_mem_nhds (sub_pos.2 h5))]
      with q hqB hqd
    exact ⟨hqB.1, hqB.2.1, hqB.2.2.1, hqB.2.2.2, sub_pos.1 hqd⟩
  let W : Set P := W₁ ∪ Wmid ∪ W₂
  have hW_open : IsOpen W := (hW₁_open.union hWmid_open).union hW₂_open
  let ρPos : P → K' := fun p => φK' (p.2.2⁻¹ • p.2.1)
  have hρPos : ContinuousOn ρPos {p : P | 0 < p.2.2} :=
    hφK'.comp_continuousOn
      (((continuous_snd.comp continuous_snd).continuousOn.inv₀
        fun p (hp : 0 < p.2.2) => hp.ne').smul (continuous_fst.comp continuous_snd).continuousOn)
  let RP : P → K' := fun p => if p.2.2 < t₁ then R₁ p else ρPos p
  have hR₁_eq_ρ : ∀ p : P, 0 < p.2.2 → p.2.2 < 1 →
      (1 - δfn p.2.2) * (p.2.2 * (1 - p.2.2)) ≤ ‖p.2.1‖ →
      ‖fS p.2.1 - p.1‖ ≤ ηfn p.2.2 → R₁ p = ρPos p := by
    intro p ht0 ht1 hw hd
    have hδp : 0 < δfn p.2.2 := mul_pos (by norm_num) (hsfn_pos ht0)
    have hδle : δfn p.2.2 ≤ 1 / 4 := by dsimp [δfn]; linarith [hsfn_le p.2.2]
    have htp : 0 < p.2.2 * (1 - p.2.2) := mul_pos ht0 (by linarith)
    have hw0 : p.2.1 ≠ 0 := norm_ne_zero_iff.1
      (lt_of_lt_of_le (mul_pos (by linarith) htp) hw).ne'
    have hμw0 : μw p = 0 := by
      dsimp only [μw, clamp2]
      have h1 : 1 - δfn p.2.2 ≤ ‖p.2.1‖ / (p.2.2 * (1 - p.2.2)) := (le_div_iff₀ htp).2 hw
      have h2 : (1 - δfn p.2.2 - ‖p.2.1‖ / (p.2.2 * (1 - p.2.2))) / δfn p.2.2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hδp.le
      rw [min_eq_right (by linarith), max_eq_left h2]
    have hμd0 : μd p = 0 := by
      dsimp only [μd, clamp2]
      have hηp : 0 < ηfn p.2.2 := mul_pos (hsfn_pos ht0) hη_pos
      have h1 : 2 * ‖fS p.2.1 - p.1‖ / ηfn p.2.2 ≤ 2 := (div_le_iff₀ hηp).2 (by linarith)
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have hμ0 : μfn p = 0 := by dsimp [μfn]; rw [hμw0, hμd0, max_self]
    dsimp only [R₁, ρPos]
    rw [if_neg (by linarith), hμ0, if_pos zero_le_one, if_neg hw0, sub_zero, one_mul, add_zero]
    apply Subtype.ext; dsimp only [φK']; congr 1
    rw [norm_clampUnitBall, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le]
    by_cases hle : p.2.2⁻¹ * ‖p.2.1‖ ≤ 1
    · have hcb : p.2.2⁻¹ • p.2.1 ∈ closedBall (0 : Fin n → ℝ) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le]; exact hle
      have hsm : (p.2.2⁻¹ * ‖p.2.1‖) • (‖p.2.1‖⁻¹ • p.2.1) = p.2.2⁻¹ • p.2.1 := by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), mul_one]
      rw [min_eq_right hle, hsm]
    · push Not at hle
      rw [min_eq_left hle.le, one_smul,
        clampUnitBall_of_mem (sphere_subset_closedBall (hnorm_unit p.2.1 hw0))]
      dsimp only [clampUnitBall]
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, if_neg (not_le.2 hle),
        smul_smul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
  have hRP_W : ContinuousOn RP W := by
    intro p hp
    rcases hp with (hp1 | hpm) | hp2
    · exact ((hR₁_W₁.congr fun q hq => if_pos hq.2).continuousAt
        (hW₁_open.mem_nhds hp1)).continuousWithinAt
    · have hcongr : ∀ q ∈ Wmid, RP q = ρPos q := fun q ⟨_, h1, h2, h3, h4⟩ => by
        dsimp only [RP]
        split_ifs with hlt
        · exact hR₁_eq_ρ q (by linarith) (by linarith [ht₁_le]) h3.le h4.le
        · rfl
      exact (((hρPos.mono fun q (hq : q ∈ Wmid) => lt_trans (half_pos ht₁_pos) hq.2.1).congr hcongr).continuousAt
        (hWmid_open.mem_nhds hpm)).continuousWithinAt
    · exact (((hρPos.mono fun q (hq : q ∈ W₂) => lt_trans ht₁_pos hq).congr
        fun q (hq : t₁ < q.2.2) => if_neg (not_lt.2 hq.le)).continuousAt
        (hW₂_open.mem_nhds hp2)).continuousWithinAt
  have hrange_W : ∀ x : K', embP x ∈ W ∧ RP (embP x) = x := by
    intro x
    rcases x.2 with hxK | ⟨u, hu, hxu⟩
    · have he : embP x = (E.emb ⟨x.1, hxK⟩, 0, 0) := (hembK x.1 hxK).trans (dif_pos hxK)
      rw [he]
      refine ⟨Or.inl (Or.inl ⟨hE₀_V₀ ⟨_, rfl⟩, ht₁_pos⟩), ?_⟩
      dsimp only [RP, R₁, retV]
      rw [if_pos ht₁_pos, if_pos le_rfl, dif_pos (E.range_subset ⟨_, rfl⟩), E.ret_emb]
    · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hu) with h1 | hlt
      · have hs : u ∈ sphere (0 : Fin n → ℝ) 1 := mem_sphere_zero_iff_norm.2 h1
        have hxK : x.1 ∈ K := hxu ▸ hfr ⟨u, hs, rfl⟩
        have he : embP x = (E.emb ⟨x.1, hxK⟩, 0, 0) := (hembK x.1 hxK).trans (dif_pos hxK)
        rw [he]
        refine ⟨Or.inl (Or.inl ⟨hE₀_V₀ ⟨_, rfl⟩, ht₁_pos⟩), ?_⟩
        dsimp only [RP, R₁, retV]
        rw [if_pos ht₁_pos, if_pos le_rfl, dif_pos (E.range_subset ⟨_, rfl⟩), E.ret_emb]
      · have he : embP x = (Fcone u, (1 - ‖u‖) • u, 1 - ‖u‖) := (congr_arg embRaw hxu.symm).trans (hembB u hu)
        rw [he]
        set t := 1 - ‖u‖
        have ht0 : 0 < t := by linarith
        have hρ_eq : ρPos (Fcone u, t • u, t) = x := by
          apply Subtype.ext
          dsimp only [ρPos, φK']
          rw [inv_smul_smul₀ ht0.ne', clampUnitBall_of_mem hu, hxu]
        rcases lt_or_ge t₁ t with hgt | hle
        · exact ⟨Or.inr hgt, (if_neg (not_lt.2 hgt.le)).trans hρ_eq⟩
        · have hnu_pos : 0 < ‖u‖ := by linarith [ht₁_le]
          have hu0' : u ≠ 0 := norm_ne_zero_iff.1 hnu_pos.ne'
          have hfS_tu : fS (t • u) = fS u := by
            dsimp only [fS]
            have htu0 : t • u ≠ 0 := smul_ne_zero ht0.ne' hu0'
            have hunit : ‖t • u‖⁻¹ • (t • u) = ‖u‖⁻¹ • u := by
              rw [norm_smul, Real.norm_of_nonneg ht0.le, smul_smul, mul_inv_rev, mul_assoc,
                inv_mul_cancel₀ ht0.ne', mul_one]
            rw [dif_neg htu0, dif_neg hu0']
            exact congr_arg E.emb (Subtype.ext (congr_arg φ hunit))
          have hd_eq : ‖fS (t • u) - Fcone u‖ = t * ‖fS u‖ := by
            rw [hfS_tu]; dsimp only [Fcone]
            have : fS u - ‖u‖ • fS u = t • fS u := by
              rw [show t = 1 - ‖u‖ from rfl, sub_smul, one_smul]
            rw [this, norm_smul, Real.norm_of_nonneg ht0.le]
          have hd_lt : ‖fS (t • u) - Fcone u‖ < ηfn t := by
            rw [hd_eq]; dsimp only [ηfn, sfn]
            have hle1 : Real.sqrt (t / t₁) ≤ 1 :=
              Real.sqrt_le_one.2 ((div_le_one ht₁_pos).2 hle)
            rw [min_eq_right hle1]
            have ht_eq : t / t₁ * (t * t₁) = t * t := by
              have h1 := ht₁_pos.ne'; field_simp
            have hsq : t = Real.sqrt (t / t₁) * Real.sqrt (t * t₁) := by
              rw [← Real.sqrt_mul (div_nonneg ht0.le ht₁_pos.le), ht_eq, Real.sqrt_mul_self ht0.le]
            have hst : Real.sqrt (t * t₁) ≤ t₁ :=
              (Real.sqrt_le_left ht₁_pos.le).2
                (by rw [sq]; exact mul_le_mul_of_nonneg_right hle ht₁_pos.le)
            have hpos_s : 0 < Real.sqrt (t / t₁) := Real.sqrt_pos.2 (div_pos ht0 ht₁_pos)
            calc t * ‖fS u‖ = Real.sqrt (t / t₁) * (Real.sqrt (t * t₁) * ‖fS u‖) := by
                  rw [← mul_assoc, ← hsq]
              _ < Real.sqrt (t / t₁) * η :=
                  mul_lt_mul_of_pos_left
                    (lt_of_le_of_lt (mul_le_mul hst (hfS_bound u) (norm_nonneg _) ht₁_pos.le)
                      (by nlinarith [hM.1, ht₁_pos])) hpos_s
          have hvV : Fcone u ∈ V₀ := by
            have hfS_mem : fS u ∈ E₀ := by dsimp [fS]; rw [dif_neg hu0']; exact ⟨_, rfl⟩
            refine mem_biUnion hfS_mem (mem_ball.2 ?_)
            rw [dist_eq_norm, norm_sub_rev, ← hfS_tu]
            exact lt_of_lt_of_le hd_lt (mul_le_of_le_one_left hη_pos.le (hsfn_le t))
          have hw_eq : ‖t • u‖ = t * (1 - t) := by
            rw [norm_smul, Real.norm_of_nonneg ht0.le]; dsimp [t]; ring
          have hw_gt : (1 - δfn t) * (t * (1 - t)) < ‖t • u‖ := by
            rw [hw_eq]
            have hδp : 0 < δfn t := mul_pos (by norm_num) (hsfn_pos ht0)
            have htp : 0 < t * (1 - t) := mul_pos ht0 (by linarith [ht₁_le])
            nlinarith
          rcases lt_or_eq_of_le hle with hlt1 | heq1
          · refine ⟨Or.inl (Or.inl ⟨hvV, hlt1⟩), ?_⟩
            dsimp only [RP]; rw [if_pos hlt1]
            exact (hR₁_eq_ρ (Fcone u, t • u, t) ht0 (by linarith [ht₁_le])
              hw_gt.le hd_lt.le).trans hρ_eq
          · refine ⟨Or.inl (Or.inr ⟨hvV, by linarith, by linarith, hw_gt, hd_lt⟩), ?_⟩
            dsimp only [RP]; rw [if_neg (by linarith)]; exact hρ_eq
  -- Transport along `pToFin` / `finToP` to `Fin (E.dim + n + 1) → ℝ`.
  let embF : K' → (Fin (E.dim + n + 1) → ℝ) := pToFin ∘ embP
  have hembF_cont : Continuous embF := hpToFin.comp hembP_cont
  have hembF_inj : Function.Injective embF :=
    (Function.LeftInverse.injective hfin_left).comp hembP_inj
  let WF : Set (Fin (E.dim + n + 1) → ℝ) := finToP ⁻¹' W
  refine ⟨{
    dim := E.dim + n + 1
    emb := embF
    isEmbedding := (hembF_cont.isClosedEmbedding hembF_inj).isEmbedding
    isCompact_range := isCompact_range hembF_cont
    nbhd := WF
    isOpen_nbhd := hW_open.preimage hfinToP
    range_subset := by
      rintro _ ⟨x, rfl⟩; change finToP (pToFin (embP x)) ∈ W
      rw [hfin_left]; exact (hrange_W x).1
    ret := fun v => RP (finToP v.1)
    continuous_ret := hRP_W.comp_continuous (hfinToP.comp continuous_subtype_val) fun v => v.2
    ret_emb := fun x => by
      change RP (finToP (pToFin (embP x))) = x
      rw [hfin_left]; exact (hrange_W x).2 }⟩

/-- Every finite Hausdorff CW complex admits a `CompactENR` structure. -/
lemma exists_compactENR (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [Topology.CWComplex (univ : Set Y)] [Topology.CWComplex.Finite (univ : Set Y)] :
    Nonempty (CompactENR Y) := by
  have huniv : Nonempty (CompactENR (univ : Set Y)) := by
    refine finite_cw_induction (fun K => Nonempty (CompactENR K)) ?_ ?_
    · exact ⟨{
        dim := 0
        emb := fun x => x.2.elim
        isEmbedding := ⟨⟨by subsingleton⟩, fun x => x.2.elim⟩
        isCompact_range := by
          have : range (fun x : (∅ : Set Y) => (x.2.elim : Fin 0 → ℝ)) = ∅ :=
            eq_empty_of_forall_notMem fun _ ⟨x, _⟩ => x.2
          rw [this]; exact isCompact_empty
        nbhd := ∅
        isOpen_nbhd := isOpen_empty
        range_subset := by rintro _ ⟨x, _⟩; exact x.2
        ret := fun v => v.2.elim
        continuous_ret := ⟨fun _ _ => isOpen_iff_forall_mem_open.2 fun v _ => v.2.elim⟩
        ret_emb := fun x => x.2.elim }⟩
    · rintro K n i hKc hKcomp hfr hdisj ⟨E⟩
      cases n with
      | zero =>
        let y₀ : Y := Topology.RelCWComplex.map 0 i 0
        have hcb0 : (closedBall (0 : Fin 0 → ℝ) 1) = {0} :=
          Set.ext fun u => by
            have hu : u = 0 := Subsingleton.elim u 0
            subst hu
            exact ⟨fun _ => rfl, fun _ => mem_closedBall_self zero_le_one⟩
        have hbo0 : (ball (0 : Fin 0 → ℝ) 1) = {0} :=
          Set.ext fun u => by
            have hu : u = 0 := Subsingleton.elim u 0
            subst hu
            exact ⟨fun _ => rfl, fun _ => mem_ball_self zero_lt_one⟩
        have hcc : Topology.RelCWComplex.closedCell 0 i = {y₀} := by
          change Topology.RelCWComplex.map 0 i '' closedBall 0 1 = {y₀}
          rw [hcb0, image_singleton]
        have hoc : Topology.RelCWComplex.openCell 0 i = {y₀} := by
          change Topology.RelCWComplex.map 0 i '' ball 0 1 = {y₀}
          rw [hbo0, image_singleton]
        have hy₀ : y₀ ∉ K := fun h => hdisj.le_bot ⟨h, by simp [hoc]⟩
        rw [hcc]; exact compactENR_attach_zero hKc hKcomp E hy₀
      | succ m =>
        exact compactENR_attach_succ hKc hKcomp E m i hfr hdisj
  rcases huniv with ⟨E⟩
  let e : Y ≃ₜ (univ : Set Y) := (Homeomorph.Set.univ Y).symm
  exact ⟨{
    dim := E.dim
    emb := E.emb ∘ e
    isEmbedding := E.isEmbedding.comp e.isEmbedding
    isCompact_range := by
      have : range (E.emb ∘ e) = range E.emb := e.surjective.range_comp E.emb
      rw [this]; exact E.isCompact_range
    nbhd := E.nbhd
    isOpen_nbhd := E.isOpen_nbhd
    range_subset := by
      rintro _ ⟨y, rfl⟩; exact E.range_subset ⟨e y, rfl⟩
    ret := e.symm ∘ E.ret
    continuous_ret := e.symm.continuous.comp E.continuous_ret
    ret_emb := fun y => by
      change e.symm (E.ret ⟨E.emb (e y), _⟩) = y
      rw [E.ret_emb, e.symm_apply_apply] }⟩


/-! ## Section 3: Uniform small-point lifting and small-cube filling -/

/-- Piecewise-linear assembly of a uniformly convergent sequence of maps `fn k : α → (Fin N → ℝ)`
(`fn k x → v₀` uniformly in `x`) into a continuous map `F : I × α → (Fin N → ℝ)` with
`F (0, x) = v₀` and `F (1 / (k + 1), x) = fn k x`, staying inside any ball `ball v₀ ρ` containing
every `fn k x`. -/
lemma assemble_harmonic_euclid {α : Type*} [TopologicalSpace α] {N : ℕ}
    {v₀ : Fin N → ℝ} {fn : ℕ → α → (Fin N → ℝ)}
    (hfc : ∀ k, Continuous (fn k))
    (hunif : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x : α, ‖fn k x - v₀‖ < ε) :
    ∃ F : I × α → (Fin N → ℝ),
      Continuous F ∧
      (∀ x, F (0, x) = v₀) ∧
      (∀ (k : ℕ) (x : α),
        F (⟨1 / ((k : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩, x)
          = fn k x) ∧
      (∀ (ρ : ℝ), 0 < ρ → (∀ k x, ‖fn k x - v₀‖ < ρ) → ∀ q, ‖F q - v₀‖ < ρ) ∧
      (∀ x, (∀ k, fn k x = v₀) → ∀ s : I, F (s, x) = v₀) := by
  let hk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hhk_pos : ∀ k, 0 < hk k := fun k => by dsimp [hk]; positivity
  have hhk_anti : ∀ k, hk (k + 1) < hk k := fun k => by
    dsimp [hk]; push_cast
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  -- For `s > 0`, `k = ⌊1 / s⌋₊ - 1` has `1 / (k + 2) < s ≤ 1 / (k + 1)`!
  let seg : ℕ → ℝ → α → (Fin N → ℝ) := fun k s x =>
    let lam := (s - hk (k + 1)) / (hk k - hk (k + 1))
    (1 - lam) • fn (k + 1) x + lam • fn k x
  let F : I × α → (Fin N → ℝ) := fun q =>
    let s : ℝ := (q.1 : ℝ)
    if s ≤ 0 then v₀
    else
      let k := Nat.ceil (1 / s) - 2
      seg k s q.2
  have hceil_spec : ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      let k := Nat.ceil (1 / s) - 2
      hk (k + 1) ≤ s ∧ s ≤ hk k := by
    intro s hs0 hs1
    by_cases hs_one : s = 1
    · subst hs_one; norm_num [hk]
    · have hslt : s < 1 := lt_of_le_of_ne hs1 hs_one
      have hgt1 : 1 < 1 / s := (one_lt_div hs0).2 hslt
      set c := Nat.ceil (1 / s)
      have hc2 : 2 ≤ c := by
        have : 1 < c := Nat.lt_ceil.2 (by exact_mod_cast hgt1)
        omega
      have hc_ge : 1 / s ≤ (c : ℝ) := Nat.le_ceil (1 / s)
      have hc_lt : ((c - 1 : ℕ) : ℝ) < 1 / s := by
        have := Nat.ceil_lt_add_one (div_nonneg zero_le_one hs0.le)
        rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]; linarith
      set k := c - 2
      have hk1 : (k : ℝ) + 2 = (c : ℝ) := by
        have : k + 2 = c := by omega
        exact_mod_cast this
      have hk0 : (k : ℝ) + 1 = ((c - 1 : ℕ) : ℝ) := by
        have : k + 1 = c - 1 := by omega
        exact_mod_cast this
      refine ⟨?_, ?_⟩
      · dsimp only [hk]; push_cast
        rw [show (k : ℝ) + 1 + 1 = (c : ℝ) by linarith]
        have hcp : (0 : ℝ) < c := by positivity
        rw [div_le_iff₀ hcp]; exact (div_le_iff₀ hs0).1 hc_ge |> fun h => by linarith
      · dsimp only [hk]; rw [hk0]
        have hcp : (0 : ℝ) < ((c - 1 : ℕ) : ℝ) := by
          have : 1 ≤ c - 1 := by omega
          exact_mod_cast this
        rw [le_div_iff₀ hcp]
        exact ((lt_div_iff₀ hs0).1 hc_lt).le |> fun h => by linarith
  have hF_seg : ∀ (k : ℕ) {s : ℝ} (hs : s ∈ Icc (hk (k + 1)) (hk k)) (x : α),
      F (⟨s, ⟨le_trans (hhk_pos _).le hs.1,
        le_trans hs.2 (div_le_one_of_le₀ (by linarith) (by positivity))⟩⟩, x) =
        seg k s x := by
    intro k s ⟨hs1, hs2⟩ x
    have hs0 : 0 < s := lt_of_lt_of_le (hhk_pos _) hs1
    dsimp only [F]; rw [if_neg (not_le.2 hs0)]
    rcases eq_or_lt_of_le hs2 with rfl | hlt
    · -- `s = 1 / (k + 1)` -> `ceil (1 / s) = k + 1`, so `k' = k - 1` (or `0` when `k = 0`).
      have h1s : 1 / hk k = ((k + 1 : ℕ) : ℝ) := by dsimp [hk]; push_cast; field_simp
      rw [h1s, Nat.ceil_natCast]
      cases k with
      | zero =>
        change seg 0 (hk 0) x = seg 0 (hk 0) x; rfl
      | succ m =>
        have hsub : m + 1 + 1 - 2 = m := by omega
        rw [hsub]
        dsimp only [seg]
        rw [sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero,
          div_self (sub_ne_zero.2 (hhk_anti (m + 1)).ne'), sub_self, zero_smul, one_smul, zero_add]
    · have h1s_gt : ((k + 1 : ℕ) : ℝ) < 1 / s := by
        rw [lt_div_iff₀ hs0]
        have := (mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < (k : ℝ) + 1))
        dsimp only [hk] at this
        rw [one_div_mul_cancel (by positivity)] at this
        push_cast; linarith
      have h1s_le : 1 / s ≤ ((k + 2 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hs0]
        have := mul_le_mul_of_nonneg_right hs1 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2)
        dsimp only [hk] at this; push_cast at this ⊢
        rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
          one_div_mul_cancel (by positivity)] at this
        linarith
      have hceil : Nat.ceil (1 / s) = k + 2 :=
        le_antisymm (Nat.ceil_le.2 h1s_le) (Nat.lt_ceil.2 h1s_gt)
      rw [hceil, show k + 2 - 2 = k by omega]
  have hseg_cont : ∀ k, Continuous (fun q : I × α => seg k (q.1 : ℝ) q.2) := fun k => by
    have hlam : Continuous (fun q : I × α =>
        ((q.1 : ℝ) - hk (k + 1)) / (hk k - hk (k + 1))) :=
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).div_const _
    exact ((continuous_const.sub hlam).smul ((hfc (k + 1)).comp continuous_snd)).add
      (hlam.smul ((hfc k).comp continuous_snd))
  have hseg_bound : ∀ (k : ℕ) {s : ℝ} (hs : s ∈ Icc (hk (k + 1)) (hk k)) (x : α) {r : ℝ},
      ‖fn k x - v₀‖ < r → ‖fn (k + 1) x - v₀‖ < r → ‖seg k s x - v₀‖ < r := by
    intro k s ⟨hs1, hs2⟩ x r hr0 hr1
    set lam := (s - hk (k + 1)) / (hk k - hk (k + 1))
    have hden : 0 < hk k - hk (k + 1) := sub_pos.2 (hhk_anti k)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
    have hlam1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
    have hdec : seg k s x - v₀ = (1 - lam) • (fn (k + 1) x - v₀) + lam • (fn k x - v₀) := by
      dsimp only [seg]; ext j; simp [lam]; ring
    rw [hdec]
    rcases eq_or_lt_of_le hlam0 with h0 | hpos
    · rw [← h0, zero_smul, add_zero, sub_zero, one_smul]; exact hr1
    · calc ‖(1 - lam) • (fn (k + 1) x - v₀) + lam • (fn k x - v₀)‖
          ≤ (1 - lam) * ‖fn (k + 1) x - v₀‖ + lam * ‖fn k x - v₀‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg hlam0]
        _ < (1 - lam) * r + lam * r := by
            have h1 : (1 - lam) * ‖fn (k + 1) x - v₀‖ ≤ (1 - lam) * r :=
              mul_le_mul_of_nonneg_left hr1.le (by linarith)
            have h2 : lam * ‖fn k x - v₀‖ < lam * r := mul_lt_mul_of_pos_left hr0 hpos
            linarith
        _ = r := by ring
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq0 : (q.1 : ℝ) = 0
    · have hFq : F q = v₀ := if_pos hq0.le
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := hunif ε hε
      let δ := hk (K + 1)
      have hδ : 0 < δ := hhk_pos (K + 1)
      have hev : {p : I × α | (p.1 : ℝ) < δ} ∈ nhds q :=
        (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).mem_nhds
          (show (q.1 : ℝ) < δ by rw [hq0]; exact hδ)
      filter_upwards [hev] with p (hps : (p.1 : ℝ) < δ)
      rw [hFq, dist_eq_norm]
      by_cases hp0 : (p.1 : ℝ) ≤ 0
      · dsimp only [F]; rw [if_pos hp0, sub_self, norm_zero]; exact hε
      · push Not at hp0
        have hsp := hceil_spec hp0 p.1.2.2
        set k := Nat.ceil (1 / (p.1 : ℝ)) - 2
        have hkK : K ≤ k := by
          by_contra hlt; push Not at hlt
          have hle : k + 1 ≤ K + 1 := by omega
          have hge : hk (K + 1) ≤ hk (k + 1) := by
            dsimp [hk]
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
          linarith [hsp.1]
        have hFp : F p = seg k (p.1 : ℝ) p.2 := by
          dsimp only [F]; rw [if_neg (not_le.2 hp0)]
        rw [hFp]
        exact hseg_bound k hsp p.2 (hK k hkK p.2) (hK (k + 1) (by omega) p.2)
    · have hqp : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.2.1 (Ne.symm hq0)
      obtain ⟨h1, h2⟩ := hceil_spec hqp q.1.2.2
      generalize Nat.ceil (1 / (q.1 : ℝ)) - 2 = k at h1 h2
      by_cases hgt : hk (k + 1) < (q.1 : ℝ)
      · rcases eq_or_lt_of_le h2 with heq | hlt
        · cases k with
          | zero =>
            have ho : IsOpen {p : I × α | hk 1 < (p.1 : ℝ)} :=
              isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
            have hgt0 : hk 1 < (q.1 : ℝ) := hgt
            refine (hseg_cont 0).continuousAt.congr
              (Filter.eventually_of_mem (ho.mem_nhds hgt0) fun p (hp : hk 1 < _) => ?_)
            have := hF_seg 0 ⟨hp.le, by dsimp [hk]; norm_num; exact p.1.2.2⟩ p.2
            exact this.symm
          | succ m =>
            let S1 : Set (I × α) := {p | hk (m + 2) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ hk (m + 1)}
            let S2 : Set (I × α) := {p | hk (m + 1) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ hk m}
            have hs : Continuous (fun p : I × α => (p.1 : ℝ)) :=
              continuous_subtype_val.comp continuous_fst
            have hco : ContinuousOn F (S1 ∪ S2) :=
              continuousOn_union_closed
                ((isClosed_le continuous_const hs).inter (isClosed_le hs continuous_const))
                ((isClosed_le continuous_const hs).inter (isClosed_le hs continuous_const))
                Subset.rfl
                ((hseg_cont (m + 1)).continuousOn.congr fun p hp => hF_seg (m + 1) hp p.2)
                ((hseg_cont m).continuousOn.congr fun p hp => hF_seg m hp p.2)
            have ho : IsOpen {p : I × α | hk (m + 2) < (p.1 : ℝ) ∧ (p.1 : ℝ) < hk m} :=
              (isOpen_lt continuous_const hs).inter (isOpen_lt hs continuous_const)
            refine hco.continuousAt (Filter.mem_of_superset
              (ho.mem_nhds ⟨(hgt : hk (m + 2) < (q.1 : ℝ)), (heq : (q.1 : ℝ) = hk (m + 1)).trans_lt (hhk_anti m)⟩) fun p ⟨ha, hb⟩ => ?_)
            exact (le_total (p.1 : ℝ) (hk (m + 1))).imp (fun h => ⟨ha.le, h⟩) (fun h => ⟨h, hb.le⟩)
        · have hs : Continuous (fun p : I × α => (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have ho : IsOpen {p : I × α | hk (k + 1) < (p.1 : ℝ) ∧ (p.1 : ℝ) < hk k} :=
            (isOpen_lt continuous_const hs).inter (isOpen_lt hs continuous_const)
          exact (hseg_cont k).continuousAt.congr
            (Filter.eventually_of_mem (ho.mem_nhds ⟨hgt, hlt⟩) fun p ⟨ha, hb⟩ =>
              (hF_seg k ⟨ha.le, hb.le⟩ p.2).symm)
      · have heq : (q.1 : ℝ) = hk (k + 1) := le_antisymm (not_lt.1 hgt) h1
        have hs : Continuous (fun p : I × α => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        let S1 : Set (I × α) := {p | hk (k + 2) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ hk (k + 1)}
        let S2 : Set (I × α) := {p | hk (k + 1) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ hk k}
        have hco : ContinuousOn F (S1 ∪ S2) :=
          continuousOn_union_closed
            ((isClosed_le continuous_const hs).inter (isClosed_le hs continuous_const))
            ((isClosed_le continuous_const hs).inter (isClosed_le hs continuous_const))
            Subset.rfl
            ((hseg_cont (k + 1)).continuousOn.congr fun p hp => hF_seg (k + 1) hp p.2)
            ((hseg_cont k).continuousOn.congr fun p hp => hF_seg k hp p.2)
        have ho : IsOpen {p : I × α | hk (k + 2) < (p.1 : ℝ) ∧ (p.1 : ℝ) < hk k} :=
          (isOpen_lt continuous_const hs).inter (isOpen_lt hs continuous_const)
        refine hco.continuousAt (Filter.mem_of_superset
          (ho.mem_nhds ⟨heq ▸ hhk_anti (k + 1), heq ▸ hhk_anti k⟩) fun p ⟨ha, hb⟩ => ?_)
        exact (le_total (p.1 : ℝ) (hk (k + 1))).imp (fun h => ⟨ha.le, h⟩) (fun h => ⟨h, hb.le⟩)
  refine ⟨F, hF_cont, fun x => if_pos le_rfl, fun k x => ?_, fun ρ hρ hall q => ?_,
    fun x hconst s => ?_⟩
  · rw [hF_seg k ⟨(hhk_anti k).le, le_rfl⟩ x]
    dsimp only [seg]
    rw [div_self (sub_ne_zero.2 (hhk_anti k).ne'), sub_self, zero_smul, one_smul, zero_add]
  · by_cases hq0 : (q.1 : ℝ) ≤ 0
    · dsimp only [F]; rw [if_pos hq0, sub_self, norm_zero]; exact hρ
    · push Not at hq0
      have hsp := hceil_spec hq0 q.1.2.2
      dsimp only [F]; rw [if_neg (not_le.2 hq0)]
      exact hseg_bound _ hsp q.2 (hall _ _) (hall _ _)
  · dsimp only [F]
    split_ifs
    · rfl
    · dsimp only [seg]; rw [hconst, hconst, sub_smul, one_smul, sub_add_cancel]

/-- Time-rescaled convex perturbation: if `B, D : I × α → (Fin N → ℝ)` are continuous with
`D (0, x) = 0`, then `(s, x, t) ↦ B (s, x) + τ(s, t) • D (s, x)` (where `τ(s, t) = min 1 (t / s)`
for `s > 0` and `0` for `s = 0`) is continuous on `I × α × I`, assuming `α` is compact. -/
lemma continuous_rescaled_add {α : Type*} [TopologicalSpace α] {N : ℕ}
    {D : I × α → (Fin N → ℝ)} (hD : Continuous D) (hD0 : ∀ x, D (0, x) = 0) :
    Continuous (fun q : I × α × I =>
      (if (q.1 : ℝ) = 0 then (0 : ℝ) else min 1 ((q.2.2 : ℝ) / (q.1 : ℝ))) •
        D (q.1, q.2.1)) := by
  let τ : I × α × I → ℝ := fun q =>
    if (q.1 : ℝ) = 0 then 0 else min 1 ((q.2.2 : ℝ) / (q.1 : ℝ))
  have hτ_mem : ∀ q, τ q ∈ Icc (0 : ℝ) 1 := fun q => by
    dsimp only [τ]
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hp : 0 < (q.1 : ℝ) := lt_of_le_of_ne q.1.2.1 (Ne.symm h)
      exact ⟨le_min zero_le_one (div_nonneg q.2.2.2.1 hp.le), min_le_left _ _⟩
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq0 : (q.1 : ℝ) = 0
  · have hqI : q.1 = 0 := Subtype.ext hq0
    have hDlim : ContinuousAt (fun p : I × α × I => D (p.1, p.2.1)) q :=
      hD.continuousAt.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
    rw [ContinuousAt]
    have hval : τ q • D (q.1, q.2.1) = 0 := by rw [hqI, hD0, smul_zero]
    rw [hval, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun p : I × α × I => ‖D (p.1, p.2.1)‖) (fun _ => norm_nonneg _) (fun p => ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg (hτ_mem p).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hτ_mem p).2
    · have := hDlim.tendsto.norm
      rwa [hqI, hD0, norm_zero] at this
  · have ho : IsOpen {p : I × α × I | (p.1 : ℝ) ≠ 0} :=
      isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)
    have hca : ContinuousAt (fun p : I × α × I =>
        min (1 : ℝ) ((p.2.2 : ℝ) / (p.1 : ℝ)) • D (p.1, p.2.1)) q :=
      (continuousAt_const.min
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousAt.div
          (continuous_subtype_val.comp continuous_fst).continuousAt hq0)).smul
        (hD.continuousAt.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt)
    exact hca.congr (Filter.eventually_of_mem (ho.mem_nhds hq0) fun p (hp : (p.1 : ℝ) ≠ 0) => by
      change min 1 _ • _ = τ p • _; dsimp [τ]; rw [if_neg hp])

/-- `d = 0` uniform small-point lifting for Serre fibrations between compact ENRs. -/
lemma small_lift_point {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (E₁ : CompactENR Y₁) (E₂ : CompactENR Y₂)
    {g : Y₁ → Y₂} (hg : IsSerreFibration g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (y : Y₁) (z : Y₂),
      ‖E₂.emb z - E₂.emb (g y)‖ < δ →
      ∃ y' : Y₁, g y' = z ∧ ‖E₁.emb y' - E₁.emb y‖ < ε := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ y : Y₁, ∃ z : Y₂,
      ‖E₂.emb z - E₂.emb (g y)‖ < 1 / ((n : ℝ) + 1) ∧
      ∀ y' : Y₁, g y' = z → ε ≤ ‖E₁.emb y' - E₁.emb y‖ :=
    fun n => hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose yn zn hdist hbad using hseq
  obtain ⟨_, ⟨yStar, hyStar_eq⟩, φ, hφ_mono, hv_sub⟩ :=
    E₁.isCompact_range.tendsto_subseq (fun n => (⟨yn n, rfl⟩ : E₁.emb (yn n) ∈ range E₁.emb))
  have hy_lim : Filter.Tendsto (fun k => yn (φ k)) Filter.atTop (nhds yStar) :=
    E₁.isEmbedding.tendsto_nhds_iff.2 (by rw [hyStar_eq]; exact hv_sub)
  have hv1_lim : Filter.Tendsto (fun k => E₁.emb (yn (φ k))) Filter.atTop
      (nhds (E₁.emb yStar)) := E₁.isEmbedding.continuous.continuousAt.tendsto.comp hy_lim
  have hgv_lim : Filter.Tendsto (fun k => E₂.emb (g (yn (φ k)))) Filter.atTop
      (nhds (E₂.emb (g yStar))) :=
    (E₂.isEmbedding.continuous.comp hg.1).continuousAt.tendsto.comp hy_lim
  have hzv_lim : Filter.Tendsto (fun k => E₂.emb (zn (φ k))) Filter.atTop
      (nhds (E₂.emb (g yStar))) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.1 hgv_lim (r / 2) (half_pos hr)
    obtain ⟨K2, hK2⟩ := exists_nat_one_div_lt (half_pos hr)
    refine ⟨max K1 K2, fun k hk => ?_⟩
    have h1 := hK1 k (le_trans (le_max_left _ _) hk)
    have hφk : K2 ≤ φ k := le_trans (le_trans (le_max_right _ _) hk) (hφ_mono.id_le k)
    have h2 : ‖E₂.emb (zn (φ k)) - E₂.emb (g (yn (φ k)))‖ < r / 2 :=
      lt_trans (hdist (φ k)) (lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hφk 1))
        hK2)
    rw [dist_eq_norm] at h1 ⊢
    calc ‖E₂.emb (zn (φ k)) - E₂.emb (g yStar)‖
        ≤ ‖E₂.emb (zn (φ k)) - E₂.emb (g (yn (φ k)))‖ +
            ‖E₂.emb (g (yn (φ k))) - E₂.emb (g yStar)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < r / 2 + r / 2 := add_lt_add h2 h1
      _ = r := add_halves r
  obtain ⟨ρ₁, hρ₁, hB₁⟩ := Metric.isOpen_iff.1 E₁.isOpen_nbhd (E₁.emb yStar)
    (E₁.range_subset ⟨yStar, rfl⟩)
  obtain ⟨ρ₂, hρ₂, hB₂⟩ := Metric.isOpen_iff.1 E₂.isOpen_nbhd (E₂.emb (g yStar))
    (E₂.range_subset ⟨g yStar, rfl⟩)
  -- Pick tail `K₀` so `E₁.emb (yn (φ (k + K₀))) ∈ ball (E₁.emb yStar) η₁` (forcing `g ∘ E₁.ret`
  -- into `ball (E₂.emb (g yStar)) (ρ₂ / 2)`) and `E₂.emb (zn (φ (k + K₀))) ∈ ball ... (ρ₂ / 2)`.
  have hgret_ca : ContinuousAt
      (fun u : E₁.nbhd => E₂.emb (g (E₁.ret u)))
      ⟨E₁.emb yStar, E₁.range_subset ⟨yStar, rfl⟩⟩ :=
    (E₂.isEmbedding.continuous.comp (hg.1.comp E₁.continuous_ret)).continuousAt
  obtain ⟨η₁, hη₁, hη₁_map⟩ := Metric.continuousAt_iff.1 hgret_ca (ρ₂ / 2) (half_pos hρ₂)
  set r₁ := min ρ₁ η₁
  have hr₁ : 0 < r₁ := lt_min hρ₁ hη₁
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.1 hv1_lim r₁ hr₁
  obtain ⟨K2, hK2⟩ := Metric.tendsto_atTop.1 hzv_lim (ρ₂ / 2) (half_pos hρ₂)
  set K₀ := max K1 K2
  let yk : ℕ → Y₁ := fun k => yn (φ (k + K₀))
  let zk : ℕ → Y₂ := fun k => zn (φ (k + K₀))
  obtain ⟨F₁, hF₁, hF₁0, hF₁k, hF₁b, _⟩ := assemble_harmonic_euclid (α := Unit)
    (v₀ := E₁.emb yStar) (fn := fun k _ => E₁.emb (yk k))
    (fun _ => continuous_const)
    (fun r hr => by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
        (hv1_lim.comp (Filter.tendsto_add_atTop_nat K₀)) r hr
      exact ⟨N, fun k hk _ => by simpa [dist_eq_norm] using hN k hk⟩)
  have hF₁_r : ∀ s : I, ‖F₁ (s, ()) - E₁.emb yStar‖ < r₁ := fun s =>
    hF₁b r₁ hr₁ (fun k _ => by
      simpa [dist_eq_norm, yk] using hK1 (k + K₀) (le_trans (le_max_left _ _) (Nat.le_add_left _ _)))
      (s, ())
  have hF₁_in : ∀ s : I, F₁ (s, ()) ∈ E₁.nbhd := fun s =>
    hB₁ (mem_ball.2 (by rw [dist_eq_norm]; exact lt_of_lt_of_le (hF₁_r s) (min_le_left _ _)))
  let pY : I → Y₁ := fun s => E₁.ret ⟨F₁ (s, ()), hF₁_in s⟩
  have hpY : Continuous pY := E₁.continuous_ret.comp
    (Continuous.subtype_mk (hF₁.comp (continuous_id.prodMk continuous_const)) _)
  have hpY_g : ∀ s : I, ‖E₂.emb (g (pY s)) - E₂.emb (g yStar)‖ < ρ₂ / 2 := fun s => by
    have hlt : dist (⟨F₁ (s, ()), hF₁_in s⟩ : E₁.nbhd)
        ⟨E₁.emb yStar, E₁.range_subset ⟨yStar, rfl⟩⟩ < η₁ := by
      change dist (F₁ (s, ())) (E₁.emb yStar) < η₁
      rw [dist_eq_norm]; exact lt_of_lt_of_le (hF₁_r s) (min_le_right _ _)
    have := hη₁_map hlt
    rwa [E₁.ret_emb, dist_eq_norm] at this
  obtain ⟨F₂, hF₂, hF₂0, hF₂k, hF₂b, _⟩ := assemble_harmonic_euclid (α := Unit)
    (v₀ := E₂.emb (g yStar)) (fn := fun k _ => E₂.emb (zk k))
    (fun _ => continuous_const)
    (fun r hr => by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
        (hzv_lim.comp (Filter.tendsto_add_atTop_nat K₀)) r hr
      exact ⟨N, fun k hk _ => by simpa [dist_eq_norm] using hN k hk⟩)
  have hF₂_r : ∀ s : I, ‖F₂ (s, ()) - E₂.emb (g yStar)‖ < ρ₂ / 2 := fun s =>
    hF₂b (ρ₂ / 2) (half_pos hρ₂) (fun k _ => by
      simpa [dist_eq_norm, zk] using hK2 (k + K₀) (le_trans (le_max_right _ _) (Nat.le_add_left _ _)))
      (s, ())
  let D : I × Unit → (Fin E₂.dim → ℝ) :=
    fun q => F₂ (q.1, ()) - E₂.emb (g (pY q.1))
  have hD : Continuous D :=
    (hF₂.comp (continuous_fst.prodMk continuous_const)).sub
      (E₂.isEmbedding.continuous.comp (hg.1.comp (hpY.comp continuous_fst)))
  have hD0 : ∀ u : Unit, D (0, u) = 0 := fun _ => by
    dsimp [D, pY]; simp [hF₂0, hF₁0, E₁.ret_emb]
  let Hraw : CubeI 1 × I → (Fin E₂.dim → ℝ) := fun q =>
    let s := q.1 0
    E₂.emb (g (pY s)) +
      (if (s : ℝ) = 0 then (0 : ℝ) else min 1 ((q.2 : ℝ) / (s : ℝ))) • D (s, ())
  have hHraw : Continuous Hraw := by
    have h1 : Continuous (fun q : CubeI 1 × I => E₂.emb (g (pY (q.1 0)))) :=
      E₂.isEmbedding.continuous.comp (hg.1.comp (hpY.comp
        ((continuous_apply (0 : Fin 1)).comp continuous_fst)))
    have harg : Continuous (fun q : CubeI 1 × I => (q.1 0, ((), q.2))) :=
      Continuous.prodMk ((continuous_apply (0 : Fin 1)).comp continuous_fst)
        (Continuous.prodMk continuous_const continuous_snd)
    have h2 : Continuous (fun q : CubeI 1 × I =>
        (if (q.1 0 : ℝ) = 0 then (0 : ℝ) else min 1 ((q.2 : ℝ) / (q.1 0 : ℝ))) • D (q.1 0, ())) :=
      (continuous_rescaled_add hD hD0).comp harg
    exact h1.add h2
  have hHraw_in : ∀ q : CubeI 1 × I, Hraw q ∈ E₂.nbhd := fun q => by
    apply hB₂; rw [mem_ball, dist_eq_norm]
    set s := q.1 0
    set τ : ℝ := if (s : ℝ) = 0 then 0 else min 1 ((q.2 : ℝ) / (s : ℝ))
    have hτ : τ ∈ Icc (0 : ℝ) 1 := by
      dsimp [τ]; split_ifs with h
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨le_min zero_le_one (div_nonneg q.2.2.1
          (lt_of_le_of_ne s.2.1 (Ne.symm h)).le), min_le_left _ _⟩
    have hdec : Hraw q - E₂.emb (g yStar) =
        (1 - τ) • (E₂.emb (g (pY s)) - E₂.emb (g yStar)) +
        τ • (F₂ (s, ()) - E₂.emb (g yStar)) := by
      change (E₂.emb (g (pY s)) + τ • (F₂ (s, ()) - E₂.emb (g (pY s)))) - E₂.emb (g yStar) = _
      ext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdec]
    have ha := hpY_g s
    have hb := hF₂_r s
    calc ‖(1 - τ) • (E₂.emb (g (pY s)) - E₂.emb (g yStar)) +
            τ • (F₂ (s, ()) - E₂.emb (g yStar))‖
        ≤ (1 - τ) * ‖E₂.emb (g (pY s)) - E₂.emb (g yStar)‖ +
            τ * ‖F₂ (s, ()) - E₂.emb (g yStar)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hτ.2]),
            Real.norm_of_nonneg hτ.1]
      _ < (1 - τ) * (ρ₂ / 2) + τ * (ρ₂ / 2) := by
          by_cases h0 : τ = 0
          · rw [h0]; linarith
          · have hp : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm h0)
            have h1 : (1 - τ) * ‖E₂.emb (g (pY s)) - E₂.emb (g yStar)‖ ≤ (1 - τ) * (ρ₂ / 2) :=
              mul_le_mul_of_nonneg_left ha.le (by linarith [hτ.2])
            have h2 : τ * ‖F₂ (s, ()) - E₂.emb (g yStar)‖ < τ * (ρ₂ / 2) :=
              mul_lt_mul_of_pos_left hb hp
            linarith
      _ ≤ ρ₂ := by linarith
  let H : CubeI 1 × I → Y₂ := fun q => E₂.ret ⟨Hraw q, hHraw_in q⟩
  obtain ⟨H', hH', hH'0, hH'g⟩ := hg.2 1 (fun x => pY (x 0)) H
    (hpY.comp (continuous_apply 0))
    (E₂.continuous_ret.comp (Continuous.subtype_mk hHraw _))
    (fun x => by
      dsimp only [H, Hraw]
      have hz : (if (x 0 : ℝ) = 0 then (0 : ℝ) else min 1 (((0 : I) : ℝ) / (x 0 : ℝ))) = 0 := by
        split_ifs with h
        · rfl
        · rw [Set.Icc.coe_zero, zero_div, min_eq_right zero_le_one]
      have heq : (⟨Hraw (x, 0), hHraw_in (x, 0)⟩ : E₂.nbhd) =
          ⟨E₂.emb (g (pY (x 0))), E₂.range_subset ⟨_, rfl⟩⟩ :=
        Subtype.ext (by dsimp only [Hraw]; rw [hz, zero_smul, add_zero])
      change (E₂.ret ⟨Hraw (x, 0), hHraw_in (x, 0)⟩ = g (pY (x 0))) |> fun _ =>
        g (pY (x 0)) = E₂.ret ⟨Hraw (x, 0), hHraw_in (x, 0)⟩
      rw [heq, E₂.ret_emb])
  let sk : ℕ → I := fun k =>
    ⟨1 / ((k : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  have hsk_lim : Filter.Tendsto sk Filter.atTop (nhds 0) :=
    tendsto_subtype_rng.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hH'00 : H' (fun _ => 0, 0) = yStar := by
    rw [hH'0]; dsimp [pY]; simp [hF₁0, E₁.ret_emb]
  have hH'_lim : Filter.Tendsto (fun k => E₁.emb (H' (fun _ => sk k, sk k))) Filter.atTop
      (nhds (E₁.emb yStar)) := by
    have harg : Filter.Tendsto (fun k => ((fun _ : Fin 1 => sk k), sk k)) Filter.atTop
        (nhds (fun _ => 0, 0)) := (tendsto_pi_nhds.2 fun _ => hsk_lim).prodMk_nhds hsk_lim
    have h1 := (E₁.isEmbedding.continuous.comp hH').continuousAt.tendsto.comp harg
    change Filter.Tendsto _ _ (nhds (E₁.emb (H' (fun _ => 0, 0)))) at h1
    rwa [hH'00] at h1
  have hyk_lim : Filter.Tendsto (fun k => E₁.emb (yk k)) Filter.atTop (nhds (E₁.emb yStar)) :=
    hv1_lim.comp (Filter.tendsto_add_atTop_nat K₀)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hH'_lim (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hyk_lim (ε / 2) (half_pos hε)
  set k := max N1 N2
  have hgk : g (H' (fun _ => sk k, sk k)) = zk k := by
    rw [hH'g]; dsimp only [H]
    have hsk_ne : (sk k : ℝ) ≠ 0 := by dsimp [sk]; positivity
    have hsub : (⟨Hraw (fun _ => sk k, sk k), hHraw_in _⟩ : E₂.nbhd) =
        ⟨E₂.emb (zk k), E₂.range_subset ⟨zk k, rfl⟩⟩ := by
      apply Subtype.ext; dsimp only [Hraw, D]
      rw [if_neg hsk_ne, div_self hsk_ne, min_self, one_smul, add_sub_cancel]; exact hF₂k k ()
    rw [hsub, E₂.ret_emb]
  have hlt : ‖E₁.emb (H' (fun _ => sk k, sk k)) - E₁.emb (yk k)‖ < ε := by
    have h1 := hN1 k (le_max_left _ _); have h2 := hN2 k (le_max_right _ _)
    rw [dist_eq_norm] at h1 h2
    calc ‖E₁.emb (H' (fun _ => sk k, sk k)) - E₁.emb (yk k)‖
        ≤ ‖E₁.emb (H' (fun _ => sk k, sk k)) - E₁.emb yStar‖ +
            ‖E₁.emb yStar - E₁.emb (yk k)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 (by rwa [norm_sub_rev])
      _ = ε := add_halves ε
  exact not_le_of_gt hlt (hbad (φ (k + K₀)) _ hgk)

/-- Radial cone of a small boundary map `α : ∂I^d → (Fin N → ℝ)` around `v₀`. -/
lemma radial_cone_cube {d N : ℕ} (v₀ : Fin N → ℝ) {α : CubeI d → (Fin N → ℝ)}
    (hα : ContinuousOn α (Cube.boundary (Fin d))) {r : ℝ} (hr : 0 < r)
    (hbound : ∀ x ∈ Cube.boundary (Fin d), ‖α x - v₀‖ < r) :
    ∃ Φ : CubeI d → (Fin N → ℝ),
      Continuous Φ ∧
      (∀ x ∈ Cube.boundary (Fin d), Φ x = α x) ∧
      ∀ x : CubeI d, ‖Φ x - v₀‖ < r := by
  let Φ : CubeI d → (Fin N → ℝ) := fun x =>
    let s := shellRad x
    if s = 0 then v₀ else v₀ + s • (α (scaleCenter s⁻¹ x) - v₀)
  have hproj_bd : ∀ {x : CubeI d}, shellRad x ≠ 0 →
      scaleCenter (shellRad x)⁻¹ x ∈ Cube.boundary (Fin d) := fun {x} hs => by
    have hsp : 0 < shellRad x := lt_of_le_of_ne (shellRad_mem x).1 (Ne.symm hs)
    rw [← shellRad_eq_one_iff]; dsimp [shellRad, scaleCenter]
    have hn : ‖(‖(cubeToBall x).1‖)⁻¹ • (cubeToBall x).1‖ = 1 := by
      change ‖(shellRad x)⁻¹ • (cubeToBall x).1‖ = 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hsp.le]; exact inv_mul_cancel₀ hs
    rw [cubeToBall_ballToCube (mem_closedBall_zero_iff.2 hn.le), hn]
  have hΦ_bound : ∀ (x : CubeI d), ‖Φ x - v₀‖ ≤ shellRad x * r := fun x => by
    dsimp only [Φ]
    split_ifs with hs
    · rw [hs, sub_self, norm_zero, zero_mul]
    · have hsp : 0 < shellRad x := lt_of_le_of_ne (shellRad_mem x).1 (Ne.symm hs)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsp.le]
      exact mul_le_mul_of_nonneg_left (hbound _ (hproj_bd hs)).le hsp.le
  have hΦ_cont : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : shellRad x = 0
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hΦx : Φ x = v₀ := if_pos hx
      have hev := (continuous_shellRad d).continuousAt.eventually
        (gt_mem_nhds (by rw [hx]; exact div_pos hε hr))
      obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have hsy : shellRad y < ε / r := hsub hy
      rw [hΦx, dist_eq_norm]
      calc ‖Φ y - v₀‖ ≤ shellRad y * r := hΦ_bound y
        _ < (ε / r) * r := mul_lt_mul_of_pos_right hsy hr
        _ = ε := div_mul_cancel₀ ε hr.ne'
    · have ho : IsOpen {y : CubeI d | shellRad y ≠ 0} :=
        isOpen_ne.preimage (continuous_shellRad d)
      have hsc : ContinuousOn (fun y : CubeI d => scaleCenter (shellRad y)⁻¹ y)
          {y | shellRad y ≠ 0} :=
        (continuous_scaleCenter d).comp_continuousOn
          (((continuous_shellRad d).continuousOn.inv₀ fun y hy => hy).prodMk continuousOn_id)
      have hco : ContinuousOn (fun y : CubeI d =>
          v₀ + shellRad y • (α (scaleCenter (shellRad y)⁻¹ y) - v₀)) {y | shellRad y ≠ 0} :=
        continuousOn_const.add ((continuous_shellRad d).continuousOn.smul
          ((hα.comp hsc fun y hy => hproj_bd hy).sub continuousOn_const))
      exact (hco.congr fun y (hy : shellRad y ≠ 0) => if_neg hy).continuousAt (ho.mem_nhds hx)
  refine ⟨Φ, hΦ_cont, fun x hx => ?_, fun x => ?_⟩
  · have hs : shellRad x = 1 := (shellRad_eq_one_iff x).2 hx
    dsimp only [Φ]; rw [hs, if_neg one_ne_zero, inv_one, one_smul, scaleCenter_one,
      add_sub_cancel]
  · dsimp only [Φ]
    split_ifs with hs
    · rw [sub_self, norm_zero]; exact hr
    · have hsp : 0 < shellRad x := lt_of_le_of_ne (shellRad_mem x).1 (Ne.symm hs)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hsp.le]
      calc shellRad x * ‖α (scaleCenter (shellRad x)⁻¹ x) - v₀‖
          < shellRad x * r := mul_lt_mul_of_pos_left (hbound _ (hproj_bd hs)) hsp
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (shellRad_mem x).2 hr.le
        _ = r := one_mul r

/-- `d ≥ 1` uniform small-cube filling for Serre fibrations between compact ENRs. -/
lemma small_fill_cube {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (E₁ : CompactENR Y₁) (E₂ : CompactENR Y₂)
    {g : Y₁ → Y₂} (hg : IsSerreFibration g) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (y₀ : Y₁) (α : CubeI (d + 1) → Y₁) (β : CubeI (d + 1) → Y₂),
      ContinuousOn α (Cube.boundary (Fin (d + 1))) →
      Continuous β →
      (∀ x ∈ Cube.boundary (Fin (d + 1)), g (α x) = β x) →
      (∀ x ∈ Cube.boundary (Fin (d + 1)), ‖E₁.emb (α x) - E₁.emb y₀‖ < δ) →
      (∀ x : CubeI (d + 1), ‖E₂.emb (β x) - E₂.emb (g y₀)‖ < δ) →
      ∃ f : CubeI (d + 1) → Y₁,
        Continuous f ∧
        (∀ x ∈ Cube.boundary (Fin (d + 1)), f x = α x) ∧
        (∀ x : CubeI (d + 1), g (f x) = β x) ∧
        ∀ x : CubeI (d + 1), ‖E₁.emb (f x) - E₁.emb y₀‖ < ε := by
  set m := d + 1
  by_contra hnot
  push Not at hnot
  choose yn αn βn hαc hβc hcomm hαd hβd hbad using
    fun n : ℕ => hnot (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨_, ⟨yStar, hyStar_eq⟩, φ, hφ_mono, hv_sub⟩ :=
    E₁.isCompact_range.tendsto_subseq (fun n => (⟨yn n, rfl⟩ : E₁.emb (yn n) ∈ range E₁.emb))
  have hy_lim : Filter.Tendsto (fun k => yn (φ k)) Filter.atTop (nhds yStar) :=
    E₁.isEmbedding.tendsto_nhds_iff.2 (by rw [hyStar_eq]; exact hv_sub)
  have hv1_lim : Filter.Tendsto (fun k => E₁.emb (yn (φ k))) Filter.atTop
      (nhds (E₁.emb yStar)) := E₁.isEmbedding.continuous.continuousAt.tendsto.comp hy_lim
  have hgv_lim : Filter.Tendsto (fun k => E₂.emb (g (yn (φ k)))) Filter.atTop
      (nhds (E₂.emb (g yStar))) :=
    (E₂.isEmbedding.continuous.comp hg.1).continuousAt.tendsto.comp hy_lim
  obtain ⟨ρ₁, hρ₁, hB₁⟩ := Metric.isOpen_iff.1 E₁.isOpen_nbhd (E₁.emb yStar)
    (E₁.range_subset ⟨yStar, rfl⟩)
  obtain ⟨ρ₂, hρ₂, hB₂⟩ := Metric.isOpen_iff.1 E₂.isOpen_nbhd (E₂.emb (g yStar))
    (E₂.range_subset ⟨g yStar, rfl⟩)
  -- Modulus of `E₂.emb ∘ g ∘ E₁.ret` at `E₁.emb yStar`.
  have hgret_ca : ContinuousAt
      (fun u : E₁.nbhd => E₂.emb (g (E₁.ret u)))
      ⟨E₁.emb yStar, E₁.range_subset ⟨yStar, rfl⟩⟩ :=
    (E₂.isEmbedding.continuous.comp (hg.1.comp E₁.continuous_ret)).continuousAt
  obtain ⟨η₁, hη₁, hη₁_map⟩ := Metric.continuousAt_iff.1 hgret_ca (ρ₂ / 4) (by positivity)
  set r₁ := min ρ₁ η₁
  have hr₁ : 0 < r₁ := lt_min hρ₁ hη₁
  -- Choose `K₀` so for all `k ≥ K₀`:
  -- (a) `‖E₁.emb (yn (φ k)) - E₁.emb yStar‖ + 1 / (φ k + 1) < r₁`,
  -- (b) `‖E₂.emb (g (yn (φ k))) - E₂.emb (g yStar)‖ + 1 / (φ k + 1) < ρ₂ / 4`.
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.1 hv1_lim (r₁ / 2) (half_pos hr₁)
  obtain ⟨K2, hK2⟩ := exists_nat_one_div_lt (half_pos hr₁)
  obtain ⟨K3, hK3⟩ := Metric.tendsto_atTop.1 hgv_lim (ρ₂ / 8) (by positivity)
  obtain ⟨K4, hK4⟩ := exists_nat_one_div_lt (by positivity : 0 < ρ₂ / 8)
  set K₀ := max (max K1 K2) (max K3 K4)
  have h1div : ∀ (k N : ℕ) {c : ℝ}, N ≤ k → (1 : ℝ) / ((N : ℝ) + 1) < c →
      (1 : ℝ) / ((φ k : ℝ) + 1) < c := by
    intro k N c hNk hc
    have hNφ : N ≤ φ k := le_trans hNk (hφ_mono.id_le k)
    have hle : (N : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hNφ 1
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) hc
  -- Radial cones `Ψraw k : CubeI m → (Fin E₁.dim → ℝ)` around `E₁.emb (yn (φ (k + K₀)))`.
  have hcone : ∀ k : ℕ, ∃ Ψ : CubeI m → (Fin E₁.dim → ℝ),
      Continuous Ψ ∧
      (∀ x ∈ Cube.boundary (Fin m), Ψ x = E₁.emb (αn (φ (k + K₀)) x)) ∧
      ∀ x : CubeI m,
        ‖Ψ x - E₁.emb yStar‖ <
          ‖E₁.emb (yn (φ (k + K₀))) - E₁.emb yStar‖ + 1 / ((φ (k + K₀) : ℝ) + 1) ∧
        ‖Ψ x - E₁.emb yStar‖ < r₁ := by
    intro k
    set n := φ (k + K₀)
    obtain ⟨Ψ, hΨc, hΨb, hΨn⟩ := radial_cone_cube (E₁.emb (yn n))
      (E₁.isEmbedding.continuous.comp_continuousOn (hαc n))
      (by positivity : 0 < 1 / ((n : ℝ) + 1)) (hαd n)
    have hv : ‖E₁.emb (yn n) - E₁.emb yStar‖ < r₁ / 2 := by
      simpa [dist_eq_norm, n] using hK1 (k + K₀)
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_add_left _ _))
    have hd1 : 1 / ((n : ℝ) + 1) < r₁ / 2 := h1div (k + K₀) K2
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_add_left _ _)) hK2
    refine ⟨Ψ, hΨc, hΨb, fun x => ?_⟩
    have hsum : ‖Ψ x - E₁.emb yStar‖ <
        ‖E₁.emb (yn n) - E₁.emb yStar‖ + 1 / ((n : ℝ) + 1) := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (Ψ x) (E₁.emb (yn n)) (E₁.emb yStar)
      have hpn : ‖Ψ x - E₁.emb (yn n)‖ < 1 / ((n : ℝ) + 1) := hΨn x
      linarith
    exact ⟨hsum, by linarith⟩
  choose Ψ hΨc hΨb hΨn using hcone
  have hΨ_unif : ∀ r > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x : CubeI m, ‖Ψ k x - E₁.emb yStar‖ < r := by
    intro r hr
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1
      (hv1_lim.comp (Filter.tendsto_add_atTop_nat K₀)) (r / 2) (half_pos hr)
    obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt (half_pos hr)
    refine ⟨max N1 N2, fun k hk x => ?_⟩
    have h1 : ‖E₁.emb (yn (φ (k + K₀))) - E₁.emb yStar‖ < r / 2 := by
      simpa [dist_eq_norm] using hN1 k (le_trans (le_max_left _ _) hk)
    have h2 : 1 / ((φ (k + K₀) : ℝ) + 1) < r / 2 :=
      h1div (k + K₀) N2 (le_trans (le_trans (le_max_right _ _) hk) (Nat.le_add_right _ _)) hN2
    linarith [(hΨn k x).1]
  obtain ⟨F₁raw, hF₁raw, hF₁raw0, hF₁rawk, hF₁rawb, _⟩ := assemble_harmonic_euclid
    (α := CubeI m) (v₀ := E₁.emb yStar) (fn := Ψ) hΨc hΨ_unif
  have hF₁_r : ∀ q : I × CubeI m, ‖F₁raw q - E₁.emb yStar‖ < r₁ :=
    hF₁rawb r₁ hr₁ (fun k x => (hΨn k x).2)
  have hF₁_in : ∀ q : I × CubeI m, F₁raw q ∈ E₁.nbhd := fun q =>
    hB₁ (mem_ball.2 (by rw [dist_eq_norm]; exact lt_of_lt_of_le (hF₁_r q) (min_le_left _ _)))
  let F₁ : I × CubeI m → Y₁ := fun q => E₁.ret ⟨F₁raw q, hF₁_in q⟩
  have hF₁ : Continuous F₁ := E₁.continuous_ret.comp (Continuous.subtype_mk hF₁raw _)
  have hF₁_g : ∀ q : I × CubeI m, ‖E₂.emb (g (F₁ q)) - E₂.emb (g yStar)‖ < ρ₂ / 4 := fun q => by
    have hlt : dist (⟨F₁raw q, hF₁_in q⟩ : E₁.nbhd)
        ⟨E₁.emb yStar, E₁.range_subset ⟨yStar, rfl⟩⟩ < η₁ := by
      change dist (F₁raw q) (E₁.emb yStar) < η₁
      rw [dist_eq_norm]; exact lt_of_lt_of_le (hF₁_r q) (min_le_right _ _)
    have := hη₁_map hlt
    rwa [E₁.ret_emb, dist_eq_norm] at this
  -- Difference `dk k x = E₂.emb (βn (φ (k + K₀)) x) - E₂.emb (g (Φ_k x))`, vanishing on `∂I^m`!
  let ΦY : ℕ → CubeI m → Y₁ := fun k x =>
    E₁.ret ⟨Ψ k x, hB₁ (mem_ball.2 (by
      rw [dist_eq_norm]; exact lt_of_lt_of_le (hΨn k x).2 (min_le_left _ _)))⟩
  let dk : ℕ → CubeI m → (Fin E₂.dim → ℝ) := fun k x =>
    E₂.emb (βn (φ (k + K₀)) x) - E₂.emb (g (ΦY k x))
  have hdk_cont : ∀ k, Continuous (dk k) := fun k =>
    have h1 : Continuous (fun x : CubeI m => E₂.emb (βn (φ (k + K₀)) x)) :=
      E₂.isEmbedding.continuous.comp (hβc _)
    have h2 : Continuous (fun x : CubeI m => E₂.emb (g (ΦY k x))) :=
      E₂.isEmbedding.continuous.comp (hg.1.comp
        (E₁.continuous_ret.comp (Continuous.subtype_mk (hΨc k) fun x =>
          hB₁ (mem_ball.2 (by rw [dist_eq_norm]; exact lt_of_lt_of_le (hΨn k x).2 (min_le_left _ _))))))
    h1.sub h2
  have hΨ_in : ∀ k x, Ψ k x ∈ E₁.nbhd := fun k x =>
    hB₁ (mem_ball.2 (by rw [dist_eq_norm]; exact lt_of_lt_of_le (hΨn k x).2 (min_le_left _ _)))
  have hdk_bdry : ∀ k, ∀ x ∈ Cube.boundary (Fin m), dk k x = 0 := fun k x hx => by
    have hΦeq : ΦY k x = αn (φ (k + K₀)) x := by
      have heq : (⟨Ψ k x, hΨ_in k x⟩ : E₁.nbhd) =
          ⟨E₁.emb (αn (φ (k + K₀)) x), E₁.range_subset ⟨_, rfl⟩⟩ := Subtype.ext (hΨb k x hx)
      change E₁.ret ⟨Ψ k x, hΨ_in k x⟩ = _; rw [heq, E₁.ret_emb]
    dsimp only [dk]; rw [hΦeq, hcomm _ x hx, sub_self]
  have hdk_small : ∀ k x, ‖dk k x - 0‖ < ρ₂ / 2 := fun k x => by
    rw [sub_zero]
    have hβr : ‖E₂.emb (βn (φ (k + K₀)) x) - E₂.emb (g yStar)‖ < ρ₂ / 4 := by
      have hg1 : ‖E₂.emb (g (yn (φ (k + K₀)))) - E₂.emb (g yStar)‖ < ρ₂ / 8 := by
        simpa [dist_eq_norm] using hK3 (k + K₀)
          (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_add_left _ _))
      have hg2 : 1 / ((φ (k + K₀) : ℝ) + 1) < ρ₂ / 8 := h1div (k + K₀) K4
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_add_left _ _)) hK4
      calc ‖E₂.emb (βn (φ (k + K₀)) x) - E₂.emb (g yStar)‖
          ≤ ‖E₂.emb (βn (φ (k + K₀)) x) - E₂.emb (g (yn (φ (k + K₀))))‖ +
              ‖E₂.emb (g (yn (φ (k + K₀)))) - E₂.emb (g yStar)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 1 / ((φ (k + K₀) : ℝ) + 1) + ρ₂ / 8 := add_lt_add (hβd _ x) hg1
        _ < ρ₂ / 4 := by linarith
    have hΦr : ‖E₂.emb (g (ΦY k x)) - E₂.emb (g yStar)‖ < ρ₂ / 4 := by
      have hlt : dist (⟨Ψ k x, hΨ_in k x⟩ : E₁.nbhd)
          ⟨E₁.emb yStar, E₁.range_subset ⟨yStar, rfl⟩⟩ < η₁ := by
        change dist (Ψ k x) (E₁.emb yStar) < η₁
        rw [dist_eq_norm]; exact lt_of_lt_of_le (hΨn k x).2 (min_le_right _ _)
      have := hη₁_map hlt; rwa [E₁.ret_emb, dist_eq_norm] at this
    calc ‖dk k x‖
        ≤ ‖E₂.emb (βn (φ (k + K₀)) x) - E₂.emb (g yStar)‖ +
            ‖E₂.emb (g yStar) - E₂.emb (g (ΦY k x))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρ₂ / 4 + ρ₂ / 4 := add_lt_add hβr (by rwa [norm_sub_rev])
      _ = ρ₂ / 2 := by ring
  have hdk_unif : ∀ r > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x : CubeI m, ‖dk k x - 0‖ < r := by
    intro r hr
    obtain ⟨η', hη', hη'_map⟩ := Metric.continuousAt_iff.1 hgret_ca (r / 2) (half_pos hr)
    obtain ⟨N1, hN1⟩ := hΨ_unif η' hη'
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1
      (hgv_lim.comp (Filter.tendsto_add_atTop_nat K₀)) (r / 4) (by positivity)
    obtain ⟨N3, hN3⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 4)
    refine ⟨max N1 (max N2 N3), fun k hk x => ?_⟩
    rw [sub_zero]
    have hΦr : ‖E₂.emb (g (ΦY k x)) - E₂.emb (g yStar)‖ < r / 2 := by
      have hlt : dist (⟨Ψ k x, hΨ_in k x⟩ : E₁.nbhd)
          ⟨E₁.emb yStar, E₁.range_subset ⟨yStar, rfl⟩⟩ < η' := by
        change dist (Ψ k x) (E₁.emb yStar) < η'
        rw [dist_eq_norm]; exact hN1 k (le_trans (le_max_left _ _) hk) x
      have := hη'_map hlt; rwa [E₁.ret_emb, dist_eq_norm] at this
    have hg1 : ‖E₂.emb (g (yn (φ (k + K₀)))) - E₂.emb (g yStar)‖ < r / 4 := by
      simpa [dist_eq_norm] using hN2 k
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
    have hg2 : 1 / ((φ (k + K₀) : ℝ) + 1) < r / 4 := h1div (k + K₀) N3
      (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
        (Nat.le_add_right _ _)) hN3
    have hβr : ‖E₂.emb (βn (φ (k + K₀)) x) - E₂.emb (g yStar)‖ < r / 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub
        (E₂.emb (βn (φ (k + K₀)) x)) (E₂.emb (g (yn (φ (k + K₀))))) (E₂.emb (g yStar))
      linarith [hβd (φ (k + K₀)) x]
    have := norm_sub_le_norm_sub_add_norm_sub
      (E₂.emb (βn (φ (k + K₀)) x)) (E₂.emb (g yStar)) (E₂.emb (g (ΦY k x)))
    rw [norm_sub_rev (E₂.emb (g yStar))] at this
    dsimp only [dk]; linarith
  obtain ⟨D, hD, hD0, hDk, hDb, hDconst⟩ := assemble_harmonic_euclid
    (α := CubeI m) (v₀ := 0) (fn := dk) hdk_cont hdk_unif
  have hD_norm : ∀ q : I × CubeI m, ‖D q‖ < ρ₂ / 2 := fun q => by
    simpa using hDb (ρ₂ / 2) (half_pos hρ₂) hdk_small q
  have hD_bdry : ∀ (s : I), ∀ x ∈ Cube.boundary (Fin m), D (s, x) = 0 :=
    fun s x hx => hDconst x (fun k => hdk_bdry k x hx) s
  let Hraw : CubeI 1 × CubeI m × I → (Fin E₂.dim → ℝ) := fun q =>
    let s := q.1 0
    E₂.emb (g (F₁ (s, q.2.1))) +
      (if (s : ℝ) = 0 then (0 : ℝ) else min 1 ((q.2.2 : ℝ) / (s : ℝ))) • D (s, q.2.1)
  have hHraw : Continuous Hraw := by
    have hs0 : Continuous (fun q : CubeI 1 × CubeI m × I => q.1 0) :=
      (continuous_apply (0 : Fin 1)).comp continuous_fst
    have h1 : Continuous (fun q : CubeI 1 × CubeI m × I => E₂.emb (g (F₁ (q.1 0, q.2.1)))) :=
      E₂.isEmbedding.continuous.comp (hg.1.comp (hF₁.comp
        (Continuous.prodMk hs0 (continuous_fst.comp continuous_snd))))
    have h2 : Continuous (fun q : CubeI 1 × CubeI m × I =>
        (if (q.1 0 : ℝ) = 0 then (0 : ℝ) else min 1 ((q.2.2 : ℝ) / (q.1 0 : ℝ))) •
          D (q.1 0, q.2.1)) :=
      (continuous_rescaled_add hD hD0).comp (Continuous.prodMk hs0 continuous_snd)
    exact h1.add h2
  have hHraw_in : ∀ q, Hraw q ∈ E₂.nbhd := fun q => by
    apply hB₂; rw [mem_ball, dist_eq_norm]
    set s := q.1 0
    set τ : ℝ := if (s : ℝ) = 0 then 0 else min 1 ((q.2.2 : ℝ) / (s : ℝ))
    have hτ : τ ∈ Icc (0 : ℝ) 1 := by
      dsimp [τ]; split_ifs with h
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨le_min zero_le_one (div_nonneg q.2.2.2.1
          (lt_of_le_of_ne s.2.1 (Ne.symm h)).le), min_le_left _ _⟩
    have hdec : Hraw q - E₂.emb (g yStar) =
        (E₂.emb (g (F₁ (s, q.2.1))) - E₂.emb (g yStar)) + τ • D (s, q.2.1) := by
      dsimp only [Hraw]; abel
    rw [hdec]
    calc ‖(E₂.emb (g (F₁ (s, q.2.1))) - E₂.emb (g yStar)) + τ • D (s, q.2.1)‖
        ≤ ‖E₂.emb (g (F₁ (s, q.2.1))) - E₂.emb (g yStar)‖ + τ * ‖D (s, q.2.1)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg hτ.1]
      _ < ρ₂ / 4 + 1 * (ρ₂ / 2) := add_lt_add (hF₁_g _)
          (le_of_le_of_eq (mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)) (one_mul _)
            |>.trans_lt (by simpa using hD_norm (s, q.2.1)))
      _ < ρ₂ := by linarith
  let H : CubeI 1 × CubeI m × I → Y₂ := fun q => E₂.ret ⟨Hraw q, hHraw_in q⟩
  let f₀ : CubeI 1 × CubeI m × I → Y₁ := fun q => F₁ (q.1 0, q.2.1)
  have hf₀ : Continuous f₀ :=
    hF₁.comp (((continuous_apply 0).comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))
  obtain ⟨H', hH', hH'0, hH'g⟩ := serre_lift_cup_param hg 1 m f₀ H
    hf₀.continuousOn (E₂.continuous_ret.comp (Continuous.subtype_mk hHraw _))
    (fun q hq => by
      dsimp only [f₀, H]
      have hzero : (if (q.1 0 : ℝ) = 0 then (0 : ℝ) else
          min 1 ((q.2.2 : ℝ) / (q.1 0 : ℝ))) • D (q.1 0, q.2.1) = 0 := by
        rcases hq with ht0 | hxb
        · rw [ht0]; split_ifs <;> simp
        · rw [hD_bdry _ _ hxb, smul_zero]
      have : (⟨Hraw q, hHraw_in q⟩ : E₂.nbhd) =
          ⟨E₂.emb (g (F₁ (q.1 0, q.2.1))), E₂.range_subset ⟨_, rfl⟩⟩ :=
        Subtype.ext (by dsimp only [Hraw]; rw [hzero, add_zero])
      rw [this, E₂.ret_emb])
  -- Evaluate `fk k x = H' (sk k, x, sk k)` and take `k` large by compactness of `CubeI m`!
  let sk : ℕ → I := fun k =>
    ⟨1 / ((k : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
  have hH'00 : ∀ x : CubeI m, H' (fun _ => 0, x, 0) = yStar := fun x => by
    rw [hH'0 _ (Or.inl rfl)]; dsimp [f₀, F₁]
    have : (⟨F₁raw (0, x), hF₁_in (0, x)⟩ : E₁.nbhd) =
        ⟨E₁.emb yStar, E₁.range_subset ⟨yStar, rfl⟩⟩ := Subtype.ext (hF₁raw0 x)
    rw [this, E₁.ret_emb]
  -- Uniform smallness of `‖E₁.emb (H' (s, x, s)) - E₁.emb yStar‖ < ε / 2` for small `s : I`!
  let errMap : I × CubeI m → ℝ :=
    fun p => ‖E₁.emb (H' (fun _ => p.1, p.2, p.1)) - E₁.emb yStar‖
  have herr : Continuous errMap :=
    ((E₁.isEmbedding.continuous.comp (hH'.comp
      ((continuous_pi fun _ => continuous_fst).prodMk
        (continuous_snd.prodMk continuous_fst)))).sub continuous_const).norm
  have hopen_err : IsOpen {p : I × CubeI m | errMap p < ε / 2} :=
    isOpen_lt herr continuous_const
  have hsub_err : ({0} : Set I) ×ˢ (univ : Set (CubeI m)) ⊆ {p | errMap p < ε / 2} := by
    rintro ⟨s, x⟩ ⟨hs, _⟩
    have hs0 : s = 0 := mem_singleton_iff.1 hs
    change ‖E₁.emb (H' (fun _ => s, x, s)) - E₁.emb yStar‖ < ε / 2
    rw [hs0, hH'00 x, sub_self, norm_zero]; exact half_pos hε
  obtain ⟨U_s, V_x, hUs_open, _, h0U, hunivV, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen_err hsub_err
  have hsk_lim : Filter.Tendsto sk Filter.atTop (nhds 0) :=
    tendsto_subtype_rng.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1
    (hsk_lim.eventually (hUs_open.mem_nhds (h0U (mem_singleton 0))))
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1
    (hv1_lim.comp (Filter.tendsto_add_atTop_nat K₀)) (ε / 2) (half_pos hε)
  set k := max N1 N2
  let fk : CubeI m → Y₁ := fun x => H' (fun _ => sk k, x, sk k)
  have hfk_cont : Continuous fk :=
    hH'.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hfk_bdry : ∀ x ∈ Cube.boundary (Fin m), fk x = αn (φ (k + K₀)) x := fun x hx => by
    dsimp only [fk]; rw [hH'0 _ (Or.inr hx)]; dsimp only [f₀, F₁]
    have : (⟨F₁raw (sk k, x), hF₁_in _⟩ : E₁.nbhd) =
        ⟨E₁.emb (αn (φ (k + K₀)) x), E₁.range_subset ⟨_, rfl⟩⟩ :=
      Subtype.ext ((hF₁rawk k x).trans (hΨb k x hx))
    rw [this, E₁.ret_emb]
  have hfk_g : ∀ x : CubeI m, g (fk x) = βn (φ (k + K₀)) x := fun x => by
    dsimp only [fk]; rw [hH'g]; dsimp only [H]
    have hsk_ne : (sk k : ℝ) ≠ 0 := by dsimp [sk]; positivity
    have hF1k : F₁ (sk k, x) = ΦY k x := by
      dsimp only [F₁, ΦY]; congr 1; exact Subtype.ext (hF₁rawk k x)
    have : (⟨Hraw (fun _ => sk k, x, sk k), hHraw_in _⟩ : E₂.nbhd) =
        ⟨E₂.emb (βn (φ (k + K₀)) x), E₂.range_subset ⟨_, rfl⟩⟩ := by
      apply Subtype.ext; dsimp only [Hraw]
      rw [if_neg hsk_ne, div_self hsk_ne, min_self, one_smul, hDk k x, hF1k]
      dsimp only [dk]; abel
    rw [this, E₂.ret_emb]
  have hfk_err : ∀ x : CubeI m, ‖E₁.emb (fk x) - E₁.emb (yn (φ (k + K₀)))‖ < ε := fun x => by
    have h1 : errMap (sk k, x) < ε / 2 :=
      hprod_sub ⟨hN1 k (le_max_left _ _), hunivV (mem_univ x)⟩
    have h2 : ‖E₁.emb (yn (φ (k + K₀))) - E₁.emb yStar‖ < ε / 2 := by
      simpa [dist_eq_norm] using hN2 k (le_max_right _ _)
    have := norm_sub_le_norm_sub_add_norm_sub
      (E₁.emb (fk x)) (E₁.emb yStar) (E₁.emb (yn (φ (k + K₀))))
    rw [norm_sub_rev (E₁.emb yStar)] at this
    change ‖E₁.emb (fk x) - E₁.emb yStar‖ < ε / 2 at h1
    linarith
  obtain ⟨x, hx⟩ := hbad (φ (k + K₀)) fk hfk_cont hfk_bdry hfk_g
  exact not_le_of_gt (hfk_err x) hx

/-! ## Section 4: Local fiberwise slicing on an open neighborhood of the graph -/

/-- A combinatorial cubical grid face in `Fin M → ℝ`: integer base vertex `base` and boolean mask
`free` indicating which coordinates vary over `[base i * h, (base i + 1) * h]`. -/
structure GridFace (M : ℕ) where
  base : Fin M → ℤ
  free : Fin M → Bool
  deriving DecidableEq

def GridFace.dim {M : ℕ} (F : GridFace M) : ℕ :=
  (Finset.univ.filter fun i : Fin M => F.free i = true).card

def GridFace.set {M : ℕ} (h : ℝ) (F : GridFace M) : Set (Fin M → ℝ) :=
  {p | ∀ i : Fin M,
    if F.free i = true then p i ∈ Icc ((F.base i : ℝ) * h) (((F.base i : ℝ) + 1) * h)
    else p i = (F.base i : ℝ) * h}

def GridFace.bdry {M : ℕ} (h : ℝ) (F : GridFace M) : Set (Fin M → ℝ) :=
  {p ∈ F.set h | ∃ i : Fin M, F.free i = true ∧
    (p i = (F.base i : ℝ) * h ∨ p i = ((F.base i : ℝ) + 1) * h)}

lemma GridFace.isClosed_set {M : ℕ} (h : ℝ) (F : GridFace M) : IsClosed (F.set h) := by
  have : F.set h = ⋂ i : Fin M,
      if F.free i = true then
        {p : Fin M → ℝ | (F.base i : ℝ) * h ≤ p i ∧ p i ≤ ((F.base i : ℝ) + 1) * h}
      else {p : Fin M → ℝ | p i = (F.base i : ℝ) * h} := by
    ext p; simp only [GridFace.set, Set.mem_ofPred, mem_iInter]
    exact forall_congr' fun i => by split_ifs <;> simp [mem_Icc]
  rw [this]
  refine isClosed_iInter fun i => ?_
  split_ifs
  · exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  · exact isClosed_eq (continuous_apply i) continuous_const

lemma GridFace.basePt_mem {M : ℕ} {h : ℝ} (hh : 0 < h) (F : GridFace M) :
    (fun i => (F.base i : ℝ) * h) ∈ F.set h := fun i => by
  split_ifs
  · exact ⟨le_rfl, by nlinarith⟩
  · rfl

lemma GridFace.diam_le {M : ℕ} {h : ℝ} (hh : 0 < h) (F : GridFace M)
    {p q : Fin M → ℝ} (hp : p ∈ F.set h) (hq : q ∈ F.set h) : ‖p - q‖ ≤ h := by
  rw [pi_norm_le_iff_of_nonneg hh.le]
  intro i
  have hpi := hp i; have hqi := hq i
  change |p i - q i| ≤ h
  by_cases hf : F.free i = true
  · rw [if_pos hf] at hpi hqi
    exact abs_le.2 ⟨by linarith [hpi.1, hqi.2], by linarith [hpi.2, hqi.1]⟩
  · rw [if_neg hf] at hpi hqi
    rw [hpi, hqi, sub_self, abs_zero]; exact hh.le

/-- If `F₁ ≠ F₂` and `F₂.dim ≤ F₁.dim`, any point of `F₁.set h ∩ F₂.set h` lies in `F₁.bdry h`. -/
lemma GridFace.mem_bdry_of_inter {M : ℕ} {h : ℝ} (hh : 0 < h) {F₁ F₂ : GridFace M}
    (hne : F₁ ≠ F₂) (hdim : F₂.dim ≤ F₁.dim)
    {p : Fin M → ℝ} (h1 : p ∈ F₁.set h) (h2 : p ∈ F₂.set h) :
    p ∈ F₁.bdry h := by
  refine ⟨h1, ?_⟩
  by_contra hnb
  push Not at hnb
  have hint : ∀ i, F₁.free i = true →
      (F₁.base i : ℝ) * h < p i ∧ p i < ((F₁.base i : ℝ) + 1) * h := fun i hi => by
    have hm := h1 i; rw [if_pos hi] at hm
    exact ⟨lt_of_le_of_ne hm.1 (Ne.symm (hnb i hi).1), lt_of_le_of_ne hm.2 (hnb i hi).2⟩
  have hsub : Finset.univ.filter (fun i : Fin M => F₁.free i = true) ⊆
      Finset.univ.filter (fun i : Fin M => F₂.free i = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hf2
    obtain ⟨ha, hb⟩ := hint i hi
    have hm2 := h2 i; rw [if_neg hf2] at hm2; rw [hm2] at ha hb
    have hza : F₁.base i < F₂.base i := by exact_mod_cast (mul_lt_mul_iff_left₀ hh).1 ha
    have hzb : F₂.base i < F₁.base i + 1 := by exact_mod_cast (mul_lt_mul_iff_left₀ hh).1 hb
    omega
  have hfeq := Finset.eq_of_subset_of_card_le hsub hdim
  have hfree : F₁.free = F₂.free := funext fun i => by
    have := Finset.ext_iff.1 hfeq i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    cases h1i : F₁.free i <;> cases h2i : F₂.free i <;> simp_all
  have hbase : F₁.base = F₂.base := funext fun i => by
    by_cases hfi : F₁.free i = true
    · obtain ⟨ha, hb⟩ := hint i hfi
      have hm2 := h2 i; rw [← hfree, if_pos hfi] at hm2
      have hza : F₁.base i < F₂.base i + 1 := by
        exact_mod_cast (mul_lt_mul_iff_left₀ hh).1 (lt_of_lt_of_le ha hm2.2)
      have hzb : F₂.base i < F₁.base i + 1 := by
        exact_mod_cast (mul_lt_mul_iff_left₀ hh).1 (lt_of_le_of_lt hm2.1 hb)
      omega
    · have hm1 := h1 i; have hm2 := h2 i
      rw [if_neg hfi] at hm1; rw [← hfree, if_neg hfi] at hm2
      have : (F₁.base i : ℝ) = F₂.base i := mul_right_cancel₀ hh.ne' (hm1.symm.trans hm2)
      exact_mod_cast this
  apply hne
  cases F₁; cases F₂; simp_all

/-- Affine parametrization `CubeI F.dim ≃ F.set h` sending `Cube.boundary (Fin F.dim)` onto `F.bdry h`. -/
lemma GridFace.param {M : ℕ} {h : ℝ} (hh : 0 < h) (F : GridFace M) :
    ∃ (toSet : CubeI F.dim → Fin M → ℝ) (fromSet : (Fin M → ℝ) → CubeI F.dim),
      Continuous toSet ∧ Continuous fromSet ∧
      (∀ x, toSet x ∈ F.set h) ∧
      (∀ p ∈ F.set h, toSet (fromSet p) = p) ∧
      (∀ x, fromSet (toSet x) = x) ∧
      (∀ x, x ∈ Cube.boundary (Fin F.dim) ↔ toSet x ∈ F.bdry h) := by
  let S := Finset.univ.filter fun i : Fin M => F.free i = true
  let e : Fin F.dim ≃ S := S.equivFin.symm
  let toSet : CubeI F.dim → Fin M → ℝ := fun x i =>
    if hi : F.free i = true then
      ((F.base i : ℝ) + (x (e.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩) : ℝ)) * h
    else (F.base i : ℝ) * h
  let fromSet : (Fin M → ℝ) → CubeI F.dim := fun p j =>
    let i : Fin M := (e j).1
    realClampI (p i / h - (F.base i : ℝ))
  have hto : Continuous toSet := continuous_pi fun i => by
    dsimp only [toSet]
    split_ifs with hi
    · exact (continuous_const.add (continuous_subtype_val.comp (continuous_apply _))).mul
        continuous_const
    · exact continuous_const
  have hfrom : Continuous fromSet := continuous_pi fun j =>
    have hcoord : Continuous (fun p : Fin M → ℝ => p (e j).1) := continuous_apply (e j).1
    continuous_realClampI.comp ((hcoord.div_const h).sub continuous_const)
  have hmem : ∀ x, toSet x ∈ F.set h := fun x i => by
    dsimp only [toSet]
    split_ifs with hi
    · set t := x (e.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
      exact ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
    · rfl
  have htf : ∀ p ∈ F.set h, toSet (fromSet p) = p := fun p hp => funext fun i => by
    have hpi := hp i
    dsimp only [toSet, fromSet]
    split_ifs with hi
    · rw [if_pos hi] at hpi
      rw [Equiv.apply_symm_apply]
      have h0 : 0 ≤ p i / h - (F.base i : ℝ) := by
        rw [sub_nonneg, le_div_iff₀ hh]; exact hpi.1
      have h1 : p i / h - (F.base i : ℝ) ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hh]; linarith [hpi.2]
      rw [realClampI_eq h0 h1]; field_simp; ring
    · rw [if_neg hi] at hpi; exact hpi.symm
  have hft : ∀ x, fromSet (toSet x) = x := fun x => funext fun j => by
    apply Subtype.ext
    dsimp only [fromSet, toSet]
    have hi : F.free (e j).1 = true := (Finset.mem_filter.1 (e j).2).2
    rw [dif_pos hi]
    have heq : (⟨(e j).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩ : S) = e j :=
      Subtype.ext rfl
    rw [heq, Equiv.symm_apply_apply]
    have : (((F.base (e j).1 : ℝ) + (x j : ℝ)) * h) / h - (F.base (e j).1 : ℝ) = (x j : ℝ) := by
      field_simp; ring
    rw [this]; exact realClampI_eq (x j).2.1 (x j).2.2
  have hbd : ∀ x, x ∈ Cube.boundary (Fin F.dim) ↔ toSet x ∈ F.bdry h := fun x => by
    simp only [Cube.boundary, GridFace.bdry, Set.mem_ofPred]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨hmem x, (e j).1, (Finset.mem_filter.1 (e j).2).2, ?_⟩
      have hi : F.free (e j).1 = true := (Finset.mem_filter.1 (e j).2).2
      dsimp only [toSet]; rw [dif_pos hi, Equiv.symm_apply_apply]
      rcases hj with h0 | h1
      · left; rw [h0]; simp
      · right; rw [h1]; simp
    · rintro ⟨_, i, hi, h01⟩
      let j := e.symm ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
      refine ⟨j, ?_⟩
      dsimp only [toSet] at h01; rw [dif_pos hi] at h01
      rcases h01 with h0 | h1
      · left; apply Subtype.ext
        have := mul_right_cancel₀ hh.ne' h0; change (x j : ℝ) = 0; linarith
      · right; apply Subtype.ext
        have := mul_right_cancel₀ hh.ne' h1; change (x j : ℝ) = 1; linarith
  exact ⟨toSet, fromSet, hto, hfrom, hmem, htf, hft, hbd⟩

/-- Finite set of all subfaces of a top cube `c : Fin M → ℤ`. -/
def cubeSubfaces {M : ℕ} (c : Fin M → ℤ) : Finset (GridFace M) :=
  (Finset.univ : Finset (Fin M → Bool × Bool)).image fun m =>
    { base := fun i => if (m i).1 = true then c i else if (m i).2 = true then c i + 1 else c i
      free := fun i => (m i).1 }

def facesOf {M : ℕ} (B : Finset (Fin M → ℤ)) (d : ℕ) : Finset (GridFace M) :=
  (B.biUnion cubeSubfaces).filter fun F => F.dim = d

def topCube {M : ℕ} (h : ℝ) (c : Fin M → ℤ) : Set (Fin M → ℝ) :=
  (GridFace.mk c (fun _ => true)).set h

def gridSkel {M : ℕ} (h : ℝ) (B : Finset (Fin M → ℤ)) (d : ℕ) : Set (Fin M → ℝ) :=
  ⋃ (m ≤ d) (F ∈ facesOf B m), F.set h

lemma isClosed_gridSkel {M : ℕ} (h : ℝ) (B : Finset (Fin M → ℤ)) (d : ℕ) :
    IsClosed (gridSkel h B d) := by
  have : gridSkel h B d =
      ⋃ m ∈ Finset.range (d + 1), ⋃ F ∈ facesOf B m, F.set h := by
    ext p; simp [gridSkel]
  rw [this]
  exact (Finset.range (d + 1)).finite_toSet.isClosed_biUnion fun m _ =>
    (facesOf B m).finite_toSet.isClosed_biUnion fun F _ => F.isClosed_set h

lemma gridSkel_top_pos {M : ℕ} {h : ℝ} (hh : 0 < h) (B : Finset (Fin M → ℤ)) :
    gridSkel h B M = ⋃ c ∈ B, topCube h c := by
  ext p
  simp only [gridSkel, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨m, _, F, hF, hp⟩
    simp only [facesOf, cubeSubfaces, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and] at hF
    obtain ⟨⟨c, hc, mask, rfl⟩, _⟩ := hF
    refine ⟨c, hc, fun i => ?_⟩
    have hpi := hp i; dsimp only at hpi ⊢
    rw [if_pos rfl]
    by_cases h1 : (mask i).1 = true
    · rw [if_pos h1] at hpi; simpa [h1] using hpi
    · rw [if_neg h1, if_neg h1] at hpi
      by_cases h2 : (mask i).2 = true
      · rw [if_pos h2] at hpi; push_cast at hpi; rw [hpi]; exact ⟨by nlinarith, le_rfl⟩
      · rw [if_neg h2] at hpi; rw [hpi]; exact ⟨le_rfl, by nlinarith⟩
  · rintro ⟨c, hc, hp⟩
    refine ⟨M, le_rfl, ⟨c, fun _ => true⟩, ?_, hp⟩
    simp only [facesOf, cubeSubfaces, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨c, hc, fun _ => (true, false), rfl⟩, ?_⟩
    change (Finset.univ.filter fun _ : Fin M => true = true).card = M
    rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]

lemma bdry_subset_gridSkel {M : ℕ} {h : ℝ} {B : Finset (Fin M → ℤ)} {d : ℕ}
    {F : GridFace M} (hF : F ∈ facesOf B (d + 1)) :
    F.bdry h ⊆ gridSkel h B d := by
  rintro p ⟨hp, i₀, hi₀, h01⟩
  simp only [facesOf, cubeSubfaces, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_univ, true_and] at hF
  obtain ⟨⟨c, hc, mask, hmask⟩, hdim⟩ := hF
  have hmask_i0 : (mask i₀).1 = true := by
    have : F.free i₀ = (mask i₀).1 := by rw [← hmask]
    rwa [← this]
  have hbase_i0 : F.base i₀ = c i₀ := by
    have := congr_fun (congr_arg GridFace.base hmask) i₀
    dsimp only at this; rw [if_pos hmask_i0] at this; exact this.symm
  let b2 : Bool := decide (p i₀ ≠ (c i₀ : ℝ) * h)
  let mask' : Fin M → Bool × Bool := Function.update mask i₀ (false, b2)
  let F' : GridFace M :=
    { base := fun i => if (mask' i).1 = true then c i
        else if (mask' i).2 = true then c i + 1 else c i
      free := fun i => (mask' i).1 }
  have hF'_dim : F'.dim = d := by
    have hset : Finset.univ.filter (fun i : Fin M => F'.free i = true) =
        (Finset.univ.filter (fun i : Fin M => F.free i = true)).erase i₀ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, F', mask']
      by_cases hi : i = i₀
      · subst hi; simp
      · simp [hi, ← hmask]
    change (Finset.univ.filter fun i : Fin M => F'.free i = true).card = d
    have hmem0 : i₀ ∈ Finset.univ.filter (fun i : Fin M => F.free i = true) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
    rw [hset, Finset.card_erase_of_mem hmem0]; change F.dim - 1 = d; rw [hdim]
    omega
  refine mem_iUnion₂.2 ⟨d, le_rfl, mem_iUnion₂.2 ⟨F', ?_, ?_⟩⟩
  · simp only [facesOf, cubeSubfaces, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨c, hc, mask', rfl⟩, hF'_dim⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi
      have hf' : F'.free i = false := by simp [F', mask']
      have hb' : F'.base i = if b2 = true then c i + 1 else c i := by simp [F', mask']
      rw [hf', if_neg Bool.false_ne_true, hb']
      rw [hbase_i0] at h01
      rcases h01 with h0 | h1
      · have hb : b2 = false := decide_eq_false (not_not.2 h0)
        have hval : (if b2 = true then c i + 1 else c i) = c i := if_neg (by rw [hb]; exact Bool.false_ne_true)
        rw [hval]; exact h0
      · by_cases heq : p i = (c i : ℝ) * h
        · have hb : b2 = false := decide_eq_false (not_not.2 heq)
          have hval : (if b2 = true then c i + 1 else c i) = c i := if_neg (by rw [hb]; exact Bool.false_ne_true)
          rw [hval]; exact heq
        · have hb : b2 = true := decide_eq_true heq
          have hval : (if b2 = true then c i + 1 else c i) = c i + 1 := if_pos hb
          rw [hval]; push_cast; exact h1
    · have h1 : F'.free i = F.free i := by rw [← hmask]; dsimp only [F', mask']; rw [Function.update_of_ne hi]
      have h2 : F'.base i = F.base i := by rw [← hmask]; dsimp only [F', mask']; simp only [Function.update_of_ne hi]
      simpa [h1, h2] using hp i

lemma gridSkel_succ {M : ℕ} (h : ℝ) (B : Finset (Fin M → ℤ)) (d : ℕ) :
    gridSkel h B (d + 1) = gridSkel h B d ∪ ⋃ F ∈ facesOf B (d + 1), F.set h := by
  ext p; simp only [gridSkel, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨m, hm, F, hF, hp⟩
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact Or.inl ⟨m, Nat.le_of_lt_succ hlt, F, hF, hp⟩
    · exact Or.inr ⟨F, hF, hp⟩
  · rintro (⟨m, hm, F, hF, hp⟩ | ⟨F, hF, hp⟩)
    · exact ⟨m, Nat.le_succ_of_le hm, F, hF, hp⟩
    · exact ⟨d + 1, le_rfl, F, hF, hp⟩

lemma gridSkel_mono {M : ℕ} (h : ℝ) (B : Finset (Fin M → ℤ)) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) :
    gridSkel h B d₁ ⊆ gridSkel h B d₂ := by
  rintro p hp
  simp only [gridSkel, mem_iUnion, exists_prop] at hp ⊢
  obtain ⟨m, hm, F, hF, hp⟩ := hp
  exact ⟨m, le_trans hm hle, F, hF, hp⟩

lemma floor_mem_topCube {M : ℕ} {h : ℝ} (hh : 0 < h) (p : Fin M → ℝ) :
    p ∈ topCube h (fun i => Int.floor (p i / h)) := fun i => by
  rw [if_pos rfl]
  exact ⟨(le_div_iff₀ hh).1 (Int.floor_le (p i / h)),
    (div_le_iff₀ hh).1 (Int.lt_floor_add_one (p i / h)).le⟩

/-- Local fiberwise slicing theorem: for any Serre fibration `g : Y₁ → Y₂` between compact ENRs,
there exist an open neighborhood `O ⊆ Y₁ × Y₂` of the graph `{(y, g y)}` and a continuous map
`σ : O → Y₁` with `g (σ (y, z)) = z` and `σ (y, g y) = y`. -/
lemma exists_local_slicing {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [Nonempty Y₁]
    (E₁ : CompactENR Y₁) (E₂ : CompactENR Y₂)
    {g : Y₁ → Y₂} (hg : IsSerreFibration g) :
    ∃ (O : Set (Y₁ × Y₂)) (hO_diag : ∀ y : Y₁, (y, g y) ∈ O), IsOpen O ∧
      ∃ σ : O → Y₁, Continuous σ ∧
        (∀ q : O, g (σ q) = q.1.2) ∧
        ∀ y : Y₁, σ ⟨(y, g y), hO_diag y⟩ = y := by
  classical
  set M := E₁.dim + E₂.dim
  let proj₁ : (Fin M → ℝ) → (Fin E₁.dim → ℝ) := fun p i => p (Fin.castAdd E₂.dim i)
  let proj₂ : (Fin M → ℝ) → (Fin E₂.dim → ℝ) := fun p j => p (Fin.natAdd E₁.dim j)
  let pairM : (Fin E₁.dim → ℝ) → (Fin E₂.dim → ℝ) → (Fin M → ℝ) := Fin.addCases
  have hproj₁ : Continuous proj₁ := continuous_pi fun i => continuous_apply _
  have hproj₂ : Continuous proj₂ := continuous_pi fun j => continuous_apply _
  have hpairM : Continuous (fun q : (Fin E₁.dim → ℝ) × (Fin E₂.dim → ℝ) => pairM q.1 q.2) :=
    continuous_pi fun k => Fin.addCases
      (fun i => ((continuous_apply i).comp continuous_fst).congr fun q => by simp [pairM])
      (fun j => ((continuous_apply j).comp continuous_snd).congr fun q => by simp [pairM]) k
  have hproj₁_norm : ∀ p q : Fin M → ℝ, ‖proj₁ p - proj₁ q‖ ≤ ‖p - q‖ := fun p q =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (p - q) _
  have hproj₂_norm : ∀ p q : Fin M → ℝ, ‖proj₂ p - proj₂ q‖ ≤ ‖p - q‖ := fun p q =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm (p - q) _
  let gr : Y₁ → (Fin M → ℝ) := fun y => pairM (E₁.emb y) (E₂.emb (g y))
  have hgr_cont : Continuous gr :=
    hpairM.comp (E₁.isEmbedding.continuous.prodMk (E₂.isEmbedding.continuous.comp hg.1))
  have hproj₁_gr : ∀ y, proj₁ (gr y) = E₁.emb y := fun y => funext fun i => by simp [proj₁, gr, pairM]
  have hproj₂_gr : ∀ y, proj₂ (gr y) = E₂.emb (g y) := fun y => funext fun j => by simp [proj₂, gr, pairM]
  have hY₁_comp : IsCompact (univ : Set Y₁) :=
    E₁.isEmbedding.isCompact_iff.2 (by simpa using E₁.isCompact_range)
  have : CompactSpace Y₁ := isCompact_univ_iff.1 hY₁_comp
  let E₀ : Set (Fin M → ℝ) := range gr
  have hE₀_comp : IsCompact E₀ := isCompact_range hgr_cont
  obtain ⟨y_inh⟩ := ‹Nonempty Y₁›
  have hE₀_ne : E₀.Nonempty := ⟨gr y_inh, y_inh, rfl⟩
  -- Safety radius `2 * ρ₂` around `range E₂.emb` inside `E₂.nbhd`, plus uniform continuity of
  -- `E₂.emb ∘ E₂.ret` on the compact set `K₂ = {u | infDist u (range E₂.emb) ≤ ρ₂}`!
  obtain ⟨ε₂, hε₂, hε₂_sub⟩ :=
    E₂.isCompact_range.exists_thickening_subset_open E₂.isOpen_nbhd E₂.range_subset
  set ρ₂ := ε₂ / 2
  have hρ₂ : 0 < ρ₂ := half_pos hε₂
  have hK₂_sub : cthickening ρ₂ (range E₂.emb) ⊆ E₂.nbhd :=
    (cthickening_subset_thickening' hε₂ (half_lt_self hε₂) (range E₂.emb)).trans hε₂_sub
  have hK₂_comp : IsCompact (cthickening ρ₂ (range E₂.emb)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_cthickening E₂.isCompact_range.isBounded.cthickening
  let baseMap : (Fin M → ℝ) → Y₂ := fun p =>
    if hp : proj₂ p ∈ E₂.nbhd then E₂.ret ⟨proj₂ p, hp⟩ else g y_inh
  have hproj₂_in : ∀ {p : Fin M → ℝ}, infDist p E₀ ≤ ρ₂ →
      proj₂ p ∈ cthickening ρ₂ (range E₂.emb) := fun {p} hp => by
    obtain ⟨q, ⟨y, rfl⟩, hdist⟩ := hE₀_comp.exists_infDist_eq_dist hE₀_ne p
    refine Metric.mem_cthickening_of_dist_le (proj₂ p) (E₂.emb (g y)) ρ₂ (range E₂.emb)
      ⟨g y, rfl⟩ ?_
    rw [← hproj₂_gr y, dist_eq_norm]
    exact (hproj₂_norm p (gr y)).trans (by rw [← dist_eq_norm, ← hdist]; exact hp)
  have hbase_cont : ContinuousOn baseMap {p : Fin M → ℝ | proj₂ p ∈ E₂.nbhd} := by
    intro p (hp : proj₂ p ∈ E₂.nbhd)
    have hg1 : Continuous (fun q : {q : Fin M → ℝ | proj₂ q ∈ E₂.nbhd} =>
        E₂.ret ⟨proj₂ q.1, q.2⟩) :=
      E₂.continuous_ret.comp (Continuous.subtype_mk (hproj₂.comp continuous_subtype_val) _)
    have ho : IsOpen {q : Fin M → ℝ | proj₂ q ∈ E₂.nbhd} := E₂.isOpen_nbhd.preimage hproj₂
    have hca : ContinuousAt (fun q : {q : Fin M → ℝ | proj₂ q ∈ E₂.nbhd} => baseMap q.1) ⟨p, hp⟩ :=
      (hg1.congr fun q => by
        dsimp only [baseMap]; split_ifs with h
        · rfl
        · exact (h q.2).elim).continuousAt
    have hnh : Filter.map (Subtype.val : {q : Fin M → ℝ | proj₂ q ∈ E₂.nbhd} → Fin M → ℝ)
        (nhds ⟨p, hp⟩) = nhds p := ho.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨p, hp⟩
    have hca' : ContinuousAt baseMap p := by
      rw [ContinuousAt, ← hnh, Filter.tendsto_map'_iff]; exact hca
    exact hca'.continuousWithinAt
  have hbase_mod : ∀ η > 0, ∃ γ ∈ Ioo (0 : ℝ) ρ₂,
      ∀ (p : Fin M → ℝ) (y : Y₁), ‖p - gr y‖ < γ →
        proj₂ p ∈ E₂.nbhd ∧ ‖E₂.emb (baseMap p) - E₂.emb (g y)‖ < η := by
    intro η hη
    let fK₂ : (Fin E₂.dim → ℝ) → (Fin E₂.dim → ℝ) := fun u =>
      if hu : u ∈ E₂.nbhd then E₂.emb (E₂.ret ⟨u, hu⟩) else 0
    have hfK₂ : ContinuousOn fK₂ (cthickening ρ₂ (range E₂.emb)) := by
      intro u hu
      have huN : u ∈ E₂.nbhd := hK₂_sub hu
      have hg1 : Continuous (fun w : E₂.nbhd => E₂.emb (E₂.ret w)) :=
        E₂.isEmbedding.continuous.comp E₂.continuous_ret
      have hca : ContinuousAt (fun w : E₂.nbhd => fK₂ w.1) ⟨u, huN⟩ :=
        (hg1.congr fun w => by change _ = if h : w.1 ∈ E₂.nbhd then _ else _; rw [dif_pos w.2]).continuousAt
      have hnh : Filter.map (Subtype.val : E₂.nbhd → Fin E₂.dim → ℝ) (nhds ⟨u, huN⟩) = nhds u :=
        E₂.isOpen_nbhd.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨u, huN⟩
      have hca' : ContinuousAt fK₂ u := by
        rw [ContinuousAt, ← hnh, Filter.tendsto_map'_iff]; exact hca
      exact hca'.continuousWithinAt
    obtain ⟨γ₀, hγ₀, huc⟩ := Metric.uniformContinuousOn_iff.1
      (hK₂_comp.uniformContinuousOn_of_continuous hfK₂) η hη
    refine ⟨min γ₀ (ρ₂ / 2), ⟨lt_min hγ₀ (half_pos hρ₂),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ₂)⟩, fun p y hpy => ?_⟩
    have hgy_mem : gr y ∈ E₀ := ⟨y, rfl⟩
    have hd : infDist p E₀ ≤ ρ₂ :=
      (infDist_le_dist_of_mem hgy_mem).trans (by
        rw [dist_eq_norm]; linarith [lt_of_lt_of_le hpy (min_le_right _ _)])
    have hpK : proj₂ p ∈ cthickening ρ₂ (range E₂.emb) := hproj₂_in hd
    have hyK : E₂.emb (g y) ∈ cthickening ρ₂ (range E₂.emb) :=
      self_subset_cthickening _ ⟨g y, rfl⟩
    have hpN : proj₂ p ∈ E₂.nbhd := hK₂_sub hpK
    refine ⟨hpN, ?_⟩
    have hdist : dist (proj₂ p) (E₂.emb (g y)) < γ₀ := by
      rw [← hproj₂_gr y, dist_eq_norm]
      exact lt_of_le_of_lt (hproj₂_norm p (gr y)) (lt_of_lt_of_le hpy (min_le_left _ _))
    have := huc (proj₂ p) hpK (E₂.emb (g y)) hyK hdist
    have h1 : fK₂ (proj₂ p) = E₂.emb (baseMap p) := by simp [fK₂, baseMap, dif_pos hpN]
    have h2 : fK₂ (E₂.emb (g y)) = E₂.emb (g y) := by
      simp [fK₂, dif_pos (E₂.range_subset ⟨g y, rfl⟩), E₂.ret_emb]
    rwa [h1, h2, dist_eq_norm] at this
  -- Step 4a: Grid skeleton filling `grid_fill` by induction on `d = 0..M`.
  have hgrid_fill : ∀ (d : ℕ), ∀ ε > 0, ∃ δ ∈ Ioo (0 : ℝ) ρ₂,
      ∀ (h : ℝ), 0 < h → h < δ → ∀ (B : Finset (Fin M → ℤ)),
      (∀ p ∈ gridSkel h B d, infDist p E₀ < δ) →
      ∃ σ : (Fin M → ℝ) → Y₁,
        ContinuousOn σ (gridSkel h B d) ∧
        (∀ p ∈ gridSkel h B d, g (σ p) = baseMap p) ∧
        ∀ p ∈ gridSkel h B d, ‖E₁.emb (σ p) - proj₁ p‖ < ε := by
    intro d
    induction d with
    | zero =>
      intro ε hε
      obtain ⟨η₁, hη₁, hlift⟩ := small_lift_point E₁ E₂ hg (half_pos hε)
      obtain ⟨γ, ⟨hγ0, hγρ⟩, hmod⟩ := hbase_mod η₁ hη₁
      set δ := min γ (ε / 2)
      refine ⟨δ, ⟨lt_min hγ0 (half_pos hε), lt_of_le_of_lt (min_le_left _ _) hγρ⟩,
        fun h hh _ B hnear => ?_⟩
      have hpick : ∀ p : Fin M → ℝ, p ∈ gridSkel h B 0 →
          ∃ y' : Y₁, g y' = baseMap p ∧ ‖E₁.emb y' - proj₁ p‖ < ε := fun p hp => by
        obtain ⟨_, ⟨y, rfl⟩, hdist⟩ := hE₀_comp.exists_infDist_eq_dist hE₀_ne p
        have hpy : ‖p - gr y‖ < δ := by rw [← dist_eq_norm, ← hdist]; exact hnear p hp
        have hbm := (hmod p y (lt_of_lt_of_le hpy (min_le_left _ _))).2
        obtain ⟨y', hy'g, hy'n⟩ := hlift y (baseMap p) hbm
        refine ⟨y', hy'g, ?_⟩
        calc ‖E₁.emb y' - proj₁ p‖
            ≤ ‖E₁.emb y' - E₁.emb y‖ + ‖E₁.emb y - proj₁ p‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add hy'n (by
              rw [norm_sub_rev, ← hproj₁_gr y]
              exact lt_of_le_of_lt (hproj₁_norm p (gr y)) (lt_of_lt_of_le hpy (min_le_right _ _)))
          _ = ε := add_halves ε
      let σ : (Fin M → ℝ) → Y₁ := fun p =>
        if hp : p ∈ gridSkel h B 0 then (hpick p hp).choose else y_inh
      have hfin : (gridSkel h B 0).Finite := by
        have hsub : gridSkel h B 0 ⊆ ↑((facesOf B 0).image fun F => fun i => (F.base i : ℝ) * h) := by
          intro p hp
          simp only [gridSkel, Nat.le_zero, mem_iUnion, exists_prop, exists_eq_left] at hp
          obtain ⟨F, hF, hpF⟩ := hp
          have hdim0 : F.dim = 0 := (Finset.mem_filter.1 hF).2
          have hfree0 : ∀ i, F.free i ≠ true := fun i hi => by
            have : 0 < F.dim := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
            omega
          simp only [Finset.coe_image, mem_image, Finset.mem_coe]
          refine ⟨F, hF, funext fun i => ?_⟩
          have hpi := hpF i; rw [if_neg (hfree0 i)] at hpi; exact hpi.symm
        exact (Finset.finite_toSet _).subset hsub
      have hcont : ContinuousOn σ (gridSkel h B 0) :=
        continuousOn_of_finset_closed (F := hfin.toFinset) (C := fun q => {q})
          (fun _ _ => isClosed_singleton)
          (fun p hp => mem_iUnion₂.2 ⟨p, hfin.mem_toFinset.2 hp, mem_singleton p⟩)
          (fun _ _ => continuousOn_singleton _ _)
      exact ⟨σ, hcont,
        fun p hp => by dsimp [σ]; rw [dif_pos hp]; exact (hpick p hp).choose_spec.1,
        fun p hp => by dsimp [σ]; rw [dif_pos hp]; exact (hpick p hp).choose_spec.2⟩
    | succ d ih =>
      intro ε hε
      obtain ⟨η₁, hη₁, hfill⟩ := small_fill_cube E₁ E₂ hg d (half_pos hε)
      obtain ⟨γ, ⟨hγ0, hγρ⟩, hmod⟩ := hbase_mod η₁ hη₁
      set η₂ := min (γ / 2) (min (ε / 4) (η₁ / 3))
      have hη₂ : 0 < η₂ := lt_min (half_pos hγ0) (lt_min (by positivity) (by positivity))
      obtain ⟨δ₀, ⟨hδ₀, hδ₀ρ⟩, hih⟩ := ih (min (η₁ / 3) ε) (lt_min (by positivity) hε)
      set δ := min δ₀ η₂
      refine ⟨δ, ⟨lt_min hδ₀ hη₂, lt_of_le_of_lt (min_le_left _ _) hδ₀ρ⟩,
        fun h hh hhδ B hnear => ?_⟩
      obtain ⟨σ₀, hσ₀c, hσ₀g, hσ₀e⟩ := hih h hh (lt_of_lt_of_le hhδ (min_le_left _ _)) B
        (fun p hp => lt_of_lt_of_le (hnear p (gridSkel_mono h B (Nat.le_succ d) hp))
          (min_le_left _ _))
      -- Fill every `(d + 1)`-face `F ∈ facesOf B (d + 1)` independently!
      have hface : ∀ F ∈ facesOf B (d + 1), ∃ fF : (Fin M → ℝ) → Y₁,
          ContinuousOn fF (F.set h) ∧
          (∀ p ∈ F.bdry h, fF p = σ₀ p) ∧
          (∀ p ∈ F.set h, g (fF p) = baseMap p) ∧
          ∀ p ∈ F.set h, ‖E₁.emb (fF p) - proj₁ p‖ < ε := by
        intro F hF
        have hFdim : F.dim = d + 1 := (Finset.mem_filter.1 hF).2
        let p₀ : Fin M → ℝ := fun i => (F.base i : ℝ) * h
        have hp₀F : p₀ ∈ F.set h := F.basePt_mem hh
        have hp₀S : p₀ ∈ gridSkel h B (d + 1) := by
          rw [gridSkel_succ]; exact Or.inr (mem_iUnion₂.2 ⟨F, hF, hp₀F⟩)
        obtain ⟨_, ⟨y₀, rfl⟩, hdist⟩ := hE₀_comp.exists_infDist_eq_dist hE₀_ne p₀
        have hp₀y : ‖p₀ - gr y₀‖ < η₂ :=
          lt_of_lt_of_le (by rw [← dist_eq_norm, ← hdist]; exact hnear p₀ hp₀S) (min_le_right _ _)
        have hpy_all : ∀ p ∈ F.set h, ‖p - gr y₀‖ < 2 * η₂ := fun p hp => by
          have hd1 : ‖p - p₀‖ ≤ h := F.diam_le hh hp hp₀F
          have hh2 : h < η₂ := lt_of_lt_of_le hhδ (min_le_right _ _)
          have := norm_sub_le_norm_sub_add_norm_sub p p₀ (gr y₀)
          linarith
        obtain ⟨toS, fromS, htoS, hfromS, hto_mem, htf, _, hbd_iff⟩ := F.param hh
        let eC : CubeI (d + 1) → CubeI F.dim := fun x j => x (Fin.cast hFdim j)
        let eCi : CubeI F.dim → CubeI (d + 1) := fun x j => x (Fin.cast hFdim.symm j)
        have heC : Continuous eC := continuous_pi fun j => continuous_apply _
        have heCi : Continuous eCi := continuous_pi fun j => continuous_apply _
        have heC_left : ∀ x, eC (eCi x) = x := fun x => funext fun j => by simp [eC, eCi]
        have heC_bd : ∀ x, x ∈ Cube.boundary (Fin (d + 1)) ↔ eC x ∈ Cube.boundary (Fin F.dim) := fun x => by
          simp only [Cube.boundary, Set.mem_ofPred, eC]
          exact ⟨fun ⟨j, hj⟩ => ⟨Fin.cast hFdim.symm j, by simpa using hj⟩,
            fun ⟨j, hj⟩ => ⟨Fin.cast hFdim j, hj⟩⟩
        have hbd_sub : ∀ x ∈ Cube.boundary (Fin (d + 1)), toS (eC x) ∈ gridSkel h B d :=
          fun x hx => bdry_subset_gridSkel hF ((hbd_iff _).1 ((heC_bd x).1 hx))
        have h2η_γ : 2 * η₂ ≤ γ := by have := min_le_left (γ / 2) (min (ε / 4) (η₁ / 3)); linarith
        have h2η_ε : 2 * η₂ ≤ ε / 2 := by
          have := le_trans (min_le_right (γ / 2) (min (ε / 4) (η₁ / 3))) (min_le_left (ε / 4) (η₁ / 3))
          change η₂ ≤ ε / 4 at this; linarith
        have h2η_η1 : 2 * η₂ ≤ 2 * (η₁ / 3) := by
          have := le_trans (min_le_right (γ / 2) (min (ε / 4) (η₁ / 3))) (min_le_right (ε / 4) (η₁ / 3))
          change η₂ ≤ η₁ / 3 at this; linarith
        obtain ⟨f, hfc, hfb, hfg, hfe⟩ := hfill y₀
          (fun x => σ₀ (toS (eC x))) (fun x => baseMap (toS (eC x)))
          (hσ₀c.comp (htoS.comp heC).continuousOn hbd_sub)
          (hbase_cont.comp_continuous (htoS.comp heC) fun x =>
            (hmod _ y₀ (lt_of_lt_of_le (hpy_all _ (hto_mem _)) h2η_γ)).1)
          (fun x hx => hσ₀g _ (hbd_sub x hx))
          (fun x hx => by
            set p := toS (eC x)
            have h1 := lt_of_lt_of_le (hσ₀e p (hbd_sub x hx)) (min_le_left _ _)
            have h2 : ‖proj₁ p - E₁.emb y₀‖ < 2 * η₂ := by
              rw [← hproj₁_gr y₀]; exact lt_of_le_of_lt (hproj₁_norm p (gr y₀)) (hpy_all p (hto_mem _))
            have := norm_sub_le_norm_sub_add_norm_sub (E₁.emb (σ₀ p)) (proj₁ p) (E₁.emb y₀)
            linarith)
          (fun x => (hmod _ y₀ (lt_of_lt_of_le (hpy_all _ (hto_mem _)) h2η_γ)).2)
        refine ⟨fun p => f (eCi (fromS p)),
          (hfc.comp (heCi.comp hfromS)).continuousOn,
          fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
        · have hxb : eCi (fromS p) ∈ Cube.boundary (Fin (d + 1)) := by
            rw [heC_bd, heC_left, hbd_iff, htf p hp.1]; exact hp
          change f (eCi (fromS p)) = σ₀ p; rw [hfb _ hxb, heC_left, htf p hp.1]
        · change g (f (eCi (fromS p))) = baseMap p; rw [hfg, heC_left, htf p hp]
        · have h1 := hfe (eCi (fromS p))
          have h2 : ‖E₁.emb y₀ - proj₁ p‖ < 2 * η₂ := by
            rw [norm_sub_rev, ← hproj₁_gr y₀]
            exact lt_of_le_of_lt (hproj₁_norm p (gr y₀)) (hpy_all p hp)
          have := norm_sub_le_norm_sub_add_norm_sub (E₁.emb (f (eCi (fromS p)))) (E₁.emb y₀) (proj₁ p)
          linarith
      let σ₁ : (Fin M → ℝ) → Y₁ := fun p =>
        if p ∈ gridSkel h B d then σ₀ p
        else if hex : ∃ F, ∃ hF : F ∈ facesOf B (d + 1), p ∈ F.set h then
          (hface hex.choose hex.choose_spec.choose).choose p
        else y_inh
      have hσ₁_sk : ∀ p ∈ gridSkel h B d, σ₁ p = σ₀ p := fun p hp => if_pos hp
      have hσ₁_F : ∀ F (hF : F ∈ facesOf B (d + 1)), ∀ p ∈ F.set h,
          σ₁ p = (hface F hF).choose p := fun F hF p hp => by
        dsimp only [σ₁]
        by_cases hsk : p ∈ gridSkel h B d
        · rw [if_pos hsk]
          simp only [gridSkel, mem_iUnion, exists_prop] at hsk
          obtain ⟨m, hm, F', hF', hp'⟩ := hsk
          have hFd : F.dim = d + 1 := (Finset.mem_filter.1 hF).2
          have hF'd : F'.dim = m := (Finset.mem_filter.1 hF').2
          have hne : F ≠ F' := fun heq => by rw [heq, hF'd] at hFd; omega
          have hpb : p ∈ F.bdry h := F.mem_bdry_of_inter hh hne (by omega) hp hp'
          exact ((hface F hF).choose_spec.2.1 p hpb).symm
        · have hex : ∃ F₁, ∃ hF₁ : F₁ ∈ facesOf B (d + 1), p ∈ F₁.set h := ⟨F, hF, hp⟩
          rw [if_neg hsk, dif_pos hex]
          by_cases heq : hex.choose = F
          · subst heq; rfl
          · exfalso; apply hsk
            apply bdry_subset_gridSkel hF
            refine F.mem_bdry_of_inter hh (Ne.symm heq) ?_ hp hex.choose_spec.choose_spec
            rw [(Finset.mem_filter.1 hF).2, (Finset.mem_filter.1 hex.choose_spec.choose).2]
      have hσ₁_cont : ContinuousOn σ₁ (gridSkel h B (d + 1)) := by
        rw [gridSkel_succ]
        refine continuousOn_union_closed (isClosed_gridSkel h B d)
          ((facesOf B (d + 1)).finite_toSet.isClosed_biUnion fun F _ => F.isClosed_set h)
          Subset.rfl (hσ₀c.congr hσ₁_sk) ?_
        exact continuousOn_of_finset_closed (F := facesOf B (d + 1)) (C := fun F => F.set h)
          (fun F _ => F.isClosed_set h) Subset.rfl
          (fun F hF => (hface F hF).choose_spec.1.congr (fun p hp => hσ₁_F F hF p hp))
      refine ⟨σ₁, hσ₁_cont, fun p hp => ?_, fun p hp => ?_⟩
      · rw [gridSkel_succ] at hp
        rcases hp with hp | hp
        · rw [hσ₁_sk p hp]; exact hσ₀g p hp
        · simp only [mem_iUnion, exists_prop] at hp
          obtain ⟨F, hF, hp⟩ := hp
          rw [hσ₁_F F hF p hp]; exact (hface F hF).choose_spec.2.2.1 p hp
      · rw [gridSkel_succ] at hp
        rcases hp with hp | hp
        · rw [hσ₁_sk p hp]; exact lt_of_lt_of_le (hσ₀e p hp) (min_le_right _ _)
        · simp only [mem_iUnion, exists_prop] at hp
          obtain ⟨F, hF, hp⟩ := hp
          rw [hσ₁_F F hF p hp]; exact (hface F hF).choose_spec.2.2.2 p hp
  -- Step 4b: Grid skeleton fiberwise homotopy `hgrid_htp` by induction on `d = 0..M`.
  have hgrid_htp : ∀ (d : ℕ), ∀ ε > 0, ∃ δ ∈ Ioo (0 : ℝ) ρ₂,
      ∀ (h : ℝ), 0 < h → h < δ → ∀ (B : Finset (Fin M → ℤ)),
      (∀ p ∈ gridSkel h B d, infDist p E₀ < δ) →
      ∀ (σ₀ σ₁ : (Fin M → ℝ) → Y₁),
      ContinuousOn σ₀ (gridSkel h B d) → ContinuousOn σ₁ (gridSkel h B d) →
      (∀ p ∈ gridSkel h B d, g (σ₀ p) = baseMap p ∧ g (σ₁ p) = baseMap p) →
      (∀ p ∈ gridSkel h B d, ‖E₁.emb (σ₀ p) - proj₁ p‖ < δ ∧ ‖E₁.emb (σ₁ p) - proj₁ p‖ < δ) →
      ∃ J : (Fin M → ℝ) × I → Y₁,
        ContinuousOn J (gridSkel h B d ×ˢ univ) ∧
        (∀ p ∈ gridSkel h B d, J (p, 0) = σ₀ p ∧ J (p, 1) = σ₁ p) ∧
        (∀ p ∈ gridSkel h B d, ∀ t : I, g (J (p, t)) = baseMap p) ∧
        ∀ p ∈ gridSkel h B d, ∀ t : I, ‖E₁.emb (J (p, t)) - proj₁ p‖ < ε := by
    intro d
    induction d with
    | zero =>
      intro ε hε
      obtain ⟨η₁, hη₁, hfill⟩ := small_fill_cube E₁ E₂ hg 0 (half_pos hε)
      obtain ⟨γ, ⟨hγ0, hγρ⟩, hmod⟩ := hbase_mod η₁ hη₁
      set δ := min γ (min (ε / 2) (η₁ / 2))
      have hδ0 : 0 < δ := lt_min hγ0 (lt_min (half_pos hε) (half_pos hη₁))
      refine ⟨δ, ⟨hδ0, lt_of_le_of_lt (min_le_left _ _) hγρ⟩,
        fun h hh _ B hnear σ₀ σ₁ _ _ hσg hσe => ?_⟩
      have hpick : ∀ p ∈ gridSkel h B 0, ∃ f : I → Y₁,
          Continuous f ∧ f 0 = σ₀ p ∧ f 1 = σ₁ p ∧
          (∀ t, g (f t) = baseMap p) ∧ ∀ t, ‖E₁.emb (f t) - proj₁ p‖ < ε := fun p hp => by
        obtain ⟨_, ⟨y₀, rfl⟩, hdist⟩ := hE₀_comp.exists_infDist_eq_dist hE₀_ne p
        have hpy : ‖p - gr y₀‖ < δ := by rw [← dist_eq_norm, ← hdist]; exact hnear p hp
        let α : CubeI 1 → Y₁ := fun x => if x 0 = 0 then σ₀ p else σ₁ p
        have hα : ContinuousOn α (Cube.boundary (Fin 1)) :=
          continuousOn_union_closed (isClosed_eq (continuous_apply 0) continuous_const)
            (isClosed_eq (continuous_apply 0) continuous_const)
            (fun x ⟨j, hj⟩ => by rwa [Subsingleton.elim j 0] at hj)
            (continuousOn_const.congr fun x (hx : x 0 = 0) => if_pos hx)
            (continuousOn_const.congr fun x (hx : x 0 = 1) => by
              dsimp [α]; rw [hx, if_neg one_ne_zero])
        have hd_ε : δ ≤ ε / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hd_η : δ ≤ η₁ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        obtain ⟨f, hfc, hfb, hfg, hfe⟩ := hfill y₀ α (fun _ => baseMap p) hα continuous_const
          (fun x _ => by dsimp [α]; split_ifs <;> simp [hσg p hp])
          (fun x _ => by
            have h2 : ‖proj₁ p - E₁.emb y₀‖ < δ := by
              rw [← hproj₁_gr y₀]; exact lt_of_le_of_lt (hproj₁_norm p (gr y₀)) hpy
            dsimp only [α]; split_ifs
            · have := norm_sub_le_norm_sub_add_norm_sub (E₁.emb (σ₀ p)) (proj₁ p) (E₁.emb y₀)
              linarith [(hσe p hp).1]
            · have := norm_sub_le_norm_sub_add_norm_sub (E₁.emb (σ₁ p)) (proj₁ p) (E₁.emb y₀)
              linarith [(hσe p hp).2])
          (fun _ => (hmod p y₀ (lt_of_lt_of_le hpy (min_le_left _ _))).2)
        refine ⟨fun t => f (fun _ => t),
          hfc.comp (continuous_pi fun _ => continuous_id),
          by simpa [α] using hfb (fun _ => 0) ⟨0, Or.inl rfl⟩,
          by simpa [α] using hfb (fun _ => 1) ⟨0, Or.inr rfl⟩,
          fun t => hfg _, fun t => ?_⟩
        have h2 : ‖E₁.emb y₀ - proj₁ p‖ < δ := by
          rw [norm_sub_rev, ← hproj₁_gr y₀]; exact lt_of_le_of_lt (hproj₁_norm p (gr y₀)) hpy
        have := norm_sub_le_norm_sub_add_norm_sub (E₁.emb (f fun _ => t)) (E₁.emb y₀) (proj₁ p)
        linarith [hfe fun _ => t]
      let J : (Fin M → ℝ) × I → Y₁ := fun q =>
        if hp : q.1 ∈ gridSkel h B 0 then (hpick q.1 hp).choose q.2 else y_inh
      have hfin : (gridSkel h B 0).Finite := by
        refine ((facesOf B 0).image fun F => fun i => (F.base i : ℝ) * h).finite_toSet.subset ?_
        intro p hp
        simp only [gridSkel, Nat.le_zero, mem_iUnion, exists_prop, exists_eq_left] at hp
        obtain ⟨F, hF, hpF⟩ := hp
        have hdim0 : F.dim = 0 := (Finset.mem_filter.1 hF).2
        have hfree0 : ∀ i, F.free i ≠ true := fun i hi => by
          have : 0 < F.dim := Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
          omega
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨F, hF, funext fun i => ?_⟩)
        have hpi := hpF i; rw [if_neg (hfree0 i)] at hpi; exact hpi.symm
      have hJc : ContinuousOn J (gridSkel h B 0 ×ˢ univ) :=
        continuousOn_of_finset_closed (F := hfin.toFinset) (C := fun p => {p} ×ˢ (univ : Set I))
          (fun _ _ => isClosed_singleton.prod isClosed_univ)
          (fun q hq => mem_iUnion₂.2 ⟨q.1, hfin.mem_toFinset.2 hq.1, ⟨rfl, trivial⟩⟩)
          (fun p hp => (((hpick p (hfin.mem_toFinset.1 hp)).choose_spec.1.comp
            continuous_snd).continuousOn.congr fun q hq => by
              cases q with | mk p' t =>
              have : p' = p := hq.1; subst this
              exact dif_pos (hfin.mem_toFinset.1 hp)))
      exact ⟨J, hJc,
        fun p hp => by
          simp only [J, dif_pos hp]
          exact ⟨(hpick p hp).choose_spec.2.1, (hpick p hp).choose_spec.2.2.1⟩,
        fun p hp t => by dsimp [J]; rw [dif_pos hp]; exact (hpick p hp).choose_spec.2.2.2.1 t,
        fun p hp t => by dsimp [J]; rw [dif_pos hp]; exact (hpick p hp).choose_spec.2.2.2.2 t⟩
    | succ d ih =>
      intro ε hε
      obtain ⟨η₁, hη₁, hfill⟩ := small_fill_cube E₁ E₂ hg (d + 1) (half_pos hε)
      obtain ⟨γ, ⟨hγ0, hγρ⟩, hmod⟩ := hbase_mod η₁ hη₁
      set η₂ := min (γ / 2) (min (ε / 4) (η₁ / 3))
      have hη₂ : 0 < η₂ := lt_min (half_pos hγ0) (lt_min (by positivity) (by positivity))
      obtain ⟨δ₀, ⟨hδ₀, hδ₀ρ⟩, hih⟩ := ih (min (η₁ / 3) ε) (lt_min (by positivity) hε)
      set δ := min δ₀ η₂
      refine ⟨δ, ⟨lt_min hδ₀ hη₂, lt_of_le_of_lt (min_le_left _ _) hδ₀ρ⟩,
        fun h hh hhδ B hnear σ₀ σ₁ hσ₀c hσ₁c hσg hσe => ?_⟩
      have hsub_sk := gridSkel_mono h B (Nat.le_succ d)
      obtain ⟨J₀, hJ₀c, hJ₀01, hJ₀g, hJ₀e⟩ := hih h hh
        (lt_of_lt_of_le hhδ (min_le_left _ _)) B
        (fun p hp => lt_of_lt_of_le (hnear p (hsub_sk hp)) (min_le_left _ _))
        σ₀ σ₁ (hσ₀c.mono hsub_sk) (hσ₁c.mono hsub_sk)
        (fun p hp => hσg p (hsub_sk hp))
        (fun p hp => ⟨lt_of_lt_of_le (hσe p (hsub_sk hp)).1 (min_le_left _ _),
          lt_of_lt_of_le (hσe p (hsub_sk hp)).2 (min_le_left _ _)⟩)
      have h2η_γ : 2 * η₂ ≤ γ := by have := min_le_left (γ / 2) (min (ε / 4) (η₁ / 3)); linarith
      have h2η_ε : 2 * η₂ ≤ ε / 2 := by
        have : η₂ ≤ ε / 4 := le_trans (min_le_right _ _) (min_le_left _ _); linarith
      have h2η_η1 : 2 * η₂ ≤ 2 * (η₁ / 3) := by
        have : η₂ ≤ η₁ / 3 := le_trans (min_le_right _ _) (min_le_right _ _); linarith
      have hface : ∀ F ∈ facesOf B (d + 1), ∃ JF : (Fin M → ℝ) × I → Y₁,
          ContinuousOn JF (F.set h ×ˢ univ) ∧
          (∀ p ∈ F.bdry h, ∀ t : I, JF (p, t) = J₀ (p, t)) ∧
          (∀ p ∈ F.set h, JF (p, 0) = σ₀ p ∧ JF (p, 1) = σ₁ p) ∧
          (∀ p ∈ F.set h, ∀ t : I, g (JF (p, t)) = baseMap p) ∧
          ∀ p ∈ F.set h, ∀ t : I, ‖E₁.emb (JF (p, t)) - proj₁ p‖ < ε := by
        intro F hF
        have hFdim : F.dim = d + 1 := (Finset.mem_filter.1 hF).2
        let p₀ : Fin M → ℝ := fun i => (F.base i : ℝ) * h
        have hp₀F : p₀ ∈ F.set h := F.basePt_mem hh
        have hp₀S : p₀ ∈ gridSkel h B (d + 1) := by
          rw [gridSkel_succ]; exact Or.inr (mem_iUnion₂.2 ⟨F, hF, hp₀F⟩)
        obtain ⟨_, ⟨y₀, rfl⟩, hdist⟩ := hE₀_comp.exists_infDist_eq_dist hE₀_ne p₀
        have hp₀y : ‖p₀ - gr y₀‖ < η₂ :=
          lt_of_lt_of_le (by rw [← dist_eq_norm, ← hdist]; exact hnear p₀ hp₀S) (min_le_right _ _)
        have hpy_all : ∀ p ∈ F.set h, ‖p - gr y₀‖ < 2 * η₂ := fun p hp => by
          have := norm_sub_le_norm_sub_add_norm_sub p p₀ (gr y₀)
          linarith [F.diam_le hh hp hp₀F, lt_of_lt_of_le hhδ (min_le_right _ _)]
        obtain ⟨toS, fromS, htoS, hfromS, hto_mem, htf, _, hbd_iff⟩ := F.param hh
        let pOf : CubeI (d + 2) → Fin M → ℝ :=
          fun w => toS (fun j => w (Fin.cast hFdim j).castSucc)
        have hpOf : Continuous pOf :=
          htoS.comp (continuous_pi fun j => continuous_apply _)
        have hpOf_mem : ∀ w, pOf w ∈ F.set h := fun w => hto_mem _
        have hpOf_S : ∀ w, pOf w ∈ gridSkel h B (d + 1) := fun w => by
          rw [gridSkel_succ]; exact Or.inr (mem_iUnion₂.2 ⟨F, hF, hpOf_mem w⟩)
        let α : CubeI (d + 2) → Y₁ := fun w =>
          let t := w (Fin.last (d + 1))
          if t = 0 then σ₀ (pOf w)
          else if t = 1 then σ₁ (pOf w)
          else J₀ (pOf w, t)
        have hα : ContinuousOn α (Cube.boundary (Fin (d + 2))) := by
          let B0 : Set (CubeI (d + 2)) := {w | w (Fin.last (d + 1)) = 0}
          let B1 : Set (CubeI (d + 2)) := {w | w (Fin.last (d + 1)) = 1}
          let Bs : Set (CubeI (d + 2)) := {w | pOf w ∈ F.bdry h}
          have hBsc : IsClosed Bs := by
            have : Bs = {w | (fun j => w (Fin.cast hFdim j).castSucc) ∈ Cube.boundary (Fin F.dim)} := by
              ext w; exact (hbd_iff _).symm
            rw [this]
            exact (isClosed_cubeBoundary F.dim).preimage
              (continuous_pi fun j : Fin F.dim => continuous_apply (Fin.cast hFdim j).castSucc)
          refine continuousOn_union_closed
            (isClosed_eq (continuous_apply _) continuous_const)
            ((isClosed_eq (continuous_apply _) continuous_const).union hBsc)
            (fun w ⟨j, hj⟩ => ?_)
            ((hσ₀c.comp hpOf.continuousOn (fun w _ => hpOf_S w)).congr
              fun w (hw : w _ = 0) => if_pos hw)
            (continuousOn_union_closed
              (isClosed_eq (continuous_apply _) continuous_const) hBsc Subset.rfl
              ((hσ₁c.comp hpOf.continuousOn (fun w _ => hpOf_S w)).congr
                fun w (hw : w _ = 1) => by dsimp [α]; rw [hw, if_neg one_ne_zero, if_pos rfl])
              ((hJ₀c.comp (hpOf.prodMk (continuous_apply _)).continuousOn
                fun w (hw : pOf w ∈ F.bdry h) => ⟨bdry_subset_gridSkel hF hw, trivial⟩).congr
                fun w (hw : pOf w ∈ F.bdry h) => by
                  have hsk := bdry_subset_gridSkel hF hw
                  dsimp only [α]
                  by_cases h0 : w (Fin.last (d + 1)) = 0
                  · rw [if_pos h0]; change _ = J₀ (pOf w, w (Fin.last (d + 1)))
                    rw [h0]; exact (hJ₀01 _ hsk).1.symm
                  · rw [if_neg h0]
                    by_cases h1 : w (Fin.last (d + 1)) = 1
                    · rw [if_pos h1]; change _ = J₀ (pOf w, w (Fin.last (d + 1)))
                      rw [h1]; exact (hJ₀01 _ hsk).2.symm
                    · exact if_neg h1))
          refine Fin.lastCases (fun h => h.imp id Or.inl) (fun j' h => Or.inr (Or.inr ?_)) j hj
          exact (hbd_iff _).1 ⟨Fin.cast hFdim.symm j', by simpa using h⟩
        have hw_bd : ∀ w ∈ Cube.boundary (Fin (d + 2)),
            w (Fin.last (d + 1)) = 0 ∨ w (Fin.last (d + 1)) = 1 ∨ pOf w ∈ F.bdry h := by
          rintro w ⟨j, hj⟩
          refine Fin.lastCases (fun h => h.imp id Or.inl) (fun j' h => Or.inr (Or.inr ?_)) j hj
          exact (hbd_iff _).1 ⟨Fin.cast hFdim.symm j', by simpa using h⟩
        obtain ⟨f, hfc, hfb, hfg, hfe⟩ := hfill y₀ α (fun w => baseMap (pOf w)) hα
          (hbase_cont.comp_continuous hpOf fun w =>
            (hmod _ y₀ (lt_of_lt_of_le (hpy_all _ (hpOf_mem w)) h2η_γ)).1)
          (fun w hw => by
            dsimp only [α]; split_ifs with h0 h1
            · exact (hσg _ (hpOf_S w)).1
            · exact (hσg _ (hpOf_S w)).2
            · exact hJ₀g _ (bdry_subset_gridSkel hF
                (((hw_bd w hw).resolve_left h0).resolve_left h1)) _)
          (fun w hw => by
            have h2 : ‖proj₁ (pOf w) - E₁.emb y₀‖ < 2 * η₂ := by
              rw [← hproj₁_gr y₀]
              exact lt_of_le_of_lt (hproj₁_norm _ _) (hpy_all _ (hpOf_mem w))
            have hd_η3 : δ ≤ η₁ / 3 := le_trans (min_le_right _ _)
              (le_trans (min_le_right _ _) (min_le_right _ _))
            dsimp only [α]; split_ifs with h0 h1
            · have h1' := (hσe _ (hpOf_S w)).1
              have := norm_sub_le_norm_sub_add_norm_sub (E₁.emb (σ₀ (pOf w))) (proj₁ (pOf w)) (E₁.emb y₀)
              linarith
            · have h1' := (hσe _ (hpOf_S w)).2
              have := norm_sub_le_norm_sub_add_norm_sub (E₁.emb (σ₁ (pOf w))) (proj₁ (pOf w)) (E₁.emb y₀)
              linarith
            · have hsk := bdry_subset_gridSkel hF
                (((hw_bd w hw).resolve_left h0).resolve_left h1)
              have h1' : ‖E₁.emb (J₀ (pOf w, w (Fin.last (d + 1)))) - proj₁ (pOf w)‖ < η₁ / 3 :=
                lt_of_lt_of_le (hJ₀e _ hsk (w (Fin.last (d + 1)))) (min_le_left _ _)
              have := norm_sub_le_norm_sub_add_norm_sub
                (E₁.emb (J₀ (pOf w, w (Fin.last (d + 1))))) (proj₁ (pOf w)) (E₁.emb y₀)
              linarith)
          (fun w => (hmod _ y₀ (lt_of_lt_of_le (hpy_all _ (hpOf_mem w)) h2η_γ)).2)
        let wOf : (Fin M → ℝ) × I → CubeI (d + 2) :=
          fun q => Fin.snoc (fun j : Fin (d + 1) => fromS q.1 (Fin.cast hFdim.symm j)) q.2
        have hwOf : Continuous wOf := continuous_pi fun j => Fin.lastCases
          (continuous_snd.congr fun q => by simp [wOf])
          (fun j' => (((continuous_apply (Fin.cast hFdim.symm j')).comp
            (hfromS.comp continuous_fst)).congr fun q => by simp [wOf])) j
        have hpOf_wOf : ∀ p ∈ F.set h, ∀ t : I, pOf (wOf (p, t)) = p := fun p hp t => by
          dsimp [pOf, wOf]
          have : (fun j : Fin F.dim => fromS p (Fin.cast hFdim.symm (Fin.cast hFdim j))) =
              fromS p := funext fun j => by simp
          simpa using htf p hp
        refine ⟨f ∘ wOf, (hfc.comp hwOf).continuousOn,
          fun p hp t => ?_, fun p hp => ⟨?_, ?_⟩, fun p hp t => ?_, fun p hp t => ?_⟩
        · obtain ⟨j, hj⟩ := (hbd_iff (fromS p)).2 (by rwa [htf p hp.1])
          have hwb : wOf (p, t) ∈ Cube.boundary (Fin (d + 2)) :=
            ⟨(Fin.cast hFdim j).castSucc, by simpa [wOf] using hj⟩
          change f (wOf (p, t)) = J₀ (p, t)
          rw [hfb _ hwb]; dsimp only [α]
          rw [hpOf_wOf p hp.1 t, show (wOf (p, t)) (Fin.last (d + 1)) = t from Fin.snoc_last _ _]
          have hsk := bdry_subset_gridSkel hF hp
          split_ifs with h0 h1
          · rw [h0]; exact (hJ₀01 p hsk).1.symm
          · rw [h1]; exact (hJ₀01 p hsk).2.symm
          · rfl
        · change f (wOf (p, 0)) = σ₀ p
          rw [hfb _ ⟨Fin.last (d + 1), Or.inl (Fin.snoc_last _ _)⟩]
          have h0 : wOf (p, 0) (Fin.last (d + 1)) = 0 := Fin.snoc_last _ _
          change (if wOf (p, 0) (Fin.last (d + 1)) = 0 then _ else _) = σ₀ p
          rw [if_pos h0, hpOf_wOf p hp 0]
        · change f (wOf (p, 1)) = σ₁ p
          rw [hfb _ ⟨Fin.last (d + 1), Or.inr (Fin.snoc_last _ _)⟩]
          have h1 : wOf (p, 1) (Fin.last (d + 1)) = 1 := Fin.snoc_last _ _
          change (if wOf (p, 1) (Fin.last (d + 1)) = 0 then _ else if wOf (p, 1) (Fin.last (d + 1)) = 1 then _ else _) = σ₁ p
          rw [h1, if_neg one_ne_zero, if_pos rfl, hpOf_wOf p hp 1]
        · change g (f (wOf (p, t))) = baseMap p; rw [hfg, hpOf_wOf p hp t]
        · have h1 := hfe (wOf (p, t))
          have h2 : ‖E₁.emb y₀ - proj₁ p‖ < 2 * η₂ := by
            rw [norm_sub_rev, ← hproj₁_gr y₀]
            exact lt_of_le_of_lt (hproj₁_norm _ _) (hpy_all p hp)
          change ‖E₁.emb (f (wOf (p, t))) - proj₁ p‖ < ε
          have h1' : ‖E₁.emb (f (wOf (p, t))) - E₁.emb y₀‖ < ε / 2 := h1
          have := norm_sub_le_norm_sub_add_norm_sub
            (E₁.emb (f (wOf (p, t)))) (E₁.emb y₀) (proj₁ p)
          linarith
      let J₁ : (Fin M → ℝ) × I → Y₁ := fun q =>
        if q.1 ∈ gridSkel h B d then J₀ q
        else if hex : ∃ F, ∃ hF : F ∈ facesOf B (d + 1), q.1 ∈ F.set h then
          (hface hex.choose hex.choose_spec.choose).choose q
        else y_inh
      have hJ₁_sk : ∀ q ∈ gridSkel h B d ×ˢ (univ : Set I), J₁ q = J₀ q :=
        fun q hq => if_pos hq.1
      have hJ₁_F : ∀ F (hF : F ∈ facesOf B (d + 1)), ∀ q ∈ F.set h ×ˢ (univ : Set I),
          J₁ q = (hface F hF).choose q := fun F hF ⟨p, t⟩ ⟨hp, _⟩ => by
        dsimp only [J₁]
        by_cases hsk : p ∈ gridSkel h B d
        · rw [if_pos hsk]
          simp only [gridSkel, mem_iUnion, exists_prop] at hsk
          obtain ⟨m, hm, F', hF', hp'⟩ := hsk
          have hFd : F.dim = d + 1 := (Finset.mem_filter.1 hF).2
          have hF'd : F'.dim = m := (Finset.mem_filter.1 hF').2
          have hpb := F.mem_bdry_of_inter hh (fun heq => by rw [heq, hF'd] at hFd; omega)
            (by omega) hp hp'
          exact ((hface F hF).choose_spec.2.1 p hpb t).symm
        · have hex : ∃ F₁, ∃ hF₁ : F₁ ∈ facesOf B (d + 1), p ∈ F₁.set h := ⟨F, hF, hp⟩
          rw [if_neg hsk, dif_pos hex]
          by_cases heq : hex.choose = F
          · subst heq; rfl
          · exfalso; apply hsk; apply bdry_subset_gridSkel hF
            refine F.mem_bdry_of_inter hh (Ne.symm heq) ?_ hp hex.choose_spec.choose_spec
            rw [(Finset.mem_filter.1 hF).2, (Finset.mem_filter.1 hex.choose_spec.choose).2]
      have hJ₁_cont : ContinuousOn J₁ (gridSkel h B (d + 1) ×ˢ univ) := by
        refine continuousOn_union_closed
          ((isClosed_gridSkel h B d).prod isClosed_univ)
          ((facesOf B (d + 1)).finite_toSet.isClosed_biUnion
            fun F _ => (F.isClosed_set h).prod isClosed_univ)
          (fun ⟨p, t⟩ ⟨hp, _⟩ => by
            rw [gridSkel_succ] at hp
            refine hp.imp (fun h => ⟨h, trivial⟩) (fun h => ?_)
            simp only [mem_iUnion, exists_prop] at h ⊢
            obtain ⟨F, hF, hp⟩ := h; exact ⟨F, hF, hp, trivial⟩)
          (hJ₀c.congr hJ₁_sk)
          (continuousOn_of_finset_closed (F := facesOf B (d + 1))
            (C := fun F => F.set h ×ˢ univ)
            (fun F _ => (F.isClosed_set h).prod isClosed_univ) Subset.rfl
            (fun F hF => (hface F hF).choose_spec.1.congr (hJ₁_F F hF)))
      refine ⟨J₁, hJ₁_cont, fun p hp => ?_, fun p hp t => ?_, fun p hp t => ?_⟩
      · rw [gridSkel_succ] at hp; rcases hp with hp | hp
        · rw [hJ₁_sk (p, 0) ⟨hp, trivial⟩, hJ₁_sk (p, 1) ⟨hp, trivial⟩]; exact hJ₀01 p hp
        · simp only [mem_iUnion, exists_prop] at hp; obtain ⟨F, hF, hp⟩ := hp
          rw [hJ₁_F F hF (p, 0) ⟨hp, trivial⟩, hJ₁_F F hF (p, 1) ⟨hp, trivial⟩]
          exact (hface F hF).choose_spec.2.2.1 p hp
      · rw [gridSkel_succ] at hp; rcases hp with hp | hp
        · rw [hJ₁_sk (p, t) ⟨hp, trivial⟩]; exact hJ₀g p hp t
        · simp only [mem_iUnion, exists_prop] at hp; obtain ⟨F, hF, hp⟩ := hp
          rw [hJ₁_F F hF (p, t) ⟨hp, trivial⟩]; exact (hface F hF).choose_spec.2.2.2.1 p hp t
      · rw [gridSkel_succ] at hp; rcases hp with hp | hp
        · rw [hJ₁_sk (p, t) ⟨hp, trivial⟩]; exact lt_of_lt_of_le (hJ₀e p hp t) (min_le_right _ _)
        · simp only [mem_iUnion, exists_prop] at hp; obtain ⟨F, hF, hp⟩ := hp
          rw [hJ₁_F F hF (p, t) ⟨hp, trivial⟩]; exact (hface F hF).choose_spec.2.2.2.2 p hp t
  -- Step 4c: Concentric dyadic shells and homotopy splicing around `E₀`!
  let εm : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  choose δH0 hδH0_mem hδH0 using fun m : ℕ => hgrid_htp M (εm m) (by dsimp [εm]; positivity)
  let δH : ℕ → ℝ := fun m => (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one
    (fun j => min (δH0 j) (εm j))
  have hδH_pos : ∀ m, 0 < δH m := fun m =>
    (Finset.lt_inf'_iff _).2 fun j _ => lt_min (hδH0_mem j).1 (by dsimp [εm]; positivity)
  have hδH_anti : Antitone δH := fun a b hab =>
    Finset.le_inf' Finset.nonempty_range_add_one _ fun j hj =>
      Finset.inf'_le (fun i => min (δH0 i) (εm i))
        (Finset.range_mono (Nat.add_le_add_right hab 1) hj)
  have hδH_le : ∀ m, δH m ≤ δH0 m ∧ δH m ≤ εm m := fun m => by
    have := Finset.inf'_le (fun j => min (δH0 j) (εm j)) (Finset.self_mem_range_succ m)
    exact ⟨le_trans this (min_le_left _ _), le_trans this (min_le_right _ _)⟩
  choose δF0 hδF0_mem hδF0 using fun m : ℕ => hgrid_fill M (δH m) (hδH_pos m)
  let δF : ℕ → ℝ := fun m => (Finset.range (m + 1)).inf' Finset.nonempty_range_add_one
    (fun j => min (δF0 j) (δH j))
  have hδF_pos : ∀ m, 0 < δF m := fun m =>
    (Finset.lt_inf'_iff _).2 fun j _ => lt_min (hδF0_mem j).1 (hδH_pos j)
  have hδF_le : ∀ m, δF m ≤ δF0 m ∧ δF m ≤ δH m := fun m => by
    have := Finset.inf'_le (fun j => min (δF0 j) (δH j)) (Finset.self_mem_range_succ m)
    exact ⟨le_trans this (min_le_left _ _), le_trans this (min_le_right _ _)⟩
  -- Pick `k₀` with `4 * (1/2)^k₀ < δF 0`.
  have hpow_lim : Filter.Tendsto (fun k : ℕ => 4 * ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
    have hp0 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hp0.const_mul (4 : ℝ)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (hpow_lim.eventually (gt_mem_nhds (hδF_pos 0)))
  let mOf : ℕ → ℕ := fun k => Nat.findGreatest (fun m => 4 * ((1 / 2 : ℝ) ^ k) < δF m) k
  have hmOf_spec : ∀ k ≥ k₀, 4 * ((1 / 2 : ℝ) ^ k) < δF (mOf k) := fun k hk => by
    have h0 : 4 * ((1 / 2 : ℝ) ^ k) < δF 0 := hk₀ k hk
    exact Nat.findGreatest_spec (P := fun m => 4 * ((1 / 2 : ℝ) ^ k) < δF m) (Nat.zero_le k) h0
  have hmOf_tendsto : ∀ N : ℕ, ∃ K ≥ k₀, ∀ k ≥ K, N ≤ mOf k := fun N => by
    obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 (hpow_lim.eventually (gt_mem_nhds (hδF_pos N)))
    refine ⟨max k₀ (max K1 N), le_max_left _ _, fun k hk => ?_⟩
    have hk1 : K1 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
    have hkN : N ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
    exact Nat.le_findGreatest hkN (hK1 k hk1)
  -- Active finite cube sets given step `h > 0` and compact distance bound `R > 0`.
  obtain ⟨R₀, hR₀⟩ := hE₀_comp.isBounded.exists_pos_norm_le
  have hactive_finset : ∀ (h R : ℝ), 0 < h → 0 ≤ R →
      ∃ B : Finset (Fin M → ℤ),
        ∀ c : Fin M → ℤ, c ∈ B ↔ ∃ p ∈ topCube h c, infDist p E₀ ≤ R := by
    intro h R hh hR
    let L : ℤ := Int.ceil ((R₀ + R + 1) / h) + 1
    let box : Finset (Fin M → ℤ) :=
      Fintype.piFinset fun _ : Fin M => Finset.Icc (-L) L
    refine ⟨box.filter (fun c => ∃ p ∈ topCube h c, infDist p E₀ ≤ R), fun c => ?_⟩
    simp only [Finset.mem_filter]
    refine ⟨fun h => h.2, fun ⟨p, hpc, hpd⟩ => ⟨?_, p, hpc, hpd⟩⟩
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨q, hqE, hqd⟩ := hE₀_comp.exists_infDist_eq_dist hE₀_ne p
    have hpn : |p i| ≤ R₀ + R := by
      have h1 : ‖p - q‖ ≤ R := by rw [← dist_eq_norm, ← hqd]; exact hpd
      have h2 : ‖q‖ ≤ R₀ := hR₀.2 q hqE
      have h3 : ‖p‖ ≤ R₀ + R := by
        calc ‖p‖ = ‖(p - q) + q‖ := by congr 1; abel
          _ ≤ ‖p - q‖ + ‖q‖ := norm_add_le _ _
          _ ≤ R₀ + R := by linarith
      exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm p i).trans h3)
    have hpci := hpc i; rw [if_pos rfl] at hpci
    have hL_ge : (R₀ + R + 1) / h ≤ (L : ℝ) - 1 := by
      dsimp [L]; push_cast; linarith [Int.le_ceil ((R₀ + R + 1) / h)]
    have hci_ub : (c i : ℝ) ≤ L := by
      have : (c i : ℝ) ≤ p i / h := (le_div_iff₀ hh).2 hpci.1
      have : p i / h ≤ (R₀ + R + 1) / h := (div_le_div_iff_of_pos_right hh).2 (by linarith [(abs_le.1 hpn).2])
      linarith
    have hci_lb : (-L : ℝ) ≤ c i := by
      have : p i / h - 1 ≤ (c i : ℝ) := by
        have := (div_le_iff₀ hh).2 hpci.2; linarith
      have : -(R₀ + R + 1) / h ≤ p i / h :=
        (div_le_div_iff_of_pos_right hh).2 (by linarith [(abs_le.1 hpn).1])
      have : -(L : ℝ) + 1 ≤ -(R₀ + R + 1) / h := by
        rw [neg_div]; linarith
      linarith
    exact Finset.mem_Icc.2 ⟨by exact_mod_cast hci_lb, by exact_mod_cast hci_ub⟩
  let d0 : (Fin M → ℝ) → ℝ := fun p => infDist p E₀
  have hd0_cont : Continuous d0 := continuous_infDist_pt E₀
  let rk : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
  have hrk_pos : ∀ k, 0 < rk k := fun k => by dsimp [rk]; positivity
  have hrk_succ : ∀ k, rk (k + 1) = rk k / 2 := fun k => by dsimp [rk]; rw [pow_succ]; ring
  let hk : ℕ → ℝ := fun k => rk (k + 3)
  have hhk_eq : ∀ k, hk k = rk k / 8 := fun k => by
    dsimp [hk, rk]; rw [pow_add]; norm_num; ring
  choose Bk hBk using fun k : ℕ =>
    hactive_finset (hk k) (3 * rk k) (hrk_pos _) (by positivity)
  have hcover_Bk : ∀ (k : ℕ) {p : Fin M → ℝ}, d0 p ≤ 3 * rk k →
      p ∈ gridSkel (hk k) (Bk k) M := fun k {p} hp => by
    rw [gridSkel_top_pos (hrk_pos _)]
    refine mem_iUnion₂.2 ⟨_, (hBk k _).2 ⟨p, floor_mem_topCube (hrk_pos _) p, hp⟩,
      floor_mem_topCube (hrk_pos _) p⟩
  have hnear_Bk : ∀ (k : ℕ), ∀ p ∈ gridSkel (hk k) (Bk k) M, d0 p < 4 * rk k := fun k p hp => by
    rw [gridSkel_top_pos (hrk_pos _)] at hp
    simp only [mem_iUnion, exists_prop] at hp
    obtain ⟨c, hc, hpc⟩ := hp
    obtain ⟨q, hqc, hqd⟩ := (hBk k c).1 hc
    have hpq : dist p q ≤ hk k := by
      rw [dist_eq_norm]; exact GridFace.diam_le (hrk_pos _) _ hpc hqc
    have : d0 p ≤ d0 q + dist p q := infDist_le_infDist_add_dist
    linarith [hhk_eq k, hrk_pos k]
  -- Build shell slices `σk k` for all `k ≥ k₀`.
  have hshell : ∀ k : ℕ, ∃ σ : (Fin M → ℝ) → Y₁,
      (k₀ ≤ k →
        ContinuousOn σ (gridSkel (hk k) (Bk k) M) ∧
        (∀ p ∈ gridSkel (hk k) (Bk k) M, g (σ p) = baseMap p) ∧
        ∀ p ∈ gridSkel (hk k) (Bk k) M, ‖E₁.emb (σ p) - proj₁ p‖ < δH (mOf k)) := by
    intro k
    by_cases hkg : k₀ ≤ k
    · have h4 : 4 * rk k < δF0 (mOf k) := lt_of_lt_of_le (hmOf_spec k hkg) (hδF_le _).1
      obtain ⟨σ, hσc, hσg, hσe⟩ := hδF0 (mOf k) (hk k) (hrk_pos _)
        (by linarith [hhk_eq k, hrk_pos k]) (Bk k)
        (fun p hp => lt_trans (hnear_Bk k p hp) h4)
      exact ⟨σ, fun _ => ⟨hσc, hσg, hσe⟩⟩
    · exact ⟨fun _ => y_inh, fun h => (hkg h).elim⟩
  choose σk hσk using hshell
  -- Build overlap homotopies `Jk k` on `Dk k` covering `d0 p ∈ [(3/4) rk k, (5/4) rk k]`.
  choose Dk hDk using fun k : ℕ =>
    hactive_finset (hk (k + 1)) ((5 / 4) * rk k) (hrk_pos _) (by positivity)
  have hcover_Dk : ∀ (k : ℕ) {p : Fin M → ℝ}, d0 p ≤ (5 / 4) * rk k →
      p ∈ gridSkel (hk (k + 1)) (Dk k) M := fun k {p} hp => by
    rw [gridSkel_top_pos (hrk_pos _)]
    exact mem_iUnion₂.2 ⟨_, (hDk k _).2 ⟨p, floor_mem_topCube (hrk_pos _) p, hp⟩,
      floor_mem_topCube (hrk_pos _) p⟩
  have hDk_d0 : ∀ (k : ℕ), ∀ p ∈ gridSkel (hk (k + 1)) (Dk k) M,
      d0 p ≤ (3 / 2) * rk k := fun k p hp => by
    rw [gridSkel_top_pos (hrk_pos _)] at hp
    simp only [mem_iUnion, exists_prop] at hp
    obtain ⟨c, hc, hpc⟩ := hp
    obtain ⟨q, hqc, hqd⟩ := (hDk k c).1 hc
    have hpq : dist p q ≤ hk (k + 1) := by
      rw [dist_eq_norm]; exact GridFace.diam_le (hrk_pos _) _ hpc hqc
    have : d0 p ≤ d0 q + dist p q := infDist_le_infDist_add_dist
    have hhk1 : hk (k + 1) = rk k / 16 := by rw [hhk_eq, hrk_succ]; ring
    linarith [hrk_pos k]
  let μOf : ℕ → ℕ := fun k => min (mOf k) (mOf (k + 1))
  have hoverlap : ∀ k : ℕ, ∃ J : (Fin M → ℝ) × I → Y₁,
      (k₀ ≤ k →
        ContinuousOn J (gridSkel (hk (k + 1)) (Dk k) M ×ˢ univ) ∧
        (∀ p ∈ gridSkel (hk (k + 1)) (Dk k) M, J (p, 0) = σk k p ∧ J (p, 1) = σk (k + 1) p) ∧
        (∀ p ∈ gridSkel (hk (k + 1)) (Dk k) M, ∀ t : I, g (J (p, t)) = baseMap p) ∧
        ∀ p ∈ gridSkel (hk (k + 1)) (Dk k) M, ∀ t : I,
          ‖E₁.emb (J (p, t)) - proj₁ p‖ < εm (μOf k)) := by
    intro k
    by_cases hk_ge : k₀ ≤ k
    · obtain ⟨h0c, h0g, h0e⟩ := hσk k hk_ge
      obtain ⟨h1c, h1g, h1e⟩ := hσk (k + 1) (Nat.le_succ_of_le hk_ge)
      have hsub0 : gridSkel (hk (k + 1)) (Dk k) M ⊆ gridSkel (hk k) (Bk k) M :=
        fun p hp => hcover_Bk k (by linarith [hDk_d0 k p hp, hrk_pos k])
      have hsub1 : gridSkel (hk (k + 1)) (Dk k) M ⊆ gridSkel (hk (k + 1)) (Bk (k + 1)) M :=
        fun p hp => hcover_Bk (k + 1) (by rw [hrk_succ]; linarith [hDk_d0 k p hp])
      have hδ_bound : (3 / 2) * rk k < δH0 (μOf k) := by
        have h1 : 4 * rk (k + 1) < δF (mOf (k + 1)) := hmOf_spec (k + 1) (Nat.le_succ_of_le hk_ge)
        have h2 : δF (mOf (k + 1)) ≤ δH (mOf (k + 1)) := (hδF_le _).2
        have h3 : δH (mOf (k + 1)) ≤ δH (μOf k) := hδH_anti (min_le_right _ _)
        have h4 : δH (μOf k) ≤ δH0 (μOf k) := (hδH_le _).1
        rw [hrk_succ] at h1; linarith [hrk_pos k]
      have hhk1 : hk (k + 1) = rk k / 16 := by rw [hhk_eq, hrk_succ]; ring
      obtain ⟨J, hJc, hJ01, hJg, hJe⟩ := hδH0 (μOf k) (hk (k + 1)) (hrk_pos _)
        (by linarith [hrk_pos k]) (Dk k)
        (fun p hp => lt_of_le_of_lt (hDk_d0 k p hp) hδ_bound)
        (σk k) (σk (k + 1)) (h0c.mono hsub0) (h1c.mono hsub1)
        (fun p hp => ⟨h0g p (hsub0 hp), h1g p (hsub1 hp)⟩)
        (fun p hp => ⟨lt_of_lt_of_le (h0e p (hsub0 hp))
            (le_trans (hδH_anti (min_le_left _ _)) (hδH_le _).1),
          lt_of_lt_of_le (h1e p (hsub1 hp))
            (le_trans (hδH_anti (min_le_right _ _)) (hδH_le _).1)⟩)
      exact ⟨J, fun _ => ⟨hJc, hJ01, hJg, hJe⟩⟩
    · exact ⟨fun _ => y_inh, fun h => (hk_ge h).elim⟩
  choose Jk hJk using hoverlap
  -- Splice on `O₀ = {p : d0 p < (7 / 4) * rk k₀}`!
  let O₀ : Set (Fin M → ℝ) := {p | d0 p < (7 / 4) * rk k₀}
  have hO₀_open : IsOpen O₀ := isOpen_lt hd0_cont continuous_const
  have hshell_idx : ∀ {p : Fin M → ℝ}, 0 < d0 p → d0 p < 2 * rk k₀ →
      ∃ k ≥ k₀, rk k ≤ d0 p ∧ d0 p < 2 * rk k := by
    intro p hp0 hptop
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).eventually (gt_mem_nhds hp0))
    -- Pick the smallest `k ≥ k₀` with `rk k ≤ d0 p` (exists since `rk (max k₀ K) < d0 p`).
    have hex : ∃ k : ℕ, k₀ ≤ k ∧ rk k ≤ d0 p :=
      ⟨max k₀ K, le_max_left _ _, (hK (max k₀ K) (le_max_right _ _)).le⟩
    let k := Nat.find hex
    obtain ⟨hkk₀, hkle⟩ := Nat.find_spec hex
    refine ⟨k, hkk₀, hkle, ?_⟩
    rcases eq_or_lt_of_le hkk₀ with heqk | hgt
    · have : k = k₀ := heqk.symm; rwa [this]
    · have hprev : ¬ (k₀ ≤ k - 1 ∧ rk (k - 1) ≤ d0 p) := Nat.find_min hex (by omega)
      have hgt' : d0 p < rk (k - 1) := not_le.1 fun h => hprev ⟨by omega, h⟩
      have : rk (k - 1) = 2 * rk k := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk1, hrk_succ]
        ring
      linarith
  have hshell_uniq : ∀ {k₁ k₂ : ℕ} {r : ℝ},
      rk k₁ ≤ r → r < 2 * rk k₁ → rk k₂ ≤ r → r < 2 * rk k₂ → k₁ = k₂ := by
    intro k₁ k₂ r h1a h1b h2a h2b
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : rk k₂ ≤ rk (k₁ + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
      rw [hrk_succ] at hle; linarith
    · have hle : rk k₁ ≤ rk (k₂ + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hgt)
      rw [hrk_succ] at hle; linarith
  let bandMap : ℕ → (Fin M → ℝ) → Y₁ := fun k p =>
    if d0 p ≤ (5 / 4) * rk k then Jk k (p, realClampI (5 - 4 * d0 p / rk k))
    else σk k p
  let σRaw : (Fin M → ℝ) → Y₁ := fun p =>
    if hex : ∃ y : Y₁, gr y = p then hex.choose
    else if hd : 0 < d0 p ∧ d0 p < 2 * rk k₀ then
      bandMap (hshell_idx hd.1 hd.2).choose p
    else y_inh
  have hgr_inj : Function.Injective gr := fun y₁ y₂ h =>
    E₁.isEmbedding.injective (by simpa [hproj₁_gr] using congr_arg proj₁ h)
  have hσRaw_gr : ∀ y : Y₁, σRaw (gr y) = y := fun y => by
    have hex : ∃ y' : Y₁, gr y' = gr y := ⟨y, rfl⟩
    dsimp only [σRaw]; rw [dif_pos hex]; exact hgr_inj hex.choose_spec
  have hd0_pos_iff : ∀ p : Fin M → ℝ, 0 < d0 p ↔ ¬ ∃ y : Y₁, gr y = p := fun p => by
    rw [← hE₀_comp.isClosed.notMem_iff_infDist_pos hE₀_ne]; rfl
  -- On every open annulus `Uk k = {p | (3/4) * rk k < d0 p ∧ d0 p < (7/4) * rk k}` (`k ≥ k₀`),
  -- `σRaw` equals `bandMap k` and is continuous!
  have hσRaw_Uk : ∀ k ≥ k₀, ∀ p : Fin M → ℝ,
      (3 / 4) * rk k < d0 p → d0 p < (7 / 4) * rk k → σRaw p = bandMap k p := by
    intro k hk p hlo hhi
    have hp0 : 0 < d0 p := lt_trans (by positivity) hlo
    have hptop : d0 p < 2 * rk k₀ := by
      have : rk k ≤ rk k₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      linarith [hrk_pos k]
    dsimp only [σRaw]
    rw [dif_neg ((hd0_pos_iff p).1 hp0), dif_pos ⟨hp0, hptop⟩]
    set j := (hshell_idx hp0 hptop).choose
    obtain ⟨hjk₀, hj1, hj2⟩ := (hshell_idx hp0 hptop).choose_spec
    rcases le_or_gt (rk k) (d0 p) with hge | hlt
    · have hjk : j = k := hshell_uniq hj1 hj2 hge (by linarith [hrk_pos k])
      rw [hjk]
    · have hjk : j = k + 1 := hshell_uniq hj1 hj2
        (by rw [hrk_succ]; linarith) (by rw [hrk_succ]; linarith)
      rw [hjk]
      dsimp only [bandMap]
      have hgt54 : ¬ d0 p ≤ (5 / 4) * rk (k + 1) := by rw [hrk_succ]; linarith
      have hle54 : d0 p ≤ (5 / 4) * rk k := by linarith [hrk_pos k]
      rw [if_neg hgt54, if_pos hle54]
      have hcl1 : realClampI (5 - 4 * d0 p / rk k) = 1 := Subtype.ext (by
        have : 4 * d0 p / rk k < 4 := (div_lt_iff₀ (hrk_pos k)).2 (by linarith)
        change max (0 : ℝ) (min 1 _) = 1
        rw [min_eq_left (by linarith), max_eq_right zero_le_one])
      rw [hcl1]
      exact ((hJk k hk).2.1 p (hcover_Dk k hle54)).2.symm
  have hband_cont : ∀ k ≥ k₀,
      ContinuousOn (bandMap k) {p | (3 / 4) * rk k < d0 p ∧ d0 p < (7 / 4) * rk k} := by
    intro k hk
    let Uk : Set (Fin M → ℝ) := {p | (3 / 4) * rk k < d0 p ∧ d0 p < (7 / 4) * rk k}
    let A : Set (Fin M → ℝ) := {p | d0 p ≤ (5 / 4) * rk k}
    let B : Set (Fin M → ℝ) := {p | (5 / 4) * rk k ≤ d0 p ∧ d0 p ≤ (7 / 4) * rk k}
    have hfA : ContinuousOn (bandMap k) A :=
      ((hJk k hk).1.comp
        (continuous_id.prodMk (continuous_realClampI.comp
          (continuous_const.sub ((continuous_const.mul hd0_cont).div_const (rk k))))).continuousOn
        fun p (hp : d0 p ≤ (5 / 4) * rk k) => Set.mk_mem_prod (hcover_Dk k hp) trivial).congr
        fun p (hp : d0 p ≤ (5 / 4) * rk k) => if_pos hp
    have hfB : ContinuousOn (bandMap k) B :=
      ((hσk k hk).1.mono fun p (hp : p ∈ B) => hcover_Bk k (by linarith [hp.2, hrk_pos k])).congr
        fun p (hp : p ∈ B) => by
          have hp1 : (5 / 4) * rk k ≤ d0 p := hp.1
          dsimp only [bandMap]
          by_cases hle : d0 p ≤ (5 / 4) * rk k
          · have heq : d0 p = (5 / 4) * rk k := le_antisymm hle hp1
            rw [if_pos hle, heq]
            have : 5 - 4 * ((5 / 4) * rk k) / rk k = 0 := by
              have := (hrk_pos k).ne'; field_simp; ring
            rw [this, realClampI_zero]
            exact ((hJk k hk).2.1 p (hcover_Dk k hle)).1
          · exact if_neg hle
    exact continuousOn_union_closed (isClosed_le hd0_cont continuous_const)
      ((isClosed_le continuous_const hd0_cont).inter (isClosed_le hd0_cont continuous_const))
      (fun p ⟨_, hp2⟩ => (le_total (d0 p) ((5 / 4) * rk k)).imp id fun h => ⟨h, hp2.le⟩)
      hfA hfB
  have hσRaw_g_err : ∀ k ≥ k₀, ∀ {p : Fin M → ℝ},
      rk k ≤ d0 p → d0 p < 2 * rk k →
      g (bandMap k p) = baseMap p ∧ ‖E₁.emb (bandMap k p) - proj₁ p‖ < εm (μOf k) := by
    intro k hk p h1 h2
    dsimp only [bandMap]
    split_ifs with hle
    · have hpD := hcover_Dk k hle
      exact ⟨(hJk k hk).2.2.1 p hpD _, (hJk k hk).2.2.2 p hpD _⟩
    · have hpB := hcover_Bk k (by linarith [hrk_pos k])
      refine ⟨(hσk k hk).2.1 p hpB, ?_⟩
      exact lt_of_lt_of_le ((hσk k hk).2.2 p hpB)
        (le_trans (hδH_anti (min_le_left _ _)) (hδH_le _).2)
  have hσRaw_cont : ContinuousOn σRaw O₀ := by
    intro p (hp : d0 p < (7 / 4) * rk k₀)
    by_cases hex : ∃ y : Y₁, gr y = p
    · obtain ⟨y₀, rfl⟩ := hex
      suffices hca : ContinuousAt σRaw (gr y₀) from hca.continuousWithinAt
      rw [E₁.isEmbedding.continuousAt_iff, Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨K, hKk₀, hKm⟩ := hmOf_tendsto N
      have hμ_ge : ∀ k ≥ K, N ≤ μOf k := fun k hk =>
        le_min (hKm k hk) (hKm (k + 1) (Nat.le_succ_of_le hk))
      set δ := min (min (ε / 2) ((7 / 4) * rk k₀)) (rk K)
      have hδ : 0 < δ := lt_min (lt_min (half_pos hε) (by positivity)) (hrk_pos K)
      refine ⟨δ, hδ, fun q hq => ?_⟩
      change dist (E₁.emb (σRaw q)) (E₁.emb (σRaw (gr y₀))) < ε
      rw [hσRaw_gr y₀]
      have hqn : ‖q - gr y₀‖ < δ := by rwa [dist_eq_norm] at hq
      have hmem0 : gr y₀ ∈ E₀ := ⟨y₀, rfl⟩
      have hqd : d0 q < δ := (infDist_le_dist_of_mem hmem0).trans_lt hq
      by_cases hqE : ∃ y : Y₁, gr y = q
      · obtain ⟨y, rfl⟩ := hqE
        rw [hσRaw_gr, dist_eq_norm, ← hproj₁_gr y, ← hproj₁_gr y₀]
        exact lt_of_le_of_lt (hproj₁_norm _ _)
          (lt_trans hqn (lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _))
            (half_lt_self hε)))
      · have hq0 : 0 < d0 q := (hd0_pos_iff q).2 hqE
        have hqtop : d0 q < 2 * rk k₀ := by
          have : δ ≤ (7 / 4) * rk k₀ := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith [hrk_pos k₀]
        have hσq : σRaw q = bandMap (hshell_idx hq0 hqtop).choose q := by
          dsimp only [σRaw]; rw [dif_neg hqE, dif_pos ⟨hq0, hqtop⟩]
        set k := (hshell_idx hq0 hqtop).choose
        obtain ⟨hkk₀, hk1, hk2⟩ := (hshell_idx hq0 hqtop).choose_spec
        have hkK : K ≤ k := by
          by_contra hlt; push Not at hlt
          have h1 : rk K < rk k :=
            pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
          linarith [min_le_right (min (ε / 2) ((7 / 4) * rk k₀)) (rk K)]
        have herr : ‖E₁.emb (σRaw q) - proj₁ q‖ < ε / 2 := by
          rw [hσq]
          refine lt_trans (hσRaw_g_err k hkk₀ hk1 hk2).2 ?_
          refine lt_of_le_of_lt ?_ hN
          dsimp [εm]
          exact one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (hμ_ge k hkK) 1)
        have hpr : ‖proj₁ q - E₁.emb y₀‖ < ε / 2 := by
          rw [← hproj₁_gr y₀]
          exact lt_of_le_of_lt (hproj₁_norm _ _)
            (lt_of_lt_of_le hqn (le_trans (min_le_left _ _) (min_le_left _ _)))
        rw [dist_eq_norm]
        have := norm_sub_le_norm_sub_add_norm_sub (E₁.emb (σRaw q)) (proj₁ q) (E₁.emb y₀)
        linarith
    · have hp0 : 0 < d0 p := (hd0_pos_iff p).2 hex
      have hptop : d0 p < 2 * rk k₀ := by linarith [hrk_pos k₀]
      obtain ⟨k, hkk₀, hk1, hk2⟩ := hshell_idx hp0 hptop
      -- Either `d0 p < (7 / 4) * rk k` (in `Uk k`) or `k > k₀` and `d0 p ∈ Uk (k - 1)`!
      rcases lt_or_ge (d0 p) ((7 / 4) * rk k) with hlt | hge
      · have ho : IsOpen {q | (3 / 4) * rk k < d0 q ∧ d0 q < (7 / 4) * rk k} :=
          (isOpen_lt continuous_const hd0_cont).inter (isOpen_lt hd0_cont continuous_const)
        exact (((hband_cont k hkk₀).congr fun q ⟨ha, hb⟩ => hσRaw_Uk k hkk₀ q ha hb).continuousAt
          (ho.mem_nhds ⟨by linarith [hrk_pos k], hlt⟩)).continuousWithinAt
      · have hkgt : k₀ < k := by
          by_contra hle; have heq : k = k₀ := le_antisymm (not_lt.1 hle) hkk₀
          subst heq; linarith
        set j := k - 1
        have hjk₀ : k₀ ≤ j := by omega
        have hrkj : rk k = rk j / 2 := by
          have : k = j + 1 := by omega
          rw [this, hrk_succ]
        have ho : IsOpen {q | (3 / 4) * rk j < d0 q ∧ d0 q < (7 / 4) * rk j} :=
          (isOpen_lt continuous_const hd0_cont).inter (isOpen_lt hd0_cont continuous_const)
        exact (((hband_cont j hjk₀).congr fun q ⟨ha, hb⟩ => hσRaw_Uk j hjk₀ q ha hb).continuousAt
          (ho.mem_nhds ⟨by linarith [hrk_pos j], by linarith [hrk_pos j]⟩)).continuousWithinAt
  have hσRaw_g : ∀ p ∈ O₀, g (σRaw p) = baseMap p := by
    intro p (hp : d0 p < (7 / 4) * rk k₀)
    by_cases hex : ∃ y : Y₁, gr y = p
    · obtain ⟨y, rfl⟩ := hex
      rw [hσRaw_gr]; dsimp only [baseMap]
      rw [hproj₂_gr, dif_pos (E₂.range_subset ⟨g y, rfl⟩), E₂.ret_emb]
    · have hp0 : 0 < d0 p := (hd0_pos_iff p).2 hex
      have hptop : d0 p < 2 * rk k₀ := by linarith [hrk_pos k₀]
      dsimp only [σRaw]; rw [dif_neg hex, dif_pos ⟨hp0, hptop⟩]
      obtain ⟨hkk₀, hk1, hk2⟩ := (hshell_idx hp0 hptop).choose_spec
      exact (hσRaw_g_err _ hkk₀ hk1 hk2).1
  -- Pull back `O₀` and `σRaw` along `emb12 : Y₁ × Y₂ → (Fin M → ℝ)`.
  let emb12 : Y₁ × Y₂ → (Fin M → ℝ) := fun q => pairM (E₁.emb q.1) (E₂.emb q.2)
  have hemb12 : Continuous emb12 :=
    hpairM.comp ((E₁.isEmbedding.continuous.comp continuous_fst).prodMk
      (E₂.isEmbedding.continuous.comp continuous_snd))
  let O : Set (Y₁ × Y₂) := emb12 ⁻¹' O₀
  have hO_diag : ∀ y : Y₁, (y, g y) ∈ O := fun y => by
    change d0 (gr y) < (7 / 4) * rk k₀
    have hmem : gr y ∈ E₀ := ⟨y, rfl⟩
    have : d0 (gr y) = 0 := infDist_zero_of_mem hmem
    rw [this]; positivity
  refine ⟨O, hO_diag, hO₀_open.preimage hemb12,
    fun q => σRaw (emb12 q.1),
    hσRaw_cont.comp_continuous (hemb12.comp continuous_subtype_val) fun q => q.2,
    fun q => ?_, fun y => hσRaw_gr y⟩
  rw [hσRaw_g _ q.2]; dsimp only [baseMap]
  have hpr : proj₂ (emb12 q.1) = E₂.emb q.1.2 := funext fun j => by simp [proj₂, emb12, pairM]
  rw [hpr, dif_pos (E₂.range_subset ⟨q.1.2, rfl⟩), E₂.ret_emb]

/-! ## Section 5: Global diagonal lifting over normal spaces and proof of `main` -/

/-- Every continuous acyclic Serre fibration between finite Hausdorff CW complexes is soft (in the
sense of Shchepin) with respect to every closed pair `(X, A)` with `X` normal. -/
theorem acyclicSerreFibration_soft_of_normal
    {Y₁ : Type u} {Y₂ : Type v} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [T2Space Y₁] [T2Space Y₂]
    [Topology.CWComplex (univ : Set Y₁)] [Topology.CWComplex (univ : Set Y₂)]
    [Topology.CWComplex.Finite (univ : Set Y₁)] [Topology.CWComplex.Finite (univ : Set Y₂)]
    {g : Y₁ → Y₂} (hg : IsAcyclicSerreFibration g)
    {X : Type w} [TopologicalSpace X] [NormalSpace X]
    {A : Set X} (hA : IsClosed A) :
    IsSoftForPair g A := by
  classical
  intro f h hf hh hcomm
  obtain ⟨s, hs, hsg⟩ := exists_global_section hg.1 hg.2
  by_cases hne : Nonempty Y₁
  · have : Nonempty Y₁ := hne
    obtain ⟨K, hK, hK0, hK1, hKg⟩ := exists_fiberwise_contraction hg.1 hg.2 hs hsg
    obtain ⟨E₁⟩ := exists_compactENR Y₁
    obtain ⟨E₂⟩ := exists_compactENR Y₂
    obtain ⟨O, hO_diag, hO_open, σ, hσ_cont, hσ_g, hσ_diag⟩ :=
      exists_local_slicing E₁ E₂ hg.1
    -- Step 1: Tietze extension of `E₁.emb ∘ f : A → (Fin E₁.dim → ℝ)` to all of `X`.
    obtain ⟨f₀, hf₀⟩ := ContinuousMap.exists_restrict_eq hA
      ⟨fun a : A => E₁.emb (f a), E₁.isEmbedding.continuous.comp hf⟩
    have hf₀_A : ∀ a : A, f₀ a.1 = E₁.emb (f a) := fun a =>
      congr_arg (fun m : C(A, Fin E₁.dim → ℝ) => m a) hf₀
    -- Step 2: Retract back into `Y₁` on the open neighborhood `U₀ = f₀ ⁻¹' E₁.nbhd ⊇ A`.
    let U₀ : Set X := f₀ ⁻¹' E₁.nbhd
    have hU₀_open : IsOpen U₀ := E₁.isOpen_nbhd.preimage f₀.continuous
    have hAU₀ : A ⊆ U₀ := fun x hx => by
      change f₀ x ∈ E₁.nbhd; rw [hf₀_A ⟨x, hx⟩]; exact E₁.range_subset ⟨_, rfl⟩
    let f₁ : U₀ → Y₁ := fun u => E₁.ret ⟨f₀ u.1, u.2⟩
    have hf₁_cont : Continuous f₁ :=
      E₁.continuous_ret.comp (Continuous.subtype_mk (f₀.continuous.comp continuous_subtype_val) _)
    have hf₁_A : ∀ a : A, f₁ ⟨a.1, hAU₀ a.2⟩ = f a := fun a => by
      dsimp only [f₁]
      have : (⟨f₀ a.1, hAU₀ a.2⟩ : E₁.nbhd) =
          ⟨E₁.emb (f a), E₁.range_subset ⟨f a, rfl⟩⟩ := Subtype.ext (hf₀_A a)
      rw [this, E₁.ret_emb]
    -- Step 3: Straighten fiberwise via `σ` on open `U = {x ∈ U₀ | (f₁ x, h x) ∈ O} ⊇ A`.
    let W : Set U₀ := {u : U₀ | (f₁ u, h u.1) ∈ O}
    have hW_open : IsOpen W :=
      hO_open.preimage (hf₁_cont.prodMk (hh.comp continuous_subtype_val))
    let U : Set X := (Subtype.val : U₀ → X) '' W
    have hU_open : IsOpen U := hU₀_open.isOpenMap_subtype_val W hW_open
    have hU_iff : ∀ x : X, x ∈ U ↔ ∃ hx : x ∈ U₀, (f₁ ⟨x, hx⟩, h x) ∈ O := fun x =>
      ⟨fun ⟨⟨_, hx⟩, hw, heq⟩ => heq ▸ ⟨hx, hw⟩, fun ⟨hx, hw⟩ => ⟨⟨x, hx⟩, hw, rfl⟩⟩
    have hAU : A ⊆ U := fun x hx => (hU_iff x).2 ⟨hAU₀ hx, by
      rw [hf₁_A ⟨x, hx⟩, ← hcomm ⟨x, hx⟩]; exact hO_diag (f ⟨x, hx⟩)⟩
    let f₂ : U → Y₁ := fun u =>
      let hu := (hU_iff u.1).1 u.2
      σ ⟨(f₁ ⟨u.1, hu.1⟩, h u.1), hu.2⟩
    have hf₂_cont : Continuous f₂ :=
      hσ_cont.comp (Continuous.subtype_mk
        ((hf₁_cont.comp (Continuous.subtype_mk continuous_subtype_val
          fun u => ((hU_iff u.1).1 u.2).1)).prodMk (hh.comp continuous_subtype_val)) _)
    have hf₂_A : ∀ a : A, f₂ ⟨a.1, hAU a.2⟩ = f a := fun a => by
      set hu := (hU_iff a.1).1 (hAU a.2)
      have heq : (⟨(f₁ ⟨a.1, hu.1⟩, h a.1), hu.2⟩ : O) =
          ⟨(f a, g (f a)), hO_diag (f a)⟩ :=
        Subtype.ext (Prod.ext (hf₁_A a) (hcomm a).symm)
      change σ ⟨(f₁ ⟨a.1, hu.1⟩, h a.1), hu.2⟩ = f a
      rw [heq, hσ_diag]
    have hf₂_g : ∀ u : U, g (f₂ u) = h u.1 := fun u => hσ_g _
    -- Step 4: Normal separation + Urysohn tapering along `K` into the global section `s ∘ h`.
    obtain ⟨V, hV_open, hAV, hclV⟩ := normal_exists_closure_subset hA hU_open hAU
    obtain ⟨θ, hθA, hθV, hθI⟩ := exists_continuous_zero_one_of_isClosed
      hA hV_open.isClosed_compl (disjoint_compl_right_iff_subset.2 hAV)
    let θI : X → I := fun x => ⟨θ x, hθI x⟩
    have hθI_cont : Continuous θI := Continuous.subtype_mk θ.continuous _
    let F : X → Y₁ := fun x =>
      if hx : x ∈ U then K (f₂ ⟨x, hx⟩, θI x) else s (h x)
    have hF_cont : Continuous F := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x ∈ U
      · let gU : U → Y₁ := fun u => K (f₂ u, θI u.1)
        have hgU : Continuous gU :=
          hK.comp (hf₂_cont.prodMk (hθI_cont.comp continuous_subtype_val))
        have hca : ContinuousAt (fun u : U => F u.1) ⟨x, hx⟩ :=
          (hgU.congr fun u => by change gU u = if h : u.1 ∈ U then _ else _; rw [dif_pos u.2]).continuousAt
        have hnh : Filter.map (Subtype.val : U → X) (nhds ⟨x, hx⟩) = nhds x :=
          hU_open.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩
        rw [ContinuousAt, ← hnh, Filter.tendsto_map'_iff]; exact hca
      · have hxcl : x ∈ (closure V)ᶜ := fun hc => hx (hclV hc)
        have ho : (closure V)ᶜ ∈ nhds x := isClosed_closure.isOpen_compl.mem_nhds hxcl
        refine (hs.comp hh).continuousAt.congr (Filter.eventually_of_mem ho fun z hz => ?_)
        have hzV : z ∈ Vᶜ := fun hv => hz (subset_closure hv)
        have hθ1 : θI z = 1 := Subtype.ext (hθV hzV)
        change s (h z) = if hzU : z ∈ U then K (f₂ ⟨z, hzU⟩, θI z) else s (h z)
        split_ifs with hzU
        · rw [hθ1, hK1, hf₂_g]
        · rfl
    refine ⟨F, hF_cont, fun a => ?_, fun x => ?_⟩
    · dsimp only [F]; rw [dif_pos (hAU a.2), hf₂_A a]
      have hθ0 : θI a.1 = 0 := Subtype.ext (hθA a.2)
      rw [hθ0, hK0]
    · dsimp only [F]
      split_ifs with hx
      · rw [hKg, hf₂_g]
      · exact hsg (h x)
  · have : IsEmpty Y₁ := not_nonempty_iff.1 hne
    exact ⟨fun x => isEmptyElim (s (h x)),
      ⟨fun _ _ => isOpen_iff_forall_mem_open.2 fun x _ => isEmptyElim (s (h x))⟩,
      fun a => isEmptyElim (f a),
      fun x => isEmptyElim (s (h x))⟩

end MO408590

end

theorem OMA.solution : type_of% @OMA.S_mo_408590.main := by
  intro Y₁ Y₂ _ _ _ _ _ _ _ _ g _ hacyc X _ hX A hA
  have : PerfectlyNormalSpace (Set.univ : Set X) := hX Set.univ
  have : PerfectlyNormalSpace X :=
    (Homeomorph.Set.univ X).symm.isInducing.perfectlyNormalSpace
  exact MO408590.acyclicSerreFibration_soft_of_normal hacyc hA
