import OMAStatements.S_mo_369510

-- Problem: Does there exist an arbitrarily large bipartite graph that is critical of dimension 4?
-- Upstream: formal-conjectures statements/mo-369510.lean:0 (declaration OMA.S_mo_369510.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO369510

open OMA.S_mo_369510
open scoped RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def incRel {P L : Type} (rel : P → L → Prop) : Option P → Option L → Prop
  | some p, some l => rel p l
  | _, _ => True

def incGraph {P L : Type} (rel : P → L → Prop) :
    SimpleGraph (Option P ⊕ Option L) where
  Adj
    | .inl p, .inr l => incRel rel p l
    | .inr l, .inl p => incRel rel p l
    | _, _ => False
  symm := by
    constructor
    rintro (p | l) (p' | l') h <;> exact h
  loopless := by
    constructor
    rintro (p | l) h <;> exact h

theorem incGraph_colorable {P L : Type} (rel : P → L → Prop) :
    (incGraph rel).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => v.elim (fun _ => 0) (fun _ => 1)) ?_⟩
  rintro (p | l) (p' | l') h
  · exact h.elim
  · change (0 : Fin 2) ≠ 1
    decide
  · change (1 : Fin 2) ≠ 0
    decide
  · exact h.elim

-- A point or a line is represented by a nonzero homogeneous vector.
structure IncidenceModel {P L : Type} (rel : P → L → Prop) where
  point : P → E3
  line : L → E3
  point_ne_zero : ∀ p, point p ≠ 0
  line_ne_zero : ∀ l, line l ≠ 0
  point_separate : ∀ p p' (r : ℝ), point p = r • point p' → p = p'
  line_separate : ∀ l l' (r : ℝ), line l = r • line l' → l = l'
  incident : ∀ p l, rel p l → ⟪line l, point p⟫ = 0

noncomputable def invertVec (x : E3) : E3 := (‖x‖ ^ 2)⁻¹ • x

theorem sq_norm_smul (r : ℝ) (x : E3) :
    ‖r • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem sq_norm_ne_zero {x : E3} (hx : x ≠ 0) : ‖x‖ ^ 2 ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.mpr hx)

theorem sq_norm_invertVec {x : E3} (hx : x ≠ 0) :
    ‖invertVec x‖ ^ 2 = (‖x‖ ^ 2)⁻¹ := by
  rw [invertVec, sq_norm_smul]
  field_simp [sq_norm_ne_zero hx]

theorem invertVec_involution : Function.Involutive invertVec := by
  intro x
  by_cases hx : x = 0
  · simp [hx, invertVec]
  · rw [invertVec, sq_norm_invertVec hx, inv_inv, invertVec, smul_smul,
      mul_inv_cancel₀ (sq_norm_ne_zero hx), one_smul]

theorem norm_eq_one_of_sq {x : E3} (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

-- Inversion about the left anchor transforms points and unit spheres into incidences.
theorem incidence_from_drawing {P L : Type} {rel : P → L → Prop}
    (draw : Drawable (incGraph rel) 3) : Nonempty (IncidenceModel rel) := by
  obtain ⟨f, hinj, hf⟩ := draw
  let o := f (.inl none)
  let b := f (.inr none) - o
  let a (p : P) := f (.inl (some p)) - o
  let q (l : L) := f (.inr (some l)) - o
  have len₀ : ‖b‖ = 1 :=
    (dist_eq_norm _ _).symm.trans (hf (.inr none) (.inl none) trivial)
  have lenq (l) : ‖q l‖ = 1 :=
    (dist_eq_norm _ _).symm.trans (hf (.inr (some l)) (.inl none) trivial)
  have ha0 (p) : a p ≠ 0 := by
    intro h
    have he := hinj (sub_eq_zero.mp h)
    cases he
  have hq0 (l) : q l - b ≠ 0 := by
    intro h
    have he := hinj (sub_left_inj.mp (sub_eq_zero.mp h))
    cases he
  have hpa (p) : 2 * ⟪a p, b⟫ = ‖a p‖ ^ 2 := by
    have h : ‖a p - b‖ = 1 := by
      rw [show a p - b = f (.inl (some p)) - f (.inr none) by
        dsimp [a, b]
        abel, ← dist_eq_norm]
      exact hf _ _ trivial
    have hs := norm_sub_sq_real (a p) b
    rw [h, len₀] at hs
    linarith
  have hlq (l) : 2 * ⟪q l - b, b⟫ = -‖q l - b‖ ^ 2 := by
    have hs := norm_sub_sq_real (q l) b
    rw [lenq, len₀] at hs
    rw [inner_sub_left, real_inner_self_eq_norm_sq, len₀]
    linarith
  have hx (p) : ⟪invertVec (a p), b⟫ = 1 / 2 := by
    rw [invertVec, real_inner_smul_left, ← div_eq_inv_mul]
    apply (div_eq_iff (sq_norm_ne_zero (ha0 p))).2
    linarith [hpa p]
  refine ⟨{ point := fun p => invertVec (a p)
            line := fun l => q l - b
            point_ne_zero := ?_
            line_ne_zero := hq0
            point_separate := ?_
            line_separate := ?_
            incident := ?_ }⟩
  · intro p h
    have hh := hx p
    rw [h, inner_zero_left] at hh
    norm_num at hh
  · intro p p' r he
    have hr : r = 1 := by
      have hh := hx p
      rw [he, real_inner_smul_left, hx p'] at hh
      linarith
    rw [hr, one_smul] at he
    have h' := invertVec_involution.injective he
    exact Option.some.inj (Sum.inl.inj (hinj (sub_left_inj.mp h')))
  · intro l l' r he
    have hr : r ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at he
      exact hq0 l he
    have hh := hlq l
    rw [he, real_inner_smul_left, sq_norm_smul] at hh
    have hmul : r * (r - 1) * ‖q l' - b‖ ^ 2 = 0 := by
      linear_combination hh - r * hlq l'
    have hr₁ : r = 1 := by
      have hs : r * (r - 1) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right (sq_norm_ne_zero (hq0 l'))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left hr)
    rw [hr₁, one_smul] at he
    exact Option.some.inj (Sum.inr.inj (hinj (sub_left_inj.mp (sub_left_inj.mp he))))
  · intro p l hp
    have hd : ‖a p - q l‖ = 1 := by
      rw [show a p - q l = f (.inl (some p)) - f (.inr (some l)) by
        dsimp [a, q]
        abel, ← dist_eq_norm]
      exact hf _ _ hp
    have hs := norm_sub_sq_real (a p) (q l)
    rw [hd, lenq] at hs
    rw [real_inner_comm, invertVec, real_inner_smul_left, inner_sub_right]
    have he : ⟪a p, q l⟫ - ⟪a p, b⟫ = 0 := by linarith [hpa p]
    rw [he, mul_zero]

noncomputable def lineVec (b l : E3) : E3 :=
  b - (2 * ⟪b, l⟫ / ‖l‖ ^ 2) • l

theorem lineVec_norm (b l : E3) (hb : ‖b‖ = 1) (hl : l ≠ 0) :
    ‖lineVec b l‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [lineVec, norm_sub_sq_real, hb, real_inner_smul_right, sq_norm_smul]
  field_simp [sq_norm_ne_zero hl]
  ring

theorem incidence_to_drawing {P L : Type} {rel : P → L → Prop}
    (M : IncidenceModel rel) (b : E3) (hb : ‖b‖ = 1)
    (hp : ∀ p, ⟪M.point p, b⟫ ≠ 0)
    (hl : ∀ l, ⟪b, M.line l⟫ ≠ 0)
    (havoid : ∀ p, ‖M.point p‖ ^ 2 ≠ 4 * ⟪M.point p, b⟫ ^ 2) :
    Drawable (incGraph rel) 3 := by
  let c (p : P) : ℝ := (2 * ⟪M.point p, b⟫)⁻¹
  have hc (p) : c p ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) (hp p))
  let x (p : P) := c p • M.point p
  have hx0 (p) : x p ≠ 0 := smul_ne_zero (hc p) (M.point_ne_zero p)
  let a (p : P) := invertVec (x p)
  let q (l : L) := lineVec b (M.line l)
  let d (l : L) := 2 * ⟪b, M.line l⟫ / ‖M.line l‖ ^ 2
  have hd0 (l) : d l ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (hl l)) (sq_norm_ne_zero (M.line_ne_zero l))
  have hq (l) : ‖q l‖ = 1 := lineVec_norm _ _ hb (M.line_ne_zero l)
  have hqb (l) : q l ≠ b := by
    intro he
    change b - d l • M.line l = b at he
    exact smul_ne_zero (hd0 l) (M.line_ne_zero l) (sub_eq_self.mp he)
  have ha0 (p) : a p ≠ 0 := smul_ne_zero (inv_ne_zero (sq_norm_ne_zero (hx0 p))) (hx0 p)
  have hpa (p) : 2 * ⟪a p, b⟫ = ‖a p‖ ^ 2 := by
    dsimp [a]
    rw [sq_norm_invertVec (hx0 p), invertVec, real_inner_smul_left]
    change 2 * ((‖x p‖ ^ 2)⁻¹ * ⟪c p • M.point p, b⟫) = (‖x p‖ ^ 2)⁻¹
    rw [real_inner_smul_left]
    dsimp [c]
    field_simp [hp p, sq_norm_ne_zero (hx0 p)]
  have han (p) : ‖a p‖ ≠ 1 := by
    intro he
    have hs := sq_norm_invertVec (hx0 p)
    change ‖a p‖ ^ 2 = _ at hs
    rw [he, one_pow, eq_comm, inv_eq_one, show x p = c p • M.point p from rfl,
      sq_norm_smul] at hs
    dsimp [c] at hs
    apply havoid p
    field_simp [hp p] at hs
    nlinarith
  have hai : Function.Injective a := by
    intro p p' he
    have hx := invertVec_involution.injective he
    exact M.point_separate p p' ((c p)⁻¹ * c p') (by
      change c p • M.point p = c p' • M.point p' at hx
      rw [← smul_smul, ← hx, smul_smul, inv_mul_cancel₀ (hc p), one_smul])
  have hqi : Function.Injective q := by
    intro l l' he
    change b - d l • M.line l = b - d l' • M.line l' at he
    have hd := sub_right_inj.mp he
    exact M.line_separate l l' ((d l)⁻¹ * d l') (by
      rw [← smul_smul, ← hd, smul_smul, inv_mul_cancel₀ (hd0 l), one_smul])
  let f : Option P ⊕ Option L → E3
    | .inl none => 0
    | .inl (some p) => a p
    | .inr none => b
    | .inr (some l) => q l
  have hb0 : b ≠ 0 := by intro h; simp [h] at hb
  have hq0 (l) : q l ≠ 0 := by
    intro h
    have hh := hq l
    simp [h] at hh
  refine ⟨f, ?_, ?_⟩
  · rintro ((_|p)|(_|l)) ((_|p')|(_|l')) h
    · rfl
    · exact (ha0 p' h.symm).elim
    · exact (hb0 h.symm).elim
    · exact (hq0 l' h.symm).elim
    · exact (ha0 p h).elim
    · rw [hai h]
    · exact (han p (congrArg norm h |>.trans hb)).elim
    · exact (han p (congrArg norm h |>.trans (hq l'))).elim
    · exact (hb0 h).elim
    · exact (han p' (congrArg norm h.symm |>.trans hb)).elim
    · rfl
    · exact (hqb l' h.symm).elim
    · exact (hq0 l h).elim
    · exact (han p' (congrArg norm h.symm |>.trans (hq l))).elim
    · exact (hqb l h).elim
    · rw [hqi h]
  · have cross (p : Option P) (l : Option L) (h : incRel rel p l) :
        dist (f (.inl p)) (f (.inr l)) = 1 := by
      rcases p with _ | p <;> rcases l with _ | l
      · simpa [f, dist_eq_norm] using hb
      · simpa [f, dist_eq_norm] using hq l
      · rw [dist_eq_norm]
        apply norm_eq_one_of_sq
        change ‖a p - b‖ ^ 2 = 1
        rw [norm_sub_sq_real, hb, ← hpa]
        ring
      · rw [dist_eq_norm]
        apply norm_eq_one_of_sq
        change ‖a p - q l‖ ^ 2 = 1
        have hh : ⟪a p, q l⟫ = ⟪a p, b⟫ := by
          change ⟪a p, b - d l • M.line l⟫ = _
          rw [inner_sub_right, real_inner_smul_right]
          have hi : ⟪a p, M.line l⟫ = 0 := by
            rw [real_inner_comm]
            change ⟪M.line l, (‖x p‖ ^ 2)⁻¹ • (c p • M.point p)⟫ = 0
            rw [real_inner_smul_right, real_inner_smul_right, M.incident p l h,
              mul_zero, mul_zero]
          rw [hi, mul_zero, sub_zero]
        rw [norm_sub_sq_real, hq, hh, ← hpa]
        ring
    rintro (p | l) (p' | l') h
    · exact h.elim
    · exact cross p l' h
    · exact (dist_comm _ _).trans (cross p' l h)
    · exact h.elim

end MO369510

namespace MO369510

open scoped RealInnerProductSpace

inductive LadderPoint (ι : Type)
  | infinity
  | vertical
  | diagonal
  | lower : ι → LadderPoint ι
  | upper : ι → LadderPoint ι
  deriving Fintype

inductive LadderLine (ι : Type)
  | horizon
  | lower
  | upper
  | vertical : ι → LadderLine ι
  | diagonal : ι → LadderLine ι
  deriving Fintype

def ladderRel {ι : Type} (next : ι → ι) (keep : ι → Prop) :
    LadderPoint ι → LadderLine ι → Prop
  | .infinity, .horizon | .infinity, .lower | .infinity, .upper => True
  | .vertical, .horizon | .diagonal, .horizon => True
  | .vertical, .vertical _ | .diagonal, .diagonal _ => True
  | .lower _, .lower | .upper _, .upper => True
  | .lower i, .vertical j | .upper i, .vertical j | .upper i, .diagonal j => i = j
  | .lower i, .diagonal j => i = next j ∧ keep j
  | _, _ => False

theorem independent_pair {l m : E3} (hl : l ≠ 0) (hm : ∀ r : ℝ, m ≠ r • l) :
    LinearIndependent ℝ ![l, m] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  by_cases ht : t = 0
  · refine ⟨?_, ht⟩
    have he : s • l = 0 := by simpa [ht] using h
    exact (smul_eq_zero.mp he).resolve_right hl
  · exfalso
    apply hm (-(t⁻¹ * s))
    have he : t • m = -(s • l) := eq_neg_of_add_eq_zero_right h
    calc
      m = t⁻¹ • (t • m) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = (-(t⁻¹ * s)) • l := by rw [he, smul_neg, smul_smul, neg_smul]

theorem common_direction {l m d z : E3} (hl : l ≠ 0) (hm : ∀ r : ℝ, m ≠ r • l)
    (hd : d ≠ 0) (hld : ⟪l, d⟫ = 0) (hmd : ⟪m, d⟫ = 0)
    (hlz : ⟪l, z⟫ = 0) (hmz : ⟪m, z⟫ = 0) :
    ∃ r : ℝ, z = r • d := by
  let S := Submodule.span ℝ (Set.range ![l, m])
  let K := S.orthogonal
  have hS : Module.finrank ℝ S = 2 := by
    simpa [S] using finrank_span_eq_card (independent_pair hl hm)
  have hK : Module.finrank ℝ K = 1 := by
    have h := S.finrank_add_finrank_orthogonal
    change Module.finrank ℝ S + Module.finrank ℝ K = Module.finrank ℝ E3 at h
    rw [hS, finrank_euclideanSpace, Fintype.card_fin] at h
    omega
  have mem (x : E3) (hx : ⟪l, x⟫ = 0) (hy : ⟪m, x⟫ = 0) : x ∈ K := by
    apply (Submodule.mem_orthogonal S x).2
    have hle : S ≤ (Submodule.span ℝ {x}).orthogonal := by
      refine Submodule.span_le.2 ?_
      rintro y ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 hx
      · exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 hy
    intro y hy'
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hle hy')
  have he : Submodule.span ℝ {d} = K :=
    Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).2 (mem d hld hmd))
      ((finrank_span_singleton hd).trans hK.symm)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (he ▸ mem z hlz hmz)
  exact ⟨r, hr.symm⟩

-- Normalize at the horizon. Every first step has the same nonzero component
-- in the vertical direction, and the cyclic sum of all steps is zero.
theorem ladder_impossible {ι : Type} [Fintype ι] [Nonempty ι] (next : Equiv.Perm ι)
    (A : IncidenceModel (ladderRel next (fun _ => True))) : False := by
  let I := A.point .infinity
  let P := A.point .vertical
  let Q := A.point .diagonal
  let H := A.line .horizon
  let L := A.line .lower
  let M := A.line .upper
  let U (i : ι) := A.line (.vertical i)
  let V (i : ι) := A.line (.diagonal i)
  have hI : I ≠ 0 := A.point_ne_zero _
  have hP : P ≠ 0 := A.point_ne_zero _
  have hH : H ≠ 0 := A.line_ne_zero _
  have hL : L ≠ 0 := A.line_ne_zero _
  have hHL (r : ℝ) : L ≠ r • H := by intro h; cases A.line_separate _ _ _ h
  have hHM (r : ℝ) : M ≠ r • H := by intro h; cases A.line_separate _ _ _ h
  have hLM (r : ℝ) : M ≠ r • L := by intro h; cases A.line_separate _ _ _ h
  have hHU (i : ι) (r : ℝ) : U i ≠ r • H := by intro h; cases A.line_separate _ _ _ h
  have hHV (i : ι) (r : ℝ) : V i ≠ r • H := by intro h; cases A.line_separate _ _ _ h
  have hQP (r : ℝ) : Q ≠ r • P := by intro h; cases A.point_separate _ _ _ h
  have hHI : ⟪H, I⟫ = 0 := A.incident _ _ trivial
  have hLI : ⟪L, I⟫ = 0 := A.incident _ _ trivial
  have hMI : ⟪M, I⟫ = 0 := A.incident _ _ trivial
  have hHP : ⟪H, P⟫ = 0 := A.incident _ _ trivial
  have hHQ : ⟪H, Q⟫ = 0 := A.incident _ _ trivial
  have hMP : ⟪M, P⟫ ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := common_direction hH hHM hI hHI hMI hHP h
    cases A.point_separate _ _ _ hr
  have hXraw (i : ι) : ⟪H, A.point (.lower i)⟫ ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ :=
      common_direction hH hHL hI hHI hLI h (A.incident _ _ trivial)
    cases A.point_separate _ _ _ hr
  have hYraw (i : ι) : ⟪H, A.point (.upper i)⟫ ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ :=
      common_direction hH hHM hI hHI hMI h (A.incident _ _ trivial)
    cases A.point_separate _ _ _ hr
  let X (i : ι) := (⟪H, A.point (.lower i)⟫)⁻¹ • A.point (.lower i)
  let Y (i : ι) := (⟪H, A.point (.upper i)⟫)⁻¹ • A.point (.upper i)
  have hHX (i : ι) : ⟪H, X i⟫ = 1 := by
    dsimp [X]
    rw [real_inner_smul_right, inv_mul_cancel₀ (hXraw i)]
  have hHY (i : ι) : ⟪H, Y i⟫ = 1 := by
    dsimp [Y]
    rw [real_inner_smul_right, inv_mul_cancel₀ (hYraw i)]
  have hX (i : ι) (l : LadderLine ι) (h : ladderRel next (fun _ => True) (.lower i) l) :
      ⟪A.line l, X i⟫ = 0 := by
    dsimp [X]
    rw [real_inner_smul_right, A.incident _ _ h, mul_zero]
  have hY (i : ι) (l : LadderLine ι) (h : ladderRel next (fun _ => True) (.upper i) l) :
      ⟪A.line l, Y i⟫ = 0 := by
    dsimp [Y]
    rw [real_inner_smul_right, A.incident _ _ h, mul_zero]
  have hMX (i : ι) : ⟪M, X i⟫ ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := common_direction hL hLM hI hLI hMI (hX i .lower trivial) h
    have he := hHX i
    rw [hr, real_inner_smul_right, hHI, mul_zero] at he
    norm_num at he
  have hsame (i j : ι) : ⟪M, X i⟫ = ⟪M, X j⟫ := by
    have hh : ⟪H, X i - X j⟫ = 0 := by rw [inner_sub_right, hHX, hHX, sub_self]
    have hl : ⟪L, X i - X j⟫ = 0 := by
      rw [inner_sub_right, hX i .lower trivial, hX j .lower trivial, sub_self]
    obtain ⟨r, hr⟩ := common_direction hH hHL hI hHI hLI hh hl
    have hz : ⟪M, X i - X j⟫ = 0 := by
      rw [hr, real_inner_smul_right, hMI, mul_zero]
    exact sub_eq_zero.mp (by simpa only [inner_sub_right] using hz)
  have su (i : ι) : ∃ r : ℝ, Y i - X i = r • P := by
    refine common_direction hH (hHU i) hP hHP (A.incident _ _ trivial) ?_ ?_
    · rw [inner_sub_right, hHY, hHX, sub_self]
    · rw [inner_sub_right, hY i (.vertical i) rfl, hX i (.vertical i) rfl, sub_self]
  have sv (i : ι) : ∃ r : ℝ, X (next i) - Y i = r • Q := by
    refine common_direction hH (hHV i) (A.point_ne_zero _) hHQ (A.incident _ _ trivial) ?_ ?_
    · rw [inner_sub_right, hHX, hHY, sub_self]
    · rw [inner_sub_right, hX (next i) (.diagonal i) ⟨rfl, trivial⟩,
        hY i (.diagonal i) rfl, sub_self]
  choose u hu using su
  choose v hv using sv
  have huM (i : ι) : u i * ⟪M, P⟫ = -⟪M, X i⟫ := by
    rw [← real_inner_smul_right, ← hu, inner_sub_right, hY i .upper trivial, zero_sub]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have huconst (i) : u i = u i₀ := by
    apply mul_right_cancel₀ hMP
    rw [huM, huM, hsame i i₀]
  have htelescope :
      (∑ i, u i) • P + (∑ i, v i) • Q = 0 := by
    rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    simp_rw [← hu, ← hv]
    have he (i : ι) : Y i - X i + (X (next i) - Y i) = X (next i) - X i := by abel
    simp_rw [he, Finset.sum_sub_distrib, Equiv.sum_comp next X, sub_self]
  have hzero := ((LinearIndependent.pair_iff.mp (independent_pair hP hQP)) _ _ htelescope).1
  simp_rw [huconst] at hzero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hzero
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz := (mul_eq_zero.mp hzero).resolve_left hcard
  have hcontr := huM i₀
  rw [hz, zero_mul, eq_comm, neg_eq_zero] at hcontr
  exact hMX i₀ hcontr

end MO369510

namespace MO369510

open OMA.S_mo_369510
open scoped RealInnerProductSpace

def xyz (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

@[simp] theorem xyz_zero (x y z : ℝ) : (xyz x y z).ofLp 0 = x := rfl
@[simp] theorem xyz_one (x y z : ℝ) : (xyz x y z).ofLp 1 = y := rfl
@[simp] theorem xyz_two (x y z : ℝ) : (xyz x y z).ofLp 2 = z := rfl

theorem inner_xyz (x y z x' y' z' : ℝ) :
    ⟪xyz x y z, xyz x' y' z'⟫ = x * x' + y * y' + z * z' := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

theorem norm_xyz (x y z : ℝ) :
    ‖xyz x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_xyz]
  ring

-- After cutting the cycle, number the remaining steps along two parallel lines.
def ladderPointVec {ι : Type} (t : ι → ℕ) : LadderPoint ι → E3
  | .infinity => xyz 1 0 0
  | .vertical => xyz 0 1 0
  | .diagonal => xyz (-3) 1 0
  | .lower i => xyz (3 * t i) 0 1
  | .upper i => xyz (3 * t i) 1 1

def ladderLineVec {ι : Type} (t : ι → ℕ) : LadderLine ι → E3
  | .horizon => xyz 0 0 1
  | .lower => xyz 0 1 0
  | .upper => xyz 0 1 (-1)
  | .vertical i => xyz 1 0 (-3 * t i)
  | .diagonal i => xyz 1 3 (-3 * (t i + 1))

theorem ladderPointVec_ne_zero {ι : Type} (t : ι → ℕ) (p : LadderPoint ι) :
    ladderPointVec t p ≠ 0 := by
  intro h
  have h₀ := congrArg (fun x : E3 => x.ofLp 0) h
  have h₁ := congrArg (fun x : E3 => x.ofLp 1) h
  have h₂ := congrArg (fun x : E3 => x.ofLp 2) h
  cases p <;> norm_num [ladderPointVec, WithLp.ofLp_zero] at *

theorem ladderLineVec_ne_zero {ι : Type} (t : ι → ℕ) (l : LadderLine ι) :
    ladderLineVec t l ≠ 0 := by
  intro h
  have h₀ := congrArg (fun x : E3 => x.ofLp 0) h
  have h₁ := congrArg (fun x : E3 => x.ofLp 1) h
  have h₂ := congrArg (fun x : E3 => x.ofLp 2) h
  cases l <;> norm_num [ladderLineVec, WithLp.ofLp_zero] at *

theorem ladderPointVec_separate {ι : Type} {t : ι → ℕ} (ht : Function.Injective t)
    (p q : LadderPoint ι) (r : ℝ) (h : ladderPointVec t p = r • ladderPointVec t q) :
    p = q := by
  have h₀ := congrArg (fun x : E3 => x.ofLp 0) h
  have h₁ := congrArg (fun x : E3 => x.ofLp 1) h
  have h₂ := congrArg (fun x : E3 => x.ofLp 2) h
  cases p <;> cases q <;>
    simp [ladderPointVec, smul_eq_mul] at h₀ h₁ h₂
  all_goals first
    | rfl
    | (exfalso; linarith)
    | exfalso
      have hr : r = 0 := by linarith
      subst r
      norm_num at *
    | rename_i i j
      have hr : r = 1 := by linarith
      subst r
      have hcast : (t i : ℝ) = (t j : ℝ) := by linarith
      congr 1
      exact ht (by exact_mod_cast hcast)

theorem ladderLineVec_separate {ι : Type} {t : ι → ℕ} (ht : Function.Injective t)
    (l m : LadderLine ι) (r : ℝ) (h : ladderLineVec t l = r • ladderLineVec t m) :
    l = m := by
  have h₀ := congrArg (fun x : E3 => x.ofLp 0) h
  have h₁ := congrArg (fun x : E3 => x.ofLp 1) h
  have h₂ := congrArg (fun x : E3 => x.ofLp 2) h
  cases l <;> cases m <;>
    simp [ladderLineVec, smul_eq_mul] at h₀ h₁ h₂
  all_goals first
    | rfl
    | (exfalso; linarith)
    | exfalso
      have hr : r = 0 := by linarith
      subst r
      norm_num at *
    | rename_i i j
      have hr : r = 1 := by linarith
      subst r
      have hcast : (t i : ℝ) = (t j : ℝ) := by linarith
      congr 1
      exact ht (by exact_mod_cast hcast)

def ladderModel {ι : Type} (next : ι → ι) (keep : ι → Prop)
    (t : ι → ℕ) (ht : Function.Injective t) (hstep : ∀ i, keep i → t (next i) = t i + 1) :
    IncidenceModel (ladderRel next keep) where
  point := ladderPointVec t
  line := ladderLineVec t
  point_ne_zero := ladderPointVec_ne_zero t
  line_ne_zero := ladderLineVec_ne_zero t
  point_separate := ladderPointVec_separate ht
  line_separate := ladderLineVec_separate ht
  incident := by
    intro p l h
    cases p <;> cases l <;> simp [ladderRel] at h
    all_goals try subst_vars
    all_goals simp [ladderPointVec, ladderLineVec, inner_xyz]
    case lower.diagonal =>
      obtain ⟨rfl, hk⟩ := h
      rw [hstep _ hk, Nat.cast_add, Nat.cast_one]
      ring
    case upper.diagonal => ring

theorem ladderPointVec_inner_ne_zero {ι : Type} (t : ι → ℕ) (p : LadderPoint ι) :
    ⟪ladderPointVec t p, xyz 1 4 100⟫ ≠ 0 := by
  cases p <;> norm_num [ladderPointVec, inner_xyz]
  all_goals apply ne_of_gt; positivity

theorem ladderLineVec_inner_ne_zero {ι : Type} (t : ι → ℕ) (l : LadderLine ι) :
    ⟪xyz 1 4 100, ladderLineVec t l⟫ ≠ 0 := by
  cases l <;> norm_num [ladderLineVec, inner_xyz]
  · rename_i i
    by_cases h : t i = 0
    · norm_num [h]
    · have ht : (1 : ℝ) ≤ t i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      intro he
      nlinarith
  · rename_i i
    have ht : (0 : ℝ) ≤ t i := by positivity
    intro he
    nlinarith

theorem ladderPointVec_norm_avoid {ι : Type} (t : ι → ℕ) (p : LadderPoint ι) :
    ‖ladderPointVec t p‖ ^ 2 * ‖xyz 1 4 100‖ ^ 2 ≠ 4 * ⟪ladderPointVec t p, xyz 1 4 100⟫ ^ 2 := by
  cases p <;> norm_num [ladderPointVec, inner_xyz, norm_xyz]
  all_goals
    rename_i i
    by_cases h : t i = 0
    · norm_num [h]
    · have ht : (1 : ℝ) ≤ t i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      intro he
      nlinarith [sq_nonneg ((t i : ℝ) - 1)]

theorem ladder_draw_if_numbered {ι : Type} (next : ι → ι) (keep : ι → Prop)
    (t : ι → ℕ) (ht : Function.Injective t) (hstep : ∀ i, keep i → t (next i) = t i + 1) :
    Drawable (incGraph (ladderRel next keep)) 3 := by
  let v := xyz 1 4 100
  have hv : v ≠ 0 := by
    intro he
    have h := congrArg (fun w : E3 => w.ofLp 0) he
    norm_num [v, WithLp.ofLp_zero] at h
  let b := (‖v‖)⁻¹ • v
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hb : ‖b‖ = 1 := by
    dsimp [b]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  apply incidence_to_drawing (ladderModel next keep t ht hstep) b hb
  · intro p
    change ⟪ladderPointVec t p, (‖v‖)⁻¹ • v⟫ ≠ 0
    rw [real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero hn) (ladderPointVec_inner_ne_zero t p)
  · intro l
    change ⟪(‖v‖)⁻¹ • v, ladderLineVec t l⟫ ≠ 0
    rw [real_inner_smul_left]
    exact mul_ne_zero (inv_ne_zero hn) (ladderLineVec_inner_ne_zero t l)
  · intro p he
    apply ladderPointVec_norm_avoid t p
    change ‖ladderPointVec t p‖ ^ 2 = 4 * ⟪ladderPointVec t p, (‖v‖)⁻¹ • v⟫ ^ 2 at he
    rw [real_inner_smul_right] at he
    field_simp [hn] at he
    exact he

end MO369510

namespace MO369510

open OMA.S_mo_369510
open scoped RealInnerProductSpace

theorem drawable_of_injective_map {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    {d : ℕ} (f : α → β) (hf : Function.Injective f)
    (hmap : ∀ u v, G.Adj u v → H.Adj (f u) (f v)) (hd : Drawable H d) :
    Drawable G d := by
  obtain ⟨g, hg, hadj⟩ := hd
  exact ⟨g ∘ f, hg.comp hf, fun u v h => hadj _ _ (hmap u v h)⟩

theorem drawable_subgraph {α : Type} {G : SimpleGraph α} (H : G.Subgraph) {d : ℕ}
    (h : Drawable G d) : Drawable H.coe d :=
  drawable_of_injective_map Subtype.val Subtype.val_injective
    (fun _ _ he => H.adj_sub he) h

theorem drawable_dim_mono {α : Type} {G : SimpleGraph α} {d e : ℕ}
    (h : d ≤ e) (hd : Drawable G d) : Drawable G e := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  let pad (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + k)) :=
    WithLp.toLp 2 (Fin.addCases x.ofLp (fun _ => 0))
  have hpad : Isometry pad := by
    apply Isometry.of_dist_eq
    intro x y
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_add]
    simp [pad]
  obtain ⟨f, hf, hadj⟩ := hd
  exact ⟨pad ∘ f, hpad.injective.comp hf, fun u v hu =>
    (hpad.dist_eq _ _).trans (hadj _ _ hu)⟩

def xyzw (x y z w : ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![x, y, z, w]

@[simp] theorem xyzw_zero (x y z w : ℝ) : (xyzw x y z w).ofLp 0 = x := rfl
@[simp] theorem xyzw_one (x y z w : ℝ) : (xyzw x y z w).ofLp 1 = y := rfl
@[simp] theorem xyzw_two (x y z w : ℝ) : (xyzw x y z w).ofLp 2 = z := rfl
@[simp] theorem xyzw_three (x y z w : ℝ) : (xyzw x y z w).ofLp 3 = w := rfl

theorem incGraph_draw4 {P L : Type} [Fintype P] [Fintype L] (rel : P → L → Prop) :
    Drawable (incGraph rel) 4 := by
  classical
  let e := Fintype.equivFin (Option P ⊕ Option L)
  let x (v : Option P ⊕ Option L) : ℝ := ((e v).val + 2 : ℝ)⁻¹
  have hxpos (v) : 0 < x v := by dsimp [x]; positivity
  have hxle (v) : x v ≤ 1 / 2 := by
    dsimp [x]
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have hnonneg : (0 : ℝ) ≤ (e v).val := by positivity
    linarith
  have hxi : Function.Injective x := by
    intro v w h
    have he := inv_injective h
    change ((e v).val : ℝ) + 2 = ((e w).val : ℝ) + 2 at he
    apply e.injective
    apply Fin.ext
    exact_mod_cast (add_right_cancel he)
  let y (v : Option P ⊕ Option L) : ℝ := Real.sqrt (1 / 2 - x v ^ 2)
  have hy (v) : y v ^ 2 = 1 / 2 - x v ^ 2 := by
    dsimp [y]
    apply Real.sq_sqrt
    have hsq := (sq_le_sq₀ (hxpos v).le (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 (hxle v)
    linarith
  let f : Option P ⊕ Option L → EuclideanSpace ℝ (Fin 4)
    | .inl p => xyzw (x (.inl p)) (y (.inl p)) 0 0
    | .inr l => xyzw 0 0 (x (.inr l)) (y (.inr l))
  refine ⟨f, ?_, ?_⟩
  · rintro (p | l) (p' | l') h
    · apply hxi
      exact congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w.ofLp 0) h
    · have he : x (.inl p) = 0 :=
        congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w.ofLp 0) h
      exact ((hxpos _).ne' he).elim
    · have he : x (.inl p') = 0 :=
        congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w.ofLp 0) h.symm
      exact ((hxpos _).ne' he).elim
    · apply hxi
      exact congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w.ofLp 2) h
  · have cross (p : Option P) (l : Option L) : dist (f (.inl p)) (f (.inr l)) = 1 := by
      rw [dist_eq_norm]
      have he : ‖f (.inl p) - f (.inr l)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [f, WithLp.ofLp_sub, Pi.sub_apply, xyzw_zero, xyzw_one,
          xyzw_two, xyzw_three, sub_zero, zero_sub, Real.norm_eq_abs, sq_abs, neg_sq, hy]
        ring
      nlinarith [norm_nonneg (f (.inl p) - f (.inr l))]
    rintro (p | l) (p' | l') h
    · exact h.elim
    · exact cross p l'
    · exact (dist_comm _ _).trans (cross p' l)
    · exact h.elim

theorem coeSubgraph_top_eq {α : Type} {G : SimpleGraph α} (H : G.Subgraph) :
    SimpleGraph.Subgraph.coeSubgraph (⊤ : H.coe.Subgraph) = H := by
  apply SimpleGraph.Subgraph.ext
  · change Subtype.val '' (⊤ : H.coe.Subgraph).verts = H.verts
    rw [SimpleGraph.Subgraph.verts_top]
    ext v
    constructor
    · rintro ⟨x, -, rfl⟩
      exact x.property
    · intro hv
      exact ⟨⟨v, hv⟩, Set.mem_univ _, rfl⟩
  · funext u v
    apply propext
    rw [SimpleGraph.Subgraph.coeSubgraph_adj]
    constructor
    · rintro ⟨hu, hv, h⟩
      exact SimpleGraph.Subgraph.top_adj.1 h
    · intro he
      exact ⟨H.edge_vert he, H.edge_vert (H.symm.symm _ _ he),
        SimpleGraph.Subgraph.top_adj.2 he⟩

theorem drawable_of_coeSubgraph {α : Type} {G : SimpleGraph α} {H : G.Subgraph}
    (K : H.coe.Subgraph) {d : ℕ} (h : Drawable (SimpleGraph.Subgraph.coeSubgraph K).coe d) :
    Drawable K.coe d := by
  let f (v : K.verts) : (SimpleGraph.Subgraph.coeSubgraph K).verts := ⟨v.val.val, ⟨v.val, v.property, rfl⟩⟩
  have hf : Function.Injective f := by
    intro a b he
    have hv : a.val.val = b.val.val :=
      congrArg (fun v : (SimpleGraph.Subgraph.coeSubgraph K).verts => v.val) he
    exact Subtype.ext (Subtype.ext hv)
  apply drawable_of_injective_map f hf _ h
  intro u v he
  exact (SimpleGraph.Subgraph.coeSubgraph_adj K _ _).2 ⟨u.val.property, v.val.property, he⟩

theorem dim_four_of_draw4_not3 {α : Type} {G : SimpleGraph α}
    (h4 : Drawable G 4) (h3 : ¬ Drawable G 3) : udim G = 4 := by
  have hu : udim G ≤ 4 := Nat.sInf_le h4
  refine le_antisymm hu ?_
  by_contra! he
  have hdraw : Drawable G (udim G) := Nat.sInf_mem (s := {n : ℕ | Drawable G n}) ⟨4, h4⟩
  exact h3 (drawable_dim_mono (by omega) hdraw)

-- Minimize among subgraphs that still have no drawing in three dimensions.
theorem exists_critical_subgraph {α : Type} [Finite α] {G : SimpleGraph α}
    (h4 : Drawable G 4) (h3 : ¬ Drawable G 3) :
    ∃ H : G.Subgraph, ¬ Drawable H.coe 3 ∧ DimCritical H.coe ∧ udim H.coe = 4 := by
  classical
  have htop : ¬ Drawable (⊤ : G.Subgraph).coe 3 := by
    intro hd
    let f (v : α) : (⊤ : G.Subgraph).verts := ⟨v, by simp⟩
    have hf : Function.Injective f := fun _ _ he => congrArg Subtype.val he
    exact h3 (drawable_of_injective_map f hf
      (fun _ _ he => SimpleGraph.Subgraph.top_adj.2 he) hd)
  obtain ⟨H, hH⟩ := (Set.toFinite {S : G.Subgraph | ¬ Drawable S.coe 3}).exists_minimal ⟨⊤, htop⟩
  have hH3 : ¬ Drawable H.coe 3 := hH.prop
  have hdim := dim_four_of_draw4_not3 (drawable_subgraph H h4) hH3
  refine ⟨H, hH3, ?_, hdim⟩
  intro K hK
  have hd : Drawable (SimpleGraph.Subgraph.coeSubgraph K).coe 3 := by
    by_contra hn
    have he := hH.eq_of_le hn (SimpleGraph.Subgraph.coeSubgraph_le K)
    apply hK
    exact (SimpleGraph.Subgraph.coeSubgraph_injective H) (he.trans (coeSubgraph_top_eq H).symm)
  have hle : udim K.coe ≤ 3 := Nat.sInf_le (drawable_of_coeSubgraph K hd)
  omega

def pushSubgraph {α β : Type} (e : α ≃ β) {G : SimpleGraph β}
    (K : (G.comap e).Subgraph) : G.Subgraph where
  verts := e.symm ⁻¹' K.verts
  Adj u v := K.Adj (e.symm u) (e.symm v)
  adj_sub := by
    intro u v h
    have hh := K.adj_sub h
    change G.Adj (e (e.symm u)) (e (e.symm v)) at hh
    simpa using hh
  edge_vert := fun h => K.edge_vert h
  symm := ⟨fun u v h => K.symm.symm _ _ h⟩

theorem comap_udim {α β : Type} (e : α ≃ β) (G : SimpleGraph β) :
    udim (G.comap e) = udim G := by
  unfold udim
  congr 1
  ext d
  constructor
  · exact drawable_of_injective_map e.symm e.symm.injective
      (fun u v h => by change G.Adj (e (e.symm u)) (e (e.symm v)); simpa using h)
  · exact drawable_of_injective_map e e.injective (fun _ _ h => h)

theorem comap_dimCritical {α β : Type} (e : α ≃ β) {G : SimpleGraph β}
    (hc : DimCritical G) : DimCritical (G.comap e) := by
  intro K hk
  let H := pushSubgraph e K
  have hv (v : α) : v ∈ K.verts ↔ e v ∈ H.verts := by simp [H, pushSubgraph]
  have ha (u v : α) : K.Adj u v ↔ H.Adj (e u) (e v) := by simp [H, pushSubgraph]
  have hH : H ≠ ⊤ := by
    intro hh
    apply hk
    apply SimpleGraph.Subgraph.ext
    · rw [SimpleGraph.Subgraph.verts_top]
      ext v
      simpa [hh] using hv v
    · funext u v
      apply propext
      rw [SimpleGraph.Subgraph.top_adj]
      exact (ha u v).trans (by rw [hh, SimpleGraph.Subgraph.top_adj]; rfl)
  let ee : K.verts ≃ H.verts := e.subtypeEquiv hv
  have he : H.coe.comap ee = K.coe := by
    ext u v
    exact (ha u.val v.val).symm
  rw [comap_udim e G, ← he, comap_udim ee H.coe]
  exact hc H hH

abbrev ladderGraph {ι : Type} (next : ι → ι) :=
  incGraph (ladderRel next (fun _ => True))

theorem ladder_draw_except {n : ℕ} [NeZero n] [Fact (1 < n)] (j : ZMod n) :
    Drawable (incGraph (ladderRel (Equiv.addRight (1 : ZMod n)) (fun i => i ≠ j))) 3 := by
  let t (i : ZMod n) := (i - j - 1).val
  apply ladder_draw_if_numbered _ _ t
  · intro i k h
    have hh := ZMod.val_injective n h
    change i - j - 1 = k - j - 1 at hh
    exact sub_left_inj.mp (sub_left_inj.mp hh)
  · intro i hi
    have hlt : (i - j - 1).val + 1 < n := by
      have hv := ZMod.val_lt (i - j - 1)
      by_contra! hge
      have he : (i - j - 1).val + 1 = n := by omega
      have hz : i - j - 1 + 1 = 0 := by
        calc
          _ = (((i - j - 1).val + 1 : ℕ) : ZMod n) := by
            rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
          _ = 0 := by rw [he, ZMod.natCast_self]
      exact hi (sub_eq_zero.mp (by simpa using hz))
    have he : i + 1 - j - 1 = i - j - 1 + 1 := by abel
    change (i + 1 - j - 1).val = (i - j - 1).val + 1
    rw [he, ZMod.val_add_of_lt (by rwa [ZMod.val_one]), ZMod.val_one]

theorem ladder_cross_keep {ι : Type} (next : ι → ι) (j : ι)
    (p : Option (LadderPoint ι)) (l : Option (LadderLine ι))
    (hl : l ≠ some (.diagonal j))
    (h : incRel (ladderRel next (fun _ => True)) p l) :
    incRel (ladderRel next (fun i => i ≠ j)) p l := by
  rcases p with _ | p <;> rcases l with _ | l
  · trivial
  · trivial
  · trivial
  · cases p <;> cases l <;> first | exact h | exact ⟨h.1, fun he => hl (by rw [he])⟩

theorem missing_diagonal_drawable {n : ℕ} [NeZero n] [Fact (1 < n)] (j : ZMod n)
    (H : (ladderGraph (Equiv.addRight (1 : ZMod n))).Subgraph)
    (hj : Sum.inr (some (LadderLine.diagonal j)) ∉ H.verts) : Drawable H.coe 3 := by
  apply drawable_of_injective_map Subtype.val Subtype.val_injective _ (ladder_draw_except j)
  rintro ⟨p | l, hp⟩ ⟨p' | l', hp'⟩ h
  · exact (H.adj_sub h).elim
  · exact ladder_cross_keep _ j p l' (fun he => hj (he ▸ hp')) (H.adj_sub h)
  · exact ladder_cross_keep _ j p' l (fun he => hj (he ▸ hp)) (H.adj_sub h)
  · exact (H.adj_sub h).elim

theorem exists_ladder_critical (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      G.Colorable 2 ∧ DimCritical G ∧ udim G = 4 := by
  classical
  let k := N + 2
  let : NeZero k := ⟨by omega⟩
  let : Fact (1 < k) := ⟨by omega⟩
  let next := Equiv.addRight (1 : ZMod k)
  let G := ladderGraph next
  have h3 : ¬ Drawable G 3 := by
    intro h
    obtain ⟨M⟩ := incidence_from_drawing h
    exact ladder_impossible next M
  obtain ⟨H, hH3, hHcrit, hHdim⟩ := exists_critical_subgraph (incGraph_draw4 _) h3
  have hmem (j : ZMod k) : Sum.inr (some (LadderLine.diagonal j)) ∈ H.verts := by
    by_contra h
    exact hH3 (missing_diagonal_drawable j H h)
  let e := (Fintype.equivFin H.verts).symm
  have hk : k ≤ Fintype.card H.verts := by
    calc
      k = Fintype.card (ZMod k) := (ZMod.card k).symm
      _ ≤ Fintype.card H.verts := by
        apply Fintype.card_le_of_injective (fun j => (⟨Sum.inr (some (LadderLine.diagonal j)), hmem j⟩ : H.verts))
        intro j j' he
        exact LadderLine.diagonal.inj (Option.some.inj (Sum.inr.inj (congrArg Subtype.val he)))
  have hcol := SimpleGraph.Colorable.of_hom H.hom (incGraph_colorable (ladderRel next (fun _ => True)))
  exact ⟨Fintype.card H.verts, by omega, H.coe.comap e,
    hcol.of_hom (SimpleGraph.Iso.comap e H.coe).toHom,
    comap_dimCritical e hHcrit, (comap_udim e H.coe).trans hHdim⟩

end MO369510

theorem OMA.solution : type_of% @OMA.S_mo_369510.main := by
  exact MO369510.exists_ladder_critical
