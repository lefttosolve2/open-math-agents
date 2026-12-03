import OMAStatements.S_mo_183158
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic

namespace D8PuncturedSaddle
open Set
abbrev Point := ℝ × ℝ × ℝ

def naturals : Set ℝ := range (fun n : ℕ => (n : ℝ))
def Bad : Set Point := {p | p.1 ∈ naturals ∧ p.2.1 = p.1}
def S : Set Point := {p | p.2.2 = p.1 * p.2.1 ∧ p ∉ Bad}
def f (p : Point) : ℝ := p.2.2 - p.1 * p.2.1
def ez : Point := (0, 0, 1)

theorem bad_closed : IsClosed Bad := by
  exact (Nat.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_fst).inter
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_fst)

theorem smooth_f : ContDiff ℝ ⊤ f := by unfold f; fun_prop

theorem derivative_nonzero (p : Point) : fderiv ℝ f p ≠ 0 := by
  have hf : DifferentiableAt ℝ f p := by unfold f; fun_prop
  have he : (fun t : ℝ => f (p + t • ez)) = fun t => f p + t := by
    funext t
    simp [f, ez] <;> ring
  have hlin : HasLineDerivAt ℝ f 1 p ez := by
    change HasDerivAt (fun t : ℝ => f (p + t • ez)) 1 0
    rw [he]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (f p)
  have hval : fderiv ℝ f p ez = 1 := (hf.hasFDerivAt.hasLineDerivAt ez).unique hlin
  intro hz
  simp [hz] at hval

def SmoothSurface (T : Set Point) : Prop :=
  ∀ p ∈ T, ∃ (U : Set Point) (g : Point → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ⊤ g U ∧
    (∀ q ∈ T ∩ U, fderiv ℝ g q ≠ 0) ∧
    T ∩ U = {q ∈ U | g q = 0}

def HasLine (T : Set Point) (p : Point) : Prop :=
  ∃ v : Point, v ≠ 0 ∧ ∀ t : ℝ, p + t • v ∈ T

def Exceptional (T : Set Point) : Set Point := {p | p ∈ T ∧ ¬ HasLine T p}

theorem smooth_surface : SmoothSurface S := by
  intro p hp
  refine ⟨Badᶜ, f, bad_closed.isOpen_compl, hp.2, smooth_f.contDiffOn, ?_, ?_⟩
  · intro q hq
    exact derivative_nonzero q
  · ext q
    simp [S, f, sub_eq_zero, and_assoc, and_left_comm, and_comm]

theorem vertical_line {p : Point} (hp : p ∈ S) (hx : p.1 ∉ naturals) : HasLine S p := by
  refine ⟨(0, 1, p.1), by simp, ?_⟩
  intro t
  constructor
  · change p.2.2 + t * p.1 = (p.1 + t * 0) * (p.2.1 + t * 1)
    nlinarith [hp.1]
  · intro hbad
    apply hx
    simpa using hbad.1

theorem horizontal_line {p : Point} (hp : p ∈ S) (hy : p.2.1 ∉ naturals) : HasLine S p := by
  refine ⟨(1, 0, p.2.1), by simp, ?_⟩
  intro t
  constructor
  · change p.2.2 + t * p.2.1 = (p.1 + t * 1) * (p.2.1 + t * 0)
    nlinarith [hp.1]
  · rintro ⟨hnat, he⟩
    apply hy
    have hxy : p.2.1 = p.1 + t := by simpa using he
    simpa [hxy] using hnat

theorem no_line_natural {p : Point} (hx : p.1 ∈ naturals) (hy : p.2.1 ∈ naturals) :
    ¬ HasLine S p := by
  rintro ⟨v, hv, hline⟩
  have h0 := (hline 0).1
  have h1 := (hline 1).1
  have hm := (hline (-1)).1
  change p.2.2 + 0 * v.2.2 = (p.1 + 0 * v.1) * (p.2.1 + 0 * v.2.1) at h0
  change p.2.2 + 1 * v.2.2 = (p.1 + 1 * v.1) * (p.2.1 + 1 * v.2.1) at h1
  change p.2.2 + -1 * v.2.2 = (p.1 + -1 * v.1) * (p.2.1 + -1 * v.2.1) at hm
  have hab : v.1 * v.2.1 = 0 := by nlinarith
  have hc : v.2.2 = p.1 * v.2.1 + p.2.1 * v.1 := by nlinarith
  rcases mul_eq_zero.mp hab with ha | hb
  · have hb : v.2.1 ≠ 0 := by
      intro hb
      apply hv
      exact Prod.ext ha (Prod.ext hb (by simpa [ha, hb] using hc))
    let t := (p.1 - p.2.1) / v.2.1
    apply (hline t).2
    constructor
    · change p.1 + t * v.1 ∈ naturals
      simpa [ha] using hx
    · change p.2.1 + t * v.2.1 = p.1 + t * v.1
      dsimp [t]
      rw [ha, mul_zero, add_zero, div_mul_cancel₀ _ hb]
      ring
  · have ha : v.1 ≠ 0 := by
      intro ha
      apply hv
      exact Prod.ext ha (Prod.ext hb (by simpa [ha, hb] using hc))
    let t := (p.2.1 - p.1) / v.1
    have ht : p.1 + t * v.1 = p.2.1 := by
      dsimp [t]
      rw [div_mul_cancel₀ _ ha]
      ring
    apply (hline t).2
    constructor
    · change p.1 + t * v.1 ∈ naturals
      rwa [ht]
    · change p.2.1 + t * v.2.1 = p.1 + t * v.1
      rw [hb, mul_zero, add_zero, ht]

def grid (mn : ℕ × ℕ) : Point := ((mn.1 : ℝ), (mn.2 : ℝ), (mn.1 : ℝ) * mn.2)

theorem exceptional_countable : (Exceptional S).Countable := by
  apply (countable_range grid).mono
  intro p hp
  have hx : p.1 ∈ naturals := by
    by_contra hn
    exact hp.2 (vertical_line hp.1 hn)
  have hy : p.2.1 ∈ naturals := by
    by_contra hn
    exact hp.2 (horizontal_line hp.1 hn)
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  change (m : ℝ) = p.1 at hm
  change (n : ℝ) = p.2.1 at hn
  refine ⟨(m, n), ?_⟩
  apply Prod.ext hm
  apply Prod.ext hn
  change (m : ℝ) * n = p.2.2
  rw [hm, hn]
  exact hp.1.1.symm

def exceptionalPoint (k : ℕ) : Point := (((k + 1 : ℕ) : ℝ), 0, 0)

theorem exceptionalPoint_mem (k : ℕ) : exceptionalPoint k ∈ Exceptional S := by
  constructor
  · constructor
    · simp [exceptionalPoint]
    · rintro ⟨_, he⟩
      change (0 : ℝ) = ((k + 1 : ℕ) : ℝ) at he
      have hzero : k + 1 = 0 := by exact_mod_cast he.symm
      omega
  · apply no_line_natural
    · exact ⟨k + 1, rfl⟩
    · exact ⟨0, by norm_num [exceptionalPoint]⟩

theorem exceptionalPoint_injective : Function.Injective exceptionalPoint := by
  intro k l h
  have he := congrArg (fun p : Point => p.1) h
  change ((k + 1 : ℕ) : ℝ) = ((l + 1 : ℕ) : ℝ) at he
  have hn : k + 1 = l + 1 := by exact_mod_cast he
  omega

theorem exceptional_infinite : (Exceptional S).Infinite := by
  apply (Set.infinite_range_of_injective exceptionalPoint_injective).mono
  rintro p ⟨k, rfl⟩
  exact exceptionalPoint_mem k

theorem full_target : ∃ T : Set Point, SmoothSurface T ∧
    (Exceptional T).Countable ∧ (Exceptional T).Infinite :=
  ⟨S, smooth_surface, exceptional_countable, exceptional_infinite⟩

end D8PuncturedSaddle

/-- The punctured paraboloid has exactly countably infinitely many exceptional points. -/
theorem OMA.solution : type_of% @OMA.S_mo_183158.main := by
  exact D8PuncturedSaddle.full_target
