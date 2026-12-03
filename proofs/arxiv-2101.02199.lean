import OMAStatements.S_arxiv_2101_02199
import Mathlib

open OMA.S_arxiv_2101_02199
open MeasureTheory ProbabilityTheory

namespace OMA.P_arxiv_2101_02199

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- swap `inl x ↔ inr x` for `x ∈ T` -/
def sw (T : Finset ι) : ι ⊕ ι → ι ⊕ ι
  | Sum.inl x => if x ∈ T then Sum.inr x else Sum.inl x
  | Sum.inr x => if x ∈ T then Sum.inl x else Sum.inr x

theorem sw_sw (T : Finset ι) (k : ι ⊕ ι) : sw T (sw T k) = k := by
  rcases k with x | x <;> by_cases h : x ∈ T <;> simp [sw, h]

def R (T : Finset ι) (z : ι ⊕ ι → ℝ) : ι ⊕ ι → ℝ := fun k => z (sw T k)

theorem measurable_R (T : Finset ι) : Measurable (R T) := by
  unfold R; exact measurable_pi_lambda _ (fun k => measurable_pi_apply _)

def G (f : (ι → ℝ) → ℝ) (S : Finset ι) (z : ι ⊕ ι → ℝ) : ℝ :=
  f (fun x => if x ∈ S then z (Sum.inr x) else z (Sum.inl x))

theorem measurable_G {f : (ι → ℝ) → ℝ} (hf : Measurable f) (S : Finset ι) : Measurable (G f S) := by
  unfold G
  refine hf.comp (measurable_pi_lambda _ (fun x => ?_))
  by_cases h : x ∈ S <;> simp only [h, if_true, if_false] <;> exact measurable_pi_apply _

theorem G_R (f : (ι → ℝ) → ℝ) (S T : Finset ι) (z : ι ⊕ ι → ℝ) :
    G f S (R T z) = G f (symmDiff S T) z := by
  unfold G R
  congr 1; funext x
  by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [sw, h1, h2, Finset.mem_symmDiff]

theorem map_R {μ : ι ⊕ ι → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ x, μ (Sum.inl x) = μ (Sum.inr x)) (T : Finset ι) :
    (Measure.pi μ).map (R T) = Measure.pi μ := by
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (measurable_R T) (MeasurableSet.univ_pi hs)]
  have : R T ⁻¹' (Set.pi Set.univ s) = Set.pi Set.univ (fun k => s (sw T k)) := by
    ext z; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, R]
    constructor
    · intro h k; have := h (sw T k); rwa [sw_sw] at this
    · intro h k; have := h (sw T k); rwa [sw_sw] at this
  rw [this, Measure.pi_pi]
  have hμ' : ∀ k, μ (sw T k) = μ k := by
    intro k
    rcases k with x | x <;> by_cases h : x ∈ T <;> simp [sw, h, hμ x]
  let e : Equiv.Perm (ι ⊕ ι) := ⟨sw T, sw T, sw_sw T, sw_sw T⟩
  calc ∏ k, μ k (s (sw T k)) = ∏ k, μ (e k) (s (e k)) := by
        refine Finset.prod_congr rfl (fun k _ => ?_)
        show μ k (s (sw T k)) = μ (sw T k) (s (sw T k))
        rw [hμ']
    _ = ∏ k, μ k (s k) := Equiv.prod_comp e (fun k => μ k (s k))

variable {ν : Measure (ι ⊕ ι → ℝ)}

theorem empty_symmDiff (S : Finset ι) : symmDiff (∅ : Finset ι) S = S := by
  ext x; simp [Finset.mem_symmDiff]

theorem integral_R (hν : ∀ T : Finset ι, ν.map (R T) = ν) (T : Finset ι)
    (Φ : (ι ⊕ ι → ℝ) → ℝ) (hΦ : Measurable Φ) :
    ∫ z, Φ z ∂ν = ∫ z, Φ (R T z) ∂ν := by
  conv_lhs => rw [← hν T]
  exact integral_map (measurable_R T).aemeasurable hΦ.aestronglyMeasurable

theorem memLp_G (hν : ∀ T : Finset ι, ν.map (R T) = ν) {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (h0 : MemLp (G f ∅) 2 ν) (S : Finset ι) : MemLp (G f S) 2 ν := by
  have : G f S = (G f ∅) ∘ (R S) := by
    funext z; simp [G_R, empty_symmDiff]
  rw [this, ← memLp_map_measure_iff ((measurable_G hf ∅).aestronglyMeasurable)
    (measurable_R S).aemeasurable, hν S]
  exact h0

theorem core (hν : ∀ T : Finset ι, ν.map (R T) = ν) {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    (h0 : MemLp (G f ∅) 2 ν) (S : Finset ι) :
    ∫ z, (G f ∅ z - G f Finset.univ z) * (G f ∅ z - G f S z) ∂ν ≤
      ∑ x ∈ S, ∫ z, (G f ∅ z - G f {x} z) ^ 2 ∂ν := by
  have hL := memLp_G hν hf h0
  have hm := measurable_G hf
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    set U : Finset ι := symmDiff Finset.univ {i} with hU
    have e1 : symmDiff S {i} = insert i S := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : x = i
      · subst hx; simp [hi]
      · simp [hx]
    have e2 : symmDiff (insert i S) {i} = S := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : x = i
      · subst hx; simp [hi]
      · simp [hx]
    have e3 : symmDiff {i} S = insert i S := by rw [symmDiff_comm, e1]
    have e4 : symmDiff (∅ : Finset ι) {i} = {i} := empty_symmDiff _
    have e5 : symmDiff {i} (Finset.univ : Finset ι) = U := by rw [symmDiff_comm]
    -- the four L² functions
    have hA : MemLp (fun z => G f ∅ z - G f Finset.univ z) 2 ν := (hL ∅).sub (hL _)
    have hD : MemLp (fun z => G f S z - G f (insert i S) z) 2 ν := (hL S).sub (hL _)
    have hB : MemLp (fun z => G f ∅ z - G f {i} z) 2 ν := (hL ∅).sub (hL _)
    have hC : MemLp (fun z => G f Finset.univ z - G f U z) 2 ν := (hL _).sub (hL _)
    have hE : MemLp (fun z => G f ∅ z - G f S z) 2 ν := (hL ∅).sub (hL _)
    have iAD : Integrable (fun z => (G f ∅ z - G f Finset.univ z) * (G f S z - G f (insert i S) z)) ν :=
      hA.integrable_mul hD
    have iAE : Integrable (fun z => (G f ∅ z - G f Finset.univ z) * (G f ∅ z - G f S z)) ν :=
      hA.integrable_mul hE
    have iB := hB.integrable_sq
    have iC := hC.integrable_sq
    have iD := hD.integrable_sq
    have iBD : Integrable (fun z => (G f ∅ z - G f {i} z) * (G f S z - G f (insert i S) z)) ν :=
      hB.integrable_mul hD
    have iCD : Integrable (fun z => (G f Finset.univ z - G f U z) * (G f S z - G f (insert i S) z)) ν :=
      hC.integrable_mul hD
    -- split
    have h1 : ∫ z, (G f ∅ z - G f Finset.univ z) * (G f ∅ z - G f (insert i S) z) ∂ν =
        ∫ z, (G f ∅ z - G f Finset.univ z) * (G f ∅ z - G f S z) ∂ν +
        ∫ z, (G f ∅ z - G f Finset.univ z) * (G f S z - G f (insert i S) z) ∂ν := by
      rw [← integral_add iAE iAD]
      congr 1; funext z; ring
    -- swap coordinate i
    have hsw : ∫ z, (G f ∅ z - G f Finset.univ z) * (G f S z - G f (insert i S) z) ∂ν =
        ∫ z, (G f {i} z - G f U z) * (G f (insert i S) z - G f S z) ∂ν := by
      rw [integral_R hν {i} (fun z => (G f ∅ z - G f Finset.univ z) * (G f S z - G f (insert i S) z))
        (((hm _).sub (hm _)).mul ((hm _).sub (hm _)))]
      simp only [G_R, e1, e2, e4, ← hU]
    have hDB : ∫ z, (G f S z - G f (insert i S) z) ^ 2 ∂ν = ∫ z, (G f ∅ z - G f {i} z) ^ 2 ∂ν := by
      rw [integral_R hν S (fun z => (G f ∅ z - G f {i} z) ^ 2) (((hm _).sub (hm _)).pow_const 2)]
      simp only [G_R, e3, empty_symmDiff]
    have hCB : ∫ z, (G f Finset.univ z - G f U z) ^ 2 ∂ν = ∫ z, (G f ∅ z - G f {i} z) ^ 2 ∂ν := by
      rw [integral_R hν Finset.univ (fun z => (G f ∅ z - G f {i} z) ^ 2)
        (((hm _).sub (hm _)).pow_const 2)]
      simp only [G_R, e5, empty_symmDiff]
    have iX : Integrable (fun z => (G f {i} z - G f U z) * (G f (insert i S) z - G f S z)) ν :=
      ((hL {i}).sub (hL U)).integrable_mul ((hL _).sub (hL S))
    have hsum : ∫ z, ((G f ∅ z - G f Finset.univ z) * (G f S z - G f (insert i S) z) +
          (G f {i} z - G f U z) * (G f (insert i S) z - G f S z)) ∂ν =
        ∫ z, (G f ∅ z - G f Finset.univ z) * (G f S z - G f (insert i S) z) ∂ν +
        ∫ z, (G f {i} z - G f U z) * (G f (insert i S) z - G f S z) ∂ν := integral_add iAD iX
    have hfun : (fun z => (G f ∅ z - G f Finset.univ z) * (G f S z - G f (insert i S) z) +
          (G f {i} z - G f U z) * (G f (insert i S) z - G f S z)) =
        (fun z => (G f ∅ z - G f {i} z) * (G f S z - G f (insert i S) z) -
          (G f Finset.univ z - G f U z) * (G f S z - G f (insert i S) z)) := by
      funext z; ring
    have h2 : 2 * ∫ z, (G f ∅ z - G f Finset.univ z) * (G f S z - G f (insert i S) z) ∂ν =
        ∫ z, ((G f ∅ z - G f {i} z) * (G f S z - G f (insert i S) z) -
          (G f Finset.univ z - G f U z) * (G f S z - G f (insert i S) z)) ∂ν := by
      rw [← hfun, hsum, ← hsw]; ring
    have h3 : ∫ z, ((G f ∅ z - G f {i} z) * (G f S z - G f (insert i S) z) -
          (G f Finset.univ z - G f U z) * (G f S z - G f (insert i S) z)) ∂ν ≤
        ∫ z, (((G f ∅ z - G f {i} z) ^ 2 + (G f Finset.univ z - G f U z) ^ 2) / 2 +
          (G f S z - G f (insert i S) z) ^ 2) ∂ν := by
      refine integral_mono (iBD.sub iCD) (((iB.add iC).div_const 2).add iD) (fun z => ?_)
      show (G f ∅ z - G f {i} z) * (G f S z - G f (insert i S) z) -
          (G f Finset.univ z - G f U z) * (G f S z - G f (insert i S) z) ≤
        ((G f ∅ z - G f {i} z) ^ 2 + (G f Finset.univ z - G f U z) ^ 2) / 2 +
          (G f S z - G f (insert i S) z) ^ 2
      nlinarith [sq_nonneg ((G f ∅ z - G f {i} z) - (G f S z - G f (insert i S) z)),
        sq_nonneg ((G f Finset.univ z - G f U z) + (G f S z - G f (insert i S) z))]
    have hs1 : ∫ z, (((G f ∅ z - G f {i} z) ^ 2 + (G f Finset.univ z - G f U z) ^ 2) / 2 +
          (G f S z - G f (insert i S) z) ^ 2) ∂ν =
        ∫ z, ((G f ∅ z - G f {i} z) ^ 2 + (G f Finset.univ z - G f U z) ^ 2) / 2 ∂ν +
        ∫ z, (G f S z - G f (insert i S) z) ^ 2 ∂ν := integral_add ((iB.add iC).div_const 2) iD
    have hs2 : ∫ z, ((G f ∅ z - G f {i} z) ^ 2 + (G f Finset.univ z - G f U z) ^ 2) / 2 ∂ν =
        (∫ z, ((G f ∅ z - G f {i} z) ^ 2 + (G f Finset.univ z - G f U z) ^ 2) ∂ν) / 2 :=
      integral_div 2 _
    have hs3 : ∫ z, ((G f ∅ z - G f {i} z) ^ 2 + (G f Finset.univ z - G f U z) ^ 2) ∂ν =
        ∫ z, (G f ∅ z - G f {i} z) ^ 2 ∂ν + ∫ z, (G f Finset.univ z - G f U z) ^ 2 ∂ν :=
      integral_add iB iC
    have h4 : ∫ z, (((G f ∅ z - G f {i} z) ^ 2 + (G f Finset.univ z - G f U z) ^ 2) / 2 +
          (G f S z - G f (insert i S) z) ^ 2) ∂ν = 2 * ∫ z, (G f ∅ z - G f {i} z) ^ 2 ∂ν := by
      rw [hs1, hs2, hs3, hDB, hCB]
      ring
    rw [h1]
    linarith

end OMA.P_arxiv_2101_02199

open OMA.P_arxiv_2101_02199 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_02199.main := by
  intro Ω ι _ _ _ P _ η η' f hη hη' hf hind hid hf2
  set ξ : ι ⊕ ι → Ω → ℝ := fun k => Sum.elim (fun x ω => η ω x) (fun x ω => η' ω x) k with hξ
  have hξm : ∀ k, Measurable (ξ k) := by
    rintro (x | x)
    · exact (measurable_pi_apply x).comp hη
    · exact (measurable_pi_apply x).comp hη'
  let X : Ω → (ι ⊕ ι → ℝ) := fun ω k => ξ k ω
  have hX : Measurable X := measurable_pi_lambda _ hξm
  set ν := P.map X with hνdef
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hX.aemeasurable
  haveI : ∀ k, IsProbabilityMeasure (P.map (ξ k)) :=
    fun k => Measure.isProbabilityMeasure_map (hξm k).aemeasurable
  have hpi : ν = Measure.pi (fun k => P.map (ξ k)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hξm k).aemeasurable)).1 hind
  have hν : ∀ T : Finset ι, ν.map (R T) = ν := by
    intro T; rw [hpi]; exact map_R (fun x => (hid x).map_eq) T
  have g0 : ∀ ω, G f ∅ (X ω) = f (η ω) := fun ω => by simp [G, X, ξ]
  have g1 : ∀ ω, G f Finset.univ (X ω) = f (η' ω) := fun ω => by simp [G, X, ξ]
  have gx : ∀ x ω, G f {x} (X ω) = f (Function.update (η ω) x (η' ω x)) := by
    intro x ω; unfold G; congr 1; funext y
    by_cases h : y = x
    · subst h; simp [X, ξ]
    · simp [X, ξ, h]
  have h0 : MemLp (G f ∅) 2 ν := by
    rw [hνdef, memLp_map_measure_iff (measurable_G hf ∅).aestronglyMeasurable hX.aemeasurable]
    have : G f ∅ ∘ X = fun ω => f (η ω) := funext g0
    rw [this]; exact hf2
  have hL := memLp_G hν hf h0
  have hm := measurable_G hf
  have tr : ∀ Φ : (ι ⊕ ι → ℝ) → ℝ, Measurable Φ → ∫ z, Φ z ∂ν = ∫ ω, Φ (X ω) ∂P :=
    fun Φ hΦ => integral_map hX.aemeasurable hΦ.aestronglyMeasurable
  have hindep : IndepFun (fun ω => f (η ω)) (fun ω => f (η' ω)) P := by
    have hI := hind.indepFun_finset (Finset.univ.image Sum.inl) (Finset.univ.image Sum.inr)
      (by rw [Finset.disjoint_left]; simp) hξm
    exact hI.comp (φ := fun u => f (fun x => u ⟨Sum.inl x, by simp⟩))
      (ψ := fun u => f (fun x => u ⟨Sum.inr x, by simp⟩))
      (hf.comp (measurable_pi_lambda _ fun x => measurable_pi_apply _))
      (hf.comp (measurable_pi_lambda _ fun x => measurable_pi_apply _))
  -- moments on ν
  have eu : symmDiff (∅ : Finset ι) Finset.univ = Finset.univ := empty_symmDiff _
  have m1 : ∫ z, G f Finset.univ z ∂ν = ∫ z, G f ∅ z ∂ν := by
    rw [integral_R hν Finset.univ (G f ∅) (hm _)]
    simp only [G_R, eu]
  have m2 : ∫ z, G f Finset.univ z ^ 2 ∂ν = ∫ z, G f ∅ z ^ 2 ∂ν := by
    rw [integral_R hν Finset.univ (fun z => G f ∅ z ^ 2) ((hm _).pow_const 2)]
    simp only [G_R, eu]
  have m3 : ∫ z, G f ∅ z * G f Finset.univ z ∂ν = (∫ z, G f ∅ z ∂ν) * ∫ z, G f ∅ z ∂ν := by
    rw [tr (fun z => G f ∅ z * G f Finset.univ z) ((hm _).mul (hm _))]
    simp only [g0, g1]
    have a : ∫ z, G f ∅ z ∂ν = ∫ ω, f (η ω) ∂P := by
      rw [tr _ (hm _)]; simp only [g0]
    have b : ∫ z, G f ∅ z ∂ν = ∫ ω, f (η' ω) ∂P := by
      rw [← m1, tr _ (hm _)]; simp only [g1]
    rw [hindep.integral_fun_mul_eq_mul_integral (hf.comp hη).aestronglyMeasurable
      (hf.comp hη').aestronglyMeasurable, a, b.symm.trans a]
  have hV : variance (fun ω => f (η ω)) P = ∫ z, G f ∅ z ^ 2 ∂ν - (∫ z, G f ∅ z ∂ν) ^ 2 := by
    rw [variance_eq_sub hf2, tr (fun z => G f ∅ z ^ 2) ((hm _).pow_const 2), tr _ (hm _)]
    simp only [g0, Pi.pow_apply]
  have i0 := (hL ∅).integrable_sq
  have i1 := (hL Finset.univ).integrable_sq
  have i01 : Integrable (fun z => G f ∅ z * G f Finset.univ z) ν := (hL ∅).integrable_mul (hL _)
  have hs1 : ∫ z, ((G f ∅ z ^ 2 + G f Finset.univ z ^ 2) - 2 * (G f ∅ z * G f Finset.univ z)) ∂ν =
      ∫ z, (G f ∅ z ^ 2 + G f Finset.univ z ^ 2) ∂ν - ∫ z, 2 * (G f ∅ z * G f Finset.univ z) ∂ν :=
    integral_sub (i0.add i1) (i01.const_mul 2)
  have hs2 : ∫ z, (G f ∅ z ^ 2 + G f Finset.univ z ^ 2) ∂ν =
      ∫ z, G f ∅ z ^ 2 ∂ν + ∫ z, G f Finset.univ z ^ 2 ∂ν := integral_add i0 i1
  have hs3 : ∫ z, 2 * (G f ∅ z * G f Finset.univ z) ∂ν =
      2 * ∫ z, G f ∅ z * G f Finset.univ z ∂ν := integral_const_mul 2 _
  have hfun : (fun z => (G f ∅ z - G f Finset.univ z) * (G f ∅ z - G f Finset.univ z)) =
      (fun z => (G f ∅ z ^ 2 + G f Finset.univ z ^ 2) - 2 * (G f ∅ z * G f Finset.univ z)) := by
    funext z; ring
  have hkey : ∫ z, (G f ∅ z - G f Finset.univ z) * (G f ∅ z - G f Finset.univ z) ∂ν =
      2 * variance (fun ω => f (η ω)) P := by
    rw [hfun, hs1, hs2, hs3, m2, m3, hV]; ring
  have hc := core hν hf h0 Finset.univ
  rw [hkey] at hc
  have hsum : ∑ x, ∫ z, (G f ∅ z - G f {x} z) ^ 2 ∂ν =
      ∑ x, ∫ ω, (f (η ω) - f (Function.update (η ω) x (η' ω x))) ^ 2 ∂P := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [tr (fun z => (G f ∅ z - G f {x} z) ^ 2) (((hm _).sub (hm _)).pow_const 2)]
    simp only [g0, gx]
  rw [hsum] at hc
  linarith
