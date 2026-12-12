import OMAStatements.S_mo_115003
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open OMA.S_mo_115003 MeasureTheory ProbabilityTheory
namespace Regional
variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {K : Kernel X X} [IsMarkovKernel K] {m : ℕ} {f : X → ℝ}

lemma integr (hf : Test f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  refine Integrable.of_bound hf.1.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 x).1]
  exact (hf.2 x).2

lemma inRange {l u : ℝ} (hf : Test f) (hb : ∀ x, f x ∈ Set.Icc l u)
    (μ : Measure X) [IsProbabilityMeasure μ] : (∫ x, f x ∂μ) ∈ Set.Icc l u := by
  have a := integral_mono (integrable_const l) (integr hf μ) (fun x => (hb x).1)
  have b := integral_mono (integr hf μ) (integrable_const u) (fun x => (hb x).2)
  simpa using And.intro a b

lemma keep (K : Kernel X X) [IsMarkovKernel K] (hf : Test f) : Test (T K f) :=
  ⟨hf.1.stronglyMeasurable.integral_kernel.measurable,
    fun x => inRange hf hf.2 (K x)⟩

lemma keepN (K : Kernel X X) [IsMarkovKernel K] (hf : Test f) (n : ℕ) : Test ((T K)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact keep K ih

omit [IsMarkovKernel K] in
lemma stepBound (q : X → X → ℝ) (hq : ∀ x y, 0 ≤ q x y)
    (hi : ∀ x, Integrable (acc q x) π)
    (ha : ∀ g, Test g → ∀ x, (∫ y, acc q x y * g y ∂π) ≤ T K g x)
    (mode : X → Fin m) (w : Fin m → Fin m → ℝ)
    (hm : ∀ i, MeasurableSet {x | mode x = i})
    (hw : ∀ x y, w (mode x) (mode y) ≤ q x y ∧ w (mode x) (mode y) ≤ q y x)
    (hf : Test f) (x : X) (j : Fin m) :
    w (mode x) j * (∫ y in {z | mode z = j}, f y ∂π) ≤ T K f x := by
  have hg : Integrable (fun y => acc q x y * f y) π := by
    apply (hi x).mul_bdd (c := 1) hf.1.aestronglyMeasurable
    exact ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 y).1]
      exact (hf.2 y).2
  refine le_trans ?_ (ha f hf x)
  refine le_trans ?_ (setIntegral_le_integral (s := {z | mode z = j}) hg
    (ae_of_all _ fun y => mul_nonneg (le_min (hq x y) (hq y x)) (hf.2 y).1))
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((integr hf π).const_mul _).integrableOn hg.integrableOn (hm j) ?_
  intro y hy
  change mode y = j at hy
  rw [← hy]
  exact mul_le_mul_of_nonneg_right (le_min (hw x y).1 (hw x y).2) (hf.2 y).1

lemma propagate (mode : X → Fin m) (w : Fin m → Fin m → ℝ)
    (hm : ∀ i, MeasurableSet {x | mode x = i}) (hw : ∀ i j, 0 ≤ w i j)
    (hstep : ∀ g, Test g → ∀ x j,
       w (mode x) j * (∫ y in {z | mode z = j}, g y ∂π) ≤ T K g x)
    (hub : Fin m) (via : ℕ → Fin m → Fin m) (hf : Test f) (d : ℕ) (x : X) :
    routes (fun i => π.real {z | mode z = i}) w hub via d (mode x) *
      (∫ y in {z | mode z = hub}, f y ∂π) ≤ (T K)^[d+1] f x := by
  induction d generalizing x with
  | zero => exact hstep _ hf x hub
  | succ d ih =>
    let j := via d (mode x)
    let a := routes (fun i => π.real {z | mode z = i}) w hub via d j *
      (∫ y in {z | mode z = hub}, f y ∂π)
    have cmp : (∫ _ in {z | mode z = j}, a ∂π) ≤
        ∫ y in {z | mode z = j}, (T K)^[d+1] f y ∂π := by
      refine setIntegral_mono_on (integrable_const _)
        (integr (keepN K hf _) π).integrableOn (hm j) ?_
      intro y hy
      exact (show a = _ by unfold a; rw [← show mode y = j from hy]).le.trans (ih y)
    rw [setIntegral_const, smul_eq_mul] at cmp
    rw [Function.iterate_succ_apply' (T K) (d+1)]
    refine le_trans ?_ (hstep _ (keepN K hf (d+1)) x j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cmp (hw (mode x) j))
    simp only [routes, a, j, mul_assoc, le_refl]

lemma subtract (K : Kernel X X) [IsMarkovKernel K] {g : X → ℝ}
    (hf : Test f) (hg : Test g) (n : ℕ) :
    (T K)^[n] (fun y => f y - g y) = fun x => (T K)^[n] f x - (T K)^[n] g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' (T K) n f,
      Function.iterate_succ_apply' (T K) n g]
    funext x
    exact integral_sub (integr (keepN K hf n) (K x)) (integr (keepN K hg n) (K x))

lemma constant (K : Kernel X X) [IsMarkovKernel K] (n : ℕ) (a : ℝ) :
    (T K)^[n] (fun _ => a) = fun _ => a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp [T]


lemma shrink {E : Set X} {c ε : ℝ} {d : ℕ} (hE : MeasurableSet E)
    (hc : 0 ≤ c) (hε : ε ≤ 1) (hce : ε ≤ c * π.real E)
    (hblock : ∀ g, Test g → ∀ x, c * (∫ y in E, g y ∂π) ≤ (T K)^[d] g x)
    (hf : Test f) (k r : ℕ) :
    ∃ l u : ℝ, 0 ≤ l ∧ u ≤ 1 ∧ u-l ≤ (1-ε)^k ∧
      ∀ x, (T K)^[k*d+r] f x ∈ Set.Icc l u := by
  induction k with
  | zero => exact ⟨0,1,le_rfl,le_rfl,by simp,(keepN K hf _).2⟩
  | succ k ih =>
    obtain ⟨l,u,hl,hu,hw,hb⟩ := ih
    let g := (T K)^[k*d+r] f
    have hg : Test g := keepN K hf _
    have range := inRange hg hb π
    have hlu := range.1.trans range.2
    have low : Test (fun y => g y - l) :=
      ⟨hg.1.sub measurable_const, fun y => ⟨sub_nonneg.mpr (hb y).1,
        (sub_le_self _ hl).trans (hg.2 y).2⟩⟩
    have high : Test (fun y => u - g y) :=
      ⟨measurable_const.sub hg.1, fun y => ⟨sub_nonneg.mpr (hb y).2,
        (sub_le_self _ (hg.2 y).1).trans hu⟩⟩
    let L := c * (∫ y in E, g y - l ∂π)
    let U := c * (∫ y in E, u - g y ∂π)
    have posL : 0 ≤ L :=
      mul_nonneg hc (setIntegral_nonneg hE fun y _ => (low.2 y).1)
    have posU : 0 ≤ U :=
      mul_nonneg hc (setIntegral_nonneg hE fun y _ => (high.2 y).1)
    refine ⟨l+L,u-U,add_nonneg hl posL,(sub_le_self _ posU).trans hu,?_,?_⟩
    · have he : L+U = c * π.real E * (u-l) := by
        unfold L U
        rw [← mul_add, ← integral_add (integr low _) (integr high _)]
        simp only [show (fun y => g y - l + (u - g y)) = (fun _ => u-l) by funext; ring,
          setIntegral_const, smul_eq_mul, mul_assoc]
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right hce (sub_nonneg.mpr hlu),
        mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hε)]
    · intro x
      rw [show (k+1)*d+r = d+(k*d+r) by ring, Function.iterate_add_apply]
      change (T K)^[d] g x ∈ Set.Icc (l+L) (u-U)
      have tl : Test (fun _ : X => l) := ⟨measurable_const, fun _ => ⟨hl,hlu.trans hu⟩⟩
      have tu : Test (fun _ : X => u) := ⟨measurable_const, fun _ => ⟨hl.trans hlu,hu⟩⟩
      have hL := hblock _ low x
      have hU := hblock _ high x
      rw [subtract K hg tl, constant] at hL
      rw [subtract K tu hg, constant] at hU
      change L ≤ (T K)^[d] g x - l at hL
      change U ≤ u - (T K)^[d] g x at hU
      constructor <;> linarith


lemma conclude {E : Set X} {c ε : ℝ} {d : ℕ} (hE : MeasurableSet E)
    (hc : 0 ≤ c) (hε : ε ≤ 1) (hce : ε ≤ c * π.real E)
    (hblock : ∀ g, Test g → ∀ x, c * (∫ y in E, g y ∂π) ≤ (T K)^[d] g x)
    (hstat : ∀ g, Test g → (∫ x, T K g x ∂π) = ∫ x, g x ∂π)
    (k r : ℕ) (A : Set X) (hA : MeasurableSet A) (x : X) :
    |(T K)^[k*d+r] (A.indicator (fun _ => 1)) x - π.real A| ≤ (1-ε)^k := by
  let f : X → ℝ := A.indicator (fun _ => 1)
  have hf : Test f := by
    refine ⟨measurable_const.indicator hA, fun y => ?_⟩
    simp [f, Set.indicator]; split <;> norm_num
  have stat (n : ℕ) : (∫ y, (T K)^[n] f y ∂π) = π.real A := by
    induction n with
    | zero => simp [f, integral_indicator_const _ hA]
    | succ n ih => rw [Function.iterate_succ_apply', hstat _ (keepN K hf n), ih]
  obtain ⟨l,u,_,_,hw,hb⟩ := shrink hE hc hε hce hblock hf k r
  have hav := inRange (keepN K hf _) hb π
  rw [stat] at hav
  change |(T K)^[k*d+r] f x - π.real A| ≤ _
  rw [abs_le]
  constructor <;> linarith [(hb x).1,(hb x).2,hav.1,hav.2]
end Regional

theorem OMA.solution : type_of% @OMA.S_mo_115003.main := by
  intro X _ π _ K _ q hq hi hstat ha m mode w hm hw hrel hub via d ε mass hε he hc
  let b := routes mass w hub via d
  obtain ⟨i,_,hmin⟩ := Finset.univ.exists_min_image b ⟨hub,Finset.mem_univ _⟩
  have pos : 0 ≤ b i := by
    by_contra! h
    have hp : 0 ≤ mass hub := measureReal_nonneg
    exact (hε.trans_le (hc i)).not_ge (mul_nonpos_of_nonpos_of_nonneg h.le hp)
  apply Regional.conclude (K := K) (d := d+1) (hm hub) pos he (hc i) _ hstat
  intro g hg x
  refine le_trans (mul_le_mul_of_nonneg_right (hmin (mode x) (Finset.mem_univ _))
    (setIntegral_nonneg (hm hub) fun y _ => (hg.2 y).1)) ?_
  exact Regional.propagate mode w hm hw
    (fun _ h => Regional.stepBound q hq hi ha mode w hm hrel h) hub via hg d x

