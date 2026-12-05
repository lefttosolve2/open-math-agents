import OMAStatements.S_mo_392912
import Mathlib
open OMA.S_mo_392912 MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Counter392912
abbrev T := AddCircle (1 : ℝ)
instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
instance : IsProbabilityMeasure (volume : Measure T) := ⟨by simp [AddCircle.measure_univ]⟩
def g (w : T) : ℝ := min 1 ‖w‖
def f (x : Index 1) (w : T) : ℝ := g (w + (x 0 : T))
private lemma cg : Continuous g := continuous_const.min continuous_norm
private lemma cf (x : Index 1) : Continuous (f x) := cg.comp (continuous_id.add continuous_const)
private lemma fb (x : Index 1) (w : T) : |f x w| ≤ 1 := by simp [f,g,abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
private lemma lip (x y : Index 1) (w : T) : dist (f x w) (f y w) ≤ dist x y := by
  have h (a b : T) : dist (g a) (g b) ≤ dist a b := by
    have hh := norm_sub_norm_le a b
    have hh' := norm_sub_norm_le b a
    rw [norm_sub_rev] at hh'
    rw [Real.dist_eq, dist_eq_norm, abs_le]; unfold g; simp only [min_def]; split_ifs <;> constructor <;> linarith
  calc
    _ ≤ dist (w + (x 0 : T)) (w + (y 0 : T)) := h ..
    _ = ‖((x 0 - y 0 : ℝ) : T)‖ := by rw [dist_eq_norm, AddCircle.coe_sub]; congr 1; abel
    _ ≤ ‖x 0 - y 0‖ := QuotientAddGroup.norm_mk_le_norm
    _ ≤ dist x y := by simpa [dist_eq_norm] using (PiLp.norm_apply_le (x-y) 0)
abbrev p := ENNReal.ofReal (2:ℝ)
instance : Fact (1 ≤ p) := ⟨by norm_num [p]⟩
private lemma mem (x : Index 1) : MemLp (f x) p volume := MemLp.of_bound (cf x).aestronglyMeasurable 1 (ae_of_all _ (fb x))
def F (x : Index 1) := (mem x).toLp (f x)
private lemma distF (x y : Index 1) : dist (F x) (F y) = (eLpNorm (fun w => f x w - f y w) p volume).toReal := by
  rw [Lp.dist_def]; congr 1; apply eLpNorm_congr_ae
  filter_upwards [(mem x).coeFn_toLp, (mem y).coeFn_toLp] with w hx hy
  exact congrArg₂ (· - ·) hx hy
private lemma contF : Continuous F := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [distF]; simp only [NNReal.coe_one, one_mul]
  have hb := eLpNorm_le_of_ae_bound (p := p) (μ := (volume : Measure T)) (f := fun w => f x w - f y w) (C := dist x y) (ae_of_all _ fun w => lip x y w)
  simp only [measure_univ, ENNReal.one_rpow, one_mul] at hb
  simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
private lemma nonconstF : ∃ a : Index 1, F a ≠ F 0 := by
  let u := (1/2 : ℝ)
  have hz : (u : T) ≠ 0 := by
    intro he
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp he
    simp [u] at hk
    rcases le_or_gt k 0 with h|h
    · have : (k:ℝ) ≤ 0 := by exact_mod_cast h
      linarith
    · have : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
      linarith
  let a := EuclideanSpace.single (0 : Fin 1) u
  refine ⟨a, fun he => ?_⟩
  have eqae : f a =ᵐ[volume] f 0 := ((mem a).toLp_eq_toLp_iff (mem 0)).mp he
  have eqall := (Continuous.ae_eq_iff_eq volume (cf a) (cf 0)).mp eqae
  have hh := congrFun eqall (0:T)
  have hh' : min 1 ‖(u : T)‖ = 0 := by simpa [a,f,g] using hh
  exact (lt_min (by norm_num) (norm_pos_iff.mpr hz)).ne' hh'
end Counter392912
open Counter392912
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392912.main) := by
  intro H
  have h := H 1 (by decide) T volume f 2 2 (by norm_num) (by norm_num) (fun x => (cf x).measurable)
  have law (x : Index 1) : Measure.map (f x) volume = Measure.map g volume := by
    exact ((MeasurePreserving.mk cg.measurable rfl).comp (measurePreserving_add_right volume (x 0 : T))).map_eq
  specialize h (fun x y => (law x).trans (law y).symm) ⟨1, fb⟩
  have modH (δ : ℝ) (hd : 0 < δ) : Measurable (modulus f δ 2) ∧ (∫⁻ w, modulus f δ 2 w ∂volume) ≤ ENNReal.ofReal δ ^ (2:ℝ) := by
    constructor
    · apply LowerSemicontinuous.measurable
      apply lowerSemicontinuous_iSup
      intro q
      apply Continuous.lowerSemicontinuous
      change Continuous (fun w => edist (f q.val.1 w) (f q.val.2 w) ^ (2:ℝ))
      exact (ENNReal.continuous_rpow_const (y := (2:ℝ))).comp ((cf _).edist (cf _))
    · calc
        _ ≤ ∫⁻ _ : T, ENNReal.ofReal δ ^ (2:ℝ) := lintegral_mono fun w => iSup_le fun q => ENNReal.rpow_le_rpow (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal ((lip _ _ w).trans q.property)) (by norm_num)
        _ = _ := by simp
  obtain ⟨C,hC,cover⟩ := h modH
  obtain ⟨a,ha⟩ := nonconstF
  let D := dist (F a) (F 0)
  have hD : 0 < D := dist_pos.mpr ha
  let q (x : Index 1) := dist (F x) (F 0)
  have sur (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ D) : ∃ x, q x = t := by
    apply intermediate_value_univ (a := 0) (b := a) (f := q) (contF.dist continuous_const)
    exact ⟨by simpa [q] using ht, ht'⟩
  obtain ⟨m,hm⟩ := exists_nat_gt C
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (3*m/D))
  have hk1 : 1 < (k:ℝ) := lt_of_le_of_lt (le_max_left ..) hk
  have hk2 : 3*(m:ℝ) < (k:ℝ)*D := (div_lt_iff₀ hD).mp (lt_of_le_of_lt (le_max_right ..) hk)
  let ε : ℝ := 1 / (k:ℝ)^2
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨s,hs,hs'⟩ := cover ε he (by dsimp [ε]; apply (div_le_one₀ (by positivity)).mpr; nlinarith)
  have hpow : (1 / ε) ^ ((1:ℝ) / 2) = k := by rw [← Real.sqrt_eq_rpow]; simp [ε, Real.sqrt_sq (by positivity : (0:ℝ) ≤ k)]
  simp only [Nat.cast_one, hpow] at hs
  have sel (i : Fin (m*k)) : ∃ y ∈ s, |q y - (i:ℕ)*3*ε| ≤ ε := by
    obtain ⟨x,hx⟩ := sur ((i:ℕ)*3*ε) (by positivity) (by
      have hi : ((i:ℕ):ℝ) < (m:ℝ)*k := by exact_mod_cast i.isLt
      dsimp [ε]; rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [mul_lt_mul_of_pos_right hk2 (show 0 < (k:ℝ) by linarith)])
    obtain ⟨y,hy,hy'⟩ := hs' x
    refine ⟨y,hy,?_⟩
    rw [← hx, ← Real.dist_eq]; calc
      _ ≤ dist (F y) (F x) := abs_dist_sub_le ..
      _ = dist (F x) (F y) := dist_comm ..
      _ ≤ ε := by rw [distF]; simpa [he.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hy'
  choose b hb hb' using sel
  have inj : Function.Injective (fun i => (⟨b i,hb i⟩ : s)) := by
    intro i j hij
    have eqb : b i = b j := congrArg Subtype.val hij
    have aux (i j : Fin (m*k)) (lt : i < j) (eqb : b i = b j) : False := by
      have hij : (i:ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
      have h1 := (abs_le.mp (hb' i)).2
      have h2 := (abs_le.mp (hb' j)).1
      rw [eqb] at h1
      nlinarith [mul_le_mul_of_nonneg_right hij he.le]
    rcases lt_trichotomy i j with hlt|heq|hgt
    · exact False.elim (aux i j hlt eqb)
    · exact heq
    · exact False.elim (aux j i hgt eqb.symm)
  have hn := Fintype.card_le_of_injective _ inj
  simp at hn
  have hn' : (m:ℝ)*k ≤ s.card := by exact_mod_cast hn
  nlinarith [mul_lt_mul_of_pos_right hm (show (0:ℝ) < k by linarith)]
