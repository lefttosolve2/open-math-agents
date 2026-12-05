import OMAStatements.S_mo_435603

namespace OMA.Moment435603

open OMA.S_mo_435603
open Filter Topology

/-- The value and first two derivatives at one, with a first derivative defined
throughout a neighborhood of one. -/
def Derivatives (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  f 1 = a ∧ ∃ g : ℝ → ℝ, g 1 = b ∧ HasDerivAt g c 1 ∧
    ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt f (g x) x

theorem Derivatives.first {f : ℝ → ℝ} {a b c : ℝ} (h : Derivatives f a b c) :
    HasDerivAt f b 1 := by
  obtain ⟨_, g, hg, _, hd⟩ := h
  rw [← hg]
  exact hd.self_of_nhds

theorem Derivatives.second {f : ℝ → ℝ} {a b c : ℝ} (h : Derivatives f a b c) :
    HasDerivAt (deriv f) c 1 := by
  obtain ⟨_, g, _, hg, hd⟩ := h
  exact hg.congr_of_eventuallyEq (hd.mono fun _ hx => hx.deriv)

theorem derivatives_const (a : ℝ) : Derivatives (fun _ => a) a 0 0 :=
  ⟨rfl, fun _ => 0, rfl, hasDerivAt_const _ _, Eventually.of_forall fun _ => hasDerivAt_const _ _⟩

theorem derivatives_id : Derivatives (fun x => x) 1 1 0 :=
  ⟨rfl, fun _ => 1, rfl, hasDerivAt_const _ _, Eventually.of_forall fun x => hasDerivAt_id' x⟩

theorem Derivatives.add {f g : ℝ → ℝ} {a b c d e j : ℝ}
    (hf : Derivatives f a b c) (hg : Derivatives g d e j) :
    Derivatives (fun x => f x + g x) (a + d) (b + e) (c + j) := by
  obtain ⟨ha, u, hb, hc, hu⟩ := hf
  obtain ⟨hd, v, he, hj, hv⟩ := hg
  refine ⟨by simp only [ha, hd], fun x => u x + v x, by simp only [hb, he], hc.add hj, ?_⟩
  filter_upwards [hu, hv] with x hux hvx
  exact hux.add hvx

theorem Derivatives.mul {f g : ℝ → ℝ} {a b c d e j : ℝ}
    (hf : Derivatives f a b c) (hg : Derivatives g d e j) :
    Derivatives (fun x => f x * g x) (a * d) (b * d + a * e)
      (c * d + 2 * b * e + a * j) := by
  have hf₁ := hf.first
  have hg₁ := hg.first
  obtain ⟨ha, u, hb, hc, hu⟩ := hf
  obtain ⟨hd, v, he, hj, hv⟩ := hg
  refine ⟨by simp only [ha, hd], fun x => u x * g x + f x * v x,
    by simp only [hb, hd, ha, he], ?_, ?_⟩
  · apply ((hc.mul hg₁).add (hf₁.mul hj)).congr_deriv
    rw [hd, hb, he, ha]
    ring
  · filter_upwards [hu, hv] with x hux hvx
    exact hux.mul hvx

theorem Derivatives.inv {f : ℝ → ℝ} {b c : ℝ} (hf : Derivatives f 1 b c) :
    Derivatives (fun x => (f x)⁻¹) 1 (-b) (2 * b ^ 2 - c) := by
  have hf₁ := hf.first
  obtain ⟨ha, u, hb, hc, hu⟩ := hf
  have hn : f 1 ≠ 0 := by rw [ha]; exact one_ne_zero
  refine ⟨by simp [ha], fun x => -u x / f x ^ 2, by simp [ha, hb], ?_, ?_⟩
  · have hpow : f 1 ^ 2 ≠ 0 := pow_ne_zero _ hn
    apply (hc.neg.div (hf₁.pow 2) hpow).congr_deriv
    simp [ha, hb]
    ring
  · filter_upwards [hu, hf₁.continuousAt.eventually_ne hn] with x hx hnx
    exact hx.inv hnx

def forestSlope (f : Forest) : ℝ := 2 * (count f : ℝ) - (width f : ℝ)

def forestCurvature : Forest → ℝ
  | .nil => 0
  | .cons k s =>
    8 * (count k : ℝ) ^ 2 + 4 * (count k : ℝ) + 2 * forestSlope k +
      forestCurvature k + forestCurvature s

theorem branchDerivatives (f : Forest) :
    Derivatives (branchSum f) (width f : ℝ) (forestSlope f) (forestCurvature f) := by
  induction f with
  | nil =>
    simpa [branchSum, width, forestSlope, count, forestCurvature] using derivatives_const 0
  | cons k s hk hs =>
    let denominator : ℝ → ℝ :=
      fun z => (width k : ℝ) + 1 + (-1) * (z * branchSum k z)
    have hd : Derivatives denominator 1 (-(2 * (count k : ℝ)))
        (-(2 * forestSlope k + forestCurvature k)) := by
      have h := (derivatives_const ((width k : ℝ) + 1)).add
        ((derivatives_const (-1)).mul (derivatives_id.mul hk))
      change Derivatives denominator _ _ _ at h
      convert h using 1 <;> simp only [forestSlope, one_mul, zero_mul] <;> ring
    have h := (derivatives_id.mul hd.inv).add hs
    change Derivatives (branchSum (.cons k s)) _ _ _ at h
    convert h using 1 <;> simp only [width, count, forestSlope, forestCurvature] <;>
      push_cast <;> ring

def weightedMoment (f : Forest) : ℝ :=
  forestCurvature f + 3 * forestSlope f + (width f : ℝ)

def momentBound (x : ℝ) : ℝ := (8 * x ^ 3 + 4 * x) * ((1 / 3 : ℚ) : ℝ)

theorem momentBound_formula (x : ℝ) : momentBound x = (8 * x ^ 3 + 4 * x) / 3 := by
  unfold momentBound
  norm_num
  ring

theorem returnMoment_eq (f : Forest) (hf : 0 < width f) :
    (width f : ℝ) * secondMoment f = weightedMoment f := by
  have h := (derivatives_const (1 / (width f : ℝ))).mul
    (derivatives_id.mul (branchDerivatives f))
  change Derivatives (returnGen f) _ _ _ at h
  have hw : (width f : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
  rw [secondMoment, h.first.deriv, h.second.deriv, weightedMoment]
  field_simp [hw]
  ring

/-- The root of a branch adds the increment of the cubic bound at the
size of its child forest. -/
theorem weightedMoment_cons (k s : Forest) :
    weightedMoment (.cons k s) =
      weightedMoment k + (momentBound ((count k : ℝ) + 1) - momentBound (count k : ℝ)) +
        weightedMoment s := by
  simp only [weightedMoment, forestCurvature, forestSlope, count, width, momentBound_formula]
  push_cast
  ring

theorem momentBound_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    momentBound x + momentBound y ≤ momentBound (x + y) := by
  have h : momentBound (x + y) - (momentBound x + momentBound y) =
      8 * x * y * (x + y) := by simp only [momentBound_formula]; ring
  apply sub_nonneg.mp
  rw [h]
  positivity

theorem weightedMoment_le (f : Forest) :
    weightedMoment f ≤ momentBound (count f : ℝ) := by
  induction f with
  | nil => norm_num [weightedMoment, forestCurvature, forestSlope, count, width, momentBound_formula]
  | cons k s hk hs =>
    rw [weightedMoment_cons]
    calc
      _ ≤ momentBound ((count k : ℝ) + 1) + momentBound (count s : ℝ) := by linarith
      _ ≤ momentBound (((count k : ℝ) + 1) + (count s : ℝ)) :=
        momentBound_add (by positivity) (by positivity)
      _ = _ := by simp only [count, Nat.cast_add, Nat.cast_one]

theorem count_path (m : ℕ) : count (path m) = m := by
  induction m with
  | zero => rfl
  | succ m hm => simp [path, count, hm]

theorem weightedMoment_path (m : ℕ) :
    weightedMoment (path m) = momentBound (m : ℝ) := by
  induction m with
  | zero => norm_num [path, weightedMoment, forestCurvature, forestSlope, width, count, momentBound_formula]
  | succ m hm =>
    rw [path, weightedMoment_cons, hm, count_path]
    simp [weightedMoment, forestCurvature, forestSlope, width, count, Nat.cast_succ, momentBound_formula]

theorem secondMoment_path (m : ℕ) (hm : 0 < m) :
    secondMoment (path m) = momentBound (m : ℝ) := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ n =>
    have hw : width (path (n + 1)) = 1 := rfl
    have hpos : 0 < width (path (n + 1)) := by rw [hw]; exact Nat.zero_lt_one
    simpa only [hw, Nat.cast_one, one_mul] using
      (returnMoment_eq (path (n + 1)) hpos).trans (weightedMoment_path (n + 1))

end OMA.Moment435603

open OMA.Moment435603

theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
  constructor
  · intro f hf
    rw [returnMoment_eq f hf]
    simpa only [momentBound_formula] using weightedMoment_le f
  · intro m hm
    simpa only [momentBound_formula] using secondMoment_path m hm
