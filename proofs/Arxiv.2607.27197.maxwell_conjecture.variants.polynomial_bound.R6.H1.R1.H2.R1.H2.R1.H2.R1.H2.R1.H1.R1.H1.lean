import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Use the local meridional power expansion and regular values of the axial force ratio to regularize a nonneutral configuration while retaining a finite sample. -/

/-! Regularize all axial zeros simultaneously by varying one nonvanishing force column. -/
namespace OMA.MaxwellMeridianRegular
open Set MeasureTheory

theorem regular_level (f : ℝ → ℝ) (S : Set ℝ) (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (a b : ℝ) (hab : a < b) :
    ∃ y ∈ Ioo a b, ∀ x ∈ S, f x = y → deriv f x ≠ 0 := by
  let bad := {x ∈ S | deriv f x = 0}
  have null : volume (f '' bad) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    · intro x hx
      have h := ((hf x hx.1).hasDerivAt).hasFDerivAt
      simpa [hx.2] using h.hasFDerivWithinAt (s := bad)
    · simp
  obtain ⟨y,hy,hn⟩ : ∃ y ∈ Ioo a b, y ∉ f '' bad := by
    by_contra! hh
    have hvol : volume (Ioo a b) ≤ volume (f '' bad) := measure_mono (show Ioo a b ⊆ f '' bad from hh)
    rw [null,Real.volume_Ioo] at hvol
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))) hvol
  exact ⟨y,hy,fun x hx he hzero => hn ⟨x,⟨hx,hzero⟩,he⟩⟩

theorem regular_strength (f g : ℝ → ℝ) (S : Set ℝ)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x) (hg : ∀ x ∈ S, DifferentiableAt ℝ g x)
    (hne : ∀ x ∈ S, g x ≠ 0) (a b : ℝ) (hab : a < b) :
    ∃ ε ∈ Ioo a b, ∀ x ∈ S, f x + ε * g x = 0 →
      deriv (fun z => f z + ε * g z) x ≠ 0 := by
  let ratio := fun x => -(f x) / g x
  obtain ⟨ε,hε,hreg⟩ := regular_level ratio S
    (fun x hx => (hf x hx).neg.div (hg x hx) (hne x hx)) a b hab
  refine ⟨ε,hε,?_⟩
  intro x hx hz hd
  have hv : f x = -(ε*g x) := by linarith
  have hq : ratio x = ε := by
    unfold ratio
    rw [hv,neg_neg,mul_div_cancel_right₀ _ (hne x hx)]
  apply hreg x hx hq
  have he : deriv f x + ε*deriv g x = 0 := by
    exact ((hf x hx).hasDerivAt.add ((hg x hx).hasDerivAt.const_mul ε)).deriv.symm.trans hd
  change deriv (fun y => -(f y) / g y) x = 0
  have dq := ((hf x hx).hasDerivAt.neg.div (hg x hx).hasDerivAt (hne x hx)).deriv
  change deriv (fun y => -(f y) / g y) x = (-deriv f x * g x - -f x * deriv g x) / g x ^ 2 at dq
  rw [dq,hv]
  exact div_eq_zero_iff.mpr (Or.inl (by linear_combination -(g x)*he))

end OMA.MaxwellMeridianRegular

/-! The pure term in the meridional kernel series always has nonzero coefficient. -/
namespace OMA.MaxwellMeridianChoose
open Polynomial

theorem choose_neg_three_halves (d : ℕ) : Ring.choose (-(3/2 : ℂ)) d ≠ 0 := by
  let a : ℂ := -(3/2)
  have h (n : ℕ) : (descPochhammer ℤ n).smeval a ≠ 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, smeval_mul]
      apply mul_ne_zero
      · exact ih
      · simp only [smeval_sub, smeval_X, pow_one, smeval_natCast, pow_zero]
        intro he
        have hr := congrArg Complex.re (sub_eq_zero.mp he)
        simp [a] at hr
        have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        norm_num at hr
        linarith
  intro hz
  apply h d
  rw [Ring.descPochhammer_eq_factorial_smul_choose, show Ring.choose a d = 0 from hz, nsmul_zero]

end OMA.MaxwellMeridianChoose

/-! Mixed moments of reciprocal coordinates of collinear sites reduce to lower pure moments. -/
namespace OMA.MaxwellMeridianMoments
open scoped BigOperators

theorem mixed_moment_zero {K ι : Type*} [Field K] [Fintype ι]
    (c u v : ι → K) (a : K) (ha : a ≠ 0)
    (circle : ∀ i, a * u i * v i = v i - u i)
    (d : ℕ)
    (hu : ∀ j, 0 < j → j ≤ d → ∑ i, c i * u i ^ j = 0)
    (hv : ∀ j, 0 < j → j ≤ d → ∑ i, c i * v i ^ j = 0)
    (p q : ℕ) (hpos : 0 < p + q)
    (hdegree : p + q ≤ d ∨ (0 < p ∧ 0 < q ∧ p + q ≤ d + 1)) :
    ∑ i, c i * u i ^ p * v i ^ q = 0 := by
  induction p generalizing q with
  | zero =>
    simpa using hv q (by omega) (by omega)
  | succ p ih =>
    induction q with
    | zero =>
      simpa using hu (p+1) (by omega) (by omega)
    | succ q ihq =>
      have hx : ∑ i, c i * u i ^ p * v i ^ (q+1) = 0 := ih (q+1) (by omega) (Or.inl (by omega))
      have hy : ∑ i, c i * u i ^ (p+1) * v i ^ q = 0 := ihq (by omega) (Or.inl (by omega))
      suffices hz : a * (∑ i, c i * u i ^ (p+1) * v i ^ (q+1)) = 0 from
        (mul_eq_zero.mp hz).resolve_left ha
      rw [Finset.mul_sum]
      calc
        _ = ∑ i, (c i * u i ^ p * v i ^ (q+1) - c i * u i ^ (p+1) * v i ^ q) := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            _ = c i * u i ^ p * v i ^ q * (a * u i * v i) := by ring
            _ = _ := by rw [circle i]; ring
        _ = 0 := by rw [Finset.sum_sub_distrib,hx,hy,sub_self]

end OMA.MaxwellMeridianMoments

/-! A finite Vandermonde moment bound for nonzero complex nodes. -/

namespace OMA.MaxwellMomentOrder
open scoped BigOperators

/-- For distinct nonzero complex nodes and a nonzero coefficient, one of the first n
    positive-order power moments is nonzero. -/
theorem exists_nonzero_moment_of_support {n : ℕ} (z c : Fin n → ℂ)
    (hz_inj : Function.Injective z) (hz : ∀ i, z i ≠ 0) (hc : ∃ i, c i ≠ 0) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (∑ i, c i * z i ^ j) ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  have hm (j : Fin n) : ∑ i : Fin n, (c i * z i) * z i ^ (j : ℕ) = 0 := by
    have hj := h (j.val + 1) (by omega) (by omega)
    convert hj using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  have hzero : (fun i => c i * z i) = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz_inj hm
  obtain ⟨i,hci⟩ := hc
  have hi : c i * z i = 0 := by simpa using congrFun hzero i
  exact (mul_ne_zero hci (hz i)) hi

theorem exists_nonzero_moment {n : ℕ} (hn : 0 < n) (z c : Fin n → ℂ)
    (hz_inj : Function.Injective z) (hz : ∀ i, z i ≠ 0) (hc : ∀ i, c i ≠ 0) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (∑ i, c i * z i ^ j) ≠ 0 :=
  exists_nonzero_moment_of_support z c hz_inj hz ⟨⟨0,hn⟩,hc _⟩

/-- At a meridional root the first moment vanishes. Choose the first surviving
moment, retaining all lower vanishing identities for the mixed-jet recurrence. -/
theorem exists_leading_moment {n : ℕ} (z c : Fin n → ℂ)
    (hz_inj : Function.Injective z) (hz : ∀ i, z i ≠ 0) (hc : ∃ i, c i ≠ 0)
    (hfirst : ∑ i, c i * z i = 0) :
    ∃ d : ℕ, 0 < d ∧ d < n ∧ (∑ i, c i * z i ^ (d+1)) ≠ 0 ∧
      ∀ j, 0 < j → j ≤ d → ∑ i, c i * z i ^ j = 0 := by
  classical
  obtain ⟨j,hj,hjn,hnz⟩ := exists_nonzero_moment_of_support z c hz_inj hz hc
  let P (k : ℕ) := (∑ i, c i * z i ^ (k+1)) ≠ 0
  have hex : ∃ k, P k := ⟨j-1, by simpa [P,Nat.sub_add_cancel hj] using hnz⟩
  let d := Nat.find hex
  have hd : P d := Nat.find_spec hex
  have hb : d ≤ j-1 := Nat.find_min' hex (by simpa [P,Nat.sub_add_cancel hj] using hnz)
  refine ⟨d,?_,by omega,hd,?_⟩
  · by_contra! he
    have he' : d = 0 := by omega
    exact hd (by simp [he',hfirst])
  · intro k hk hkd
    have hnot := Nat.find_min hex (m := k-1) (show k-1 < d by omega)
    simpa [P,Nat.sub_add_cancel hk] using hnot

end OMA.MaxwellMomentOrder

/-! The first nonzero jet of the local meridional expansion has one pure power. -/
namespace OMA.MaxwellMeridianJetOrder
open scoped BigOperators ComplexConjugate

theorem reciprocal_jet {n : ℕ} (t c : Fin n → ℝ) (ht : Function.Injective t)
    (hc : ∃ i, c i ≠ 0) (w : ℂ) (hw : 0 < w.im) :
    let u (i : Fin n) := (w - (t i : ℂ))⁻¹
    (∑ i, (c i : ℂ) * u i) = 0 →
    ∃ d : ℕ, 0 < d ∧ d < n ∧ (∑ i, (c i : ℂ) * u i^(d+1)) ≠ 0 ∧
      ∀ p k : ℕ, p+k ≤ d → (k ≠ 0 ∨ p < d) →
        ∑ i, (c i : ℂ) * u i^(p+1) * (conj (u i))^k = 0 := by
  intro u hroot
  have haway (i : Fin n) : w - (t i : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    simp at he
    linarith
  have hi : Function.Injective u := by
    intro i j he
    have he' : w - (t i : ℂ) = w - (t j : ℂ) := inv_injective he
    exact ht (Complex.ofReal_injective (sub_right_injective he'))
  obtain ⟨i,hci⟩ := hc
  obtain ⟨d,hd,hdn,hm,hvan⟩ := OMA.MaxwellMomentOrder.exists_leading_moment u
    (fun j => (c j : ℂ)) hi (fun j => inv_ne_zero (haway j))
    ⟨i,by simpa using hci⟩ hroot
  have ha : w - conj w ≠ 0 := by
    intro h
    have hh := congrArg Complex.im (sub_eq_zero.mp h)
    simp at hh
    linarith
  have circle (j : Fin n) : (w-conj w) * u j * conj (u j) = conj (u j) - u j := by
    have hbar : conj w - (t j : ℂ) ≠ 0 := by
      simpa using (map_ne_zero (starRingEnd ℂ)).2 (haway j)
    simp only [u, map_inv₀,map_sub, Complex.conj_ofReal]
    field_simp [haway j,hbar]
    <;> ring
  have hv (j : ℕ) (hj : 0 < j) (hjd : j ≤ d) :
      ∑ i, (c i : ℂ) * (conj (u i))^j = 0 := by
    simpa using congrArg (starRingEnd ℂ) (hvan j hj hjd)
  refine ⟨d,hd,hdn,hm,?_⟩
  intro p k hpk hless
  apply OMA.MaxwellMeridianMoments.mixed_moment_zero (fun i => (c i : ℂ)) u
    (fun i => conj (u i)) _ ha circle d hvan hv (p+1) k (by omega)
  omega

end OMA.MaxwellMeridianJetOrder

/-! Simultaneous implicit branches for probe equations with a block-diagonal
linearization. -/

open Filter
open scoped Topology

namespace OMA.MaxwellProbeImplicit

variable {U V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace U] [CompleteSpace V] in
private theorem spatial_derivative {G : U × V → V} {p : U × V}
    (h : DifferentiableAt ℝ G p) :
    fderiv ℝ (fun u => G (p.1, u)) p.2 =
      (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ U V) := by
  rcases p with ⟨t, u⟩
  exact (h.hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) t u)).fderiv

/-- An implicit branch keeps the field zero and the spatial derivative invertible. -/
theorem implicit_branch (G : U × V → V) (t₀ : U) (u₀ : V)
    (hs : ContDiffAt ℝ 1 G (t₀, u₀)) (hz : G (t₀, u₀) = 0)
    (hinv : (fderiv ℝ (fun u => G (t₀, u)) u₀).IsInvertible) :
    ∃ u : U → V, u t₀ = u₀ ∧ ContDiffAt ℝ 1 u t₀ ∧
      ∀ᶠ t in 𝓝 t₀, G (t, u t) = 0 ∧
        (fderiv ℝ (fun v => G (t, v)) (u t)).IsInvertible := by
  let p : U × V := (t₀, u₀)
  change ContDiffAt ℝ 1 G p at hs
  change (fderiv ℝ (fun u => G (p.1, u)) p.2).IsInvertible at hinv
  rw [spatial_derivative (hs.differentiableAt one_ne_zero)] at hinv
  let u := hs.implicitFunction one_ne_zero hinv
  have hu : ContDiffAt ℝ 1 u t₀ := hs.contDiffAt_implicitFunction one_ne_zero hinv
  have hu₀ : u t₀ = u₀ := hs.implicitFunction_apply_self one_ne_zero hinv
  refine ⟨u, hu₀, hu, ?_⟩
  have hcont : ContinuousAt (fun z : U × V =>
      (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ U V)) p := by
    have hdf := (hs.fderiv_right (m := 0) (by simp)).continuousAt
    fun_prop
  have hopen : IsOpen {L : V →L[ℝ] V | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have hinvNear := hcont.tendsto (hopen.mem_nhds hinv)
  have hdiff : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ G z :=
    (hs.eventually (by norm_num)).mono fun z h => h.differentiableAt one_ne_zero
  have ht : Tendsto (fun t => (t, u t)) (𝓝 t₀) (𝓝 p) :=
    tendsto_id.prodMk_nhds (hu.continuousAt.tendsto.trans (by rw [hu₀]))
  filter_upwards [hs.eventually_apply_implicitFunction one_ne_zero hinv, ht hinvNear, ht hdiff]
    with t hEq hInv hDiff
  exact ⟨hEq.trans hz, spatial_derivative hDiff ▸ hInv⟩

end OMA.MaxwellProbeImplicit

/-! Persistence of finitely many zeros through independently rescaled implicit
branches with a single common physical perturbation parameter. -/

namespace OMA.MaxwellMeridianRescale
open Filter Set
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The parameter root converts a desingularized branch back to the physical
perturbation parameter, with no restriction to a subsequence. -/
theorem rescaled_root (F : ℝ → V → V) (p u₀ : V) (d : ℕ) (hd : 0 < d)
    (G : ℝ × V → V) (hs : ContDiffAt ℝ 1 G (0, u₀)) (hz : G (0, u₀) = 0)
    (hinv : (fderiv ℝ (fun u => G (0, u)) u₀).IsInvertible)
    (hscale : ∀ᶠ z in 𝓝 (0, u₀), 0 < z.1 →
      F (z.1 ^ d) (p + z.1 • z.2) = z.1 ^ d • G z) :
    ∃ x : ℝ → V, Tendsto x (𝓝[>] 0) (𝓝 p) ∧
      ∀ᶠ ε in 𝓝[>] 0, F ε (x ε) = 0 := by
  obtain ⟨u, hu₀, hu, heq⟩ := OMA.MaxwellProbeImplicit.implicit_branch G 0 u₀ hs hz hinv
  let root : ℝ → ℝ := fun ε => ε ^ ((d : ℝ)⁻¹)
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have ht : Tendsto root (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 ((d : ℝ)⁻¹) (Or.inr (by positivity))
    have h0 : root 0 = 0 := Real.zero_rpow (by positivity)
    have ht₀ : Tendsto root (𝓝 (0 : ℝ)) (𝓝 (root 0)) := hc.tendsto
    rw [h0] at ht₀
    exact ht₀.mono_left nhdsWithin_le_nhds
  have htu : Tendsto (fun ε => u (root ε)) (𝓝[>] 0) (𝓝 u₀) := by
    rw [← hu₀]
    exact hu.continuousAt.tendsto.comp ht
  let x : ℝ → V := fun ε => p + root ε • u (root ε)
  refine ⟨x, ?_, ?_⟩
  · simpa [x] using tendsto_const_nhds.add (ht.smul htu)
  filter_upwards [ht heq, (ht.prodMk_nhds htu) hscale,
    (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0)] with ε he hsc hε
  have hε' : 0 < ε := hε
  have hr : 0 < root ε := Real.rpow_pos_of_pos hε' _
  have hpow : (root ε) ^ d = ε := by
    change (ε ^ ((d : ℝ)⁻¹)) ^ d = ε
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε'.le, inv_mul_cancel₀ hdR.ne', Real.rpow_one]
  simpa [x, hpow, he.1] using hsc hr

/-- The original points can be in any chosen open region. All of their
continuations remain distinct and in that region for one common parameter. -/
theorem finite_rescaled_roots {ι : Type*} [Fintype ι]
    (F : ℝ → V → V) (U : Set V) (hU : IsOpen U)
    (p : ι → V) (hp : Function.Injective p) (hpU : ∀ i, p i ∈ U)
    (hlocal : ∀ i, ∃ (u₀ : V) (d : ℕ) (G : ℝ × V → V), 0 < d ∧
      ContDiffAt ℝ 1 G (0, u₀) ∧ G (0, u₀) = 0 ∧
      (fderiv ℝ (fun u => G (0, u)) u₀).IsInvertible ∧
      ∀ᶠ z in 𝓝 (0, u₀), 0 < z.1 →
        F (z.1 ^ d) (p i + z.1 • z.2) = z.1 ^ d • G z) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ x : ι → V, Function.Injective x ∧
      ∀ i, x i ∈ U ∧ F ε (x i) = 0 := by
  classical
  have hbranches (i : ι) : ∃ x : ℝ → V, Tendsto x (𝓝[>] 0) (𝓝 (p i)) ∧
      ∀ᶠ ε in 𝓝[>] 0, F ε (x ε) = 0 := by
    obtain ⟨u₀,d,G,hd,hs,hz,hinv,hscale⟩ := hlocal i
    exact rescaled_root F (p i) u₀ d hd G hs hz hinv hscale
  choose x hx hxzero using hbranches
  have hInj : ∀ᶠ ε in 𝓝[>] 0, Function.Injective (fun i => x i ε) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ _ => hij)
    · have hne : (p i, p j) ∈ (Set.diagonal V)ᶜ := fun he => hij (hp he)
      filter_upwards [(hx i).prodMk_nhds (hx j)
        (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with ε hε
      exact fun he => False.elim (hε he)
  have hmem : ∀ᶠ ε in 𝓝[>] 0, ∀ i, x i ε ∈ U :=
    eventually_all.mpr fun i => hx i (hU.mem_nhds (hpU i))
  filter_upwards [hInj, hmem, eventually_all.mpr hxzero] with ε hi hm hz
  exact ⟨fun i => x i ε, hi, fun i => ⟨hm i, hz i⟩⟩

/-- A nonzero constant perturbation of a nonzero pure complex power has
a zero with invertible real derivative. A conjugated output can first be
identified with the usual complex coordinate by reflection. -/
theorem power_plus_const_simple_root (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
    (d : ℕ) (hd : 0 < d) :
    ∃ u : ℂ, A * u ^ d + B = 0 ∧
      (fderiv ℝ (fun z : ℂ => A * z ^ d + B) u).IsInvertible := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-B / A) hd
  have htarget : -B / A ≠ 0 := div_ne_zero (neg_ne_zero.mpr hB) hA
  have hne : u ≠ 0 := by
    intro h
    exact htarget (hu.symm.trans (by simp [h, hd.ne']))
  have hval : A * u ^ d + B = 0 := by
    rw [hu, mul_comm A, div_mul_cancel₀ _ hA, neg_add_cancel]
  have hder := (((hasDerivAt_pow d u).const_mul A).add_const B).hasFDerivAt.restrictScalars ℝ
  refine ⟨u, hval, ?_⟩
  let L := (fderiv ℝ (fun z : ℂ => A * z ^ d + B) u)
  have hc : A * ((d : ℂ) * u ^ (d - 1)) ≠ 0 :=
    mul_ne_zero hA (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hne))
  have hinj : Function.Injective L := by
    rw [show L = _ from hder.fderiv]
    intro x y h
    change x * (A * ((d : ℂ) * u ^ (d - 1))) =
      y * (A * ((d : ℂ) * u ^ (d - 1))) at h
    exact mul_right_cancel₀ hc h
  have hsurj := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩



/-- This is the conjugated real gradient in axial and positive-radius
coordinates. The second component is multiplied by the positive radius. -/
noncomputable def field {n : ℕ} (t c : Fin n → ℝ) (z : ℂ) : ℂ :=
  ⟨∑ j, c j * (t j - z.re) / (Real.sqrt ((t j-z.re)^2 + z.im^2))^3,
    z.im * ∑ j, c j / (Real.sqrt ((t j-z.re)^2 + z.im^2))^3⟩

/-- Finite-sample persistence for the meridional equations, conditional
on a smooth rescaling with the indicated leading polynomial at each zero. -/
theorem meridional_sample_of_leading_power {n : ℕ} (t c : Fin n → ℝ) (j : Fin n)
    (T : Finset (ℝ × ℝ)) (hT : ∀ w ∈ T, 0 < w.2)
    (hlocal : ∀ w ∈ T, ∃ (d : ℕ) (A B : ℂ) (G : ℝ × ℂ → ℂ),
      0 < d ∧ A ≠ 0 ∧ B ≠ 0 ∧
      (∀ u, G (0, u) = A * u ^ d + B) ∧
      ∀ u, ContDiffAt ℝ 1 G (0, u) ∧ ∀ᶠ z in 𝓝 (0, u), 0 < z.1 →
        field t (fun k => c k + if k = j then z.1 ^ d else 0)
          (⟨w.1, Real.sqrt w.2⟩ + z.1 • z.2) = z.1 ^ d • G z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let c' := fun k => c k + if k = j then ε else 0
      (T.card : ℕ∞) ≤
        ({w : ℝ × ℝ | 0 < w.2 ∧
          (∑ k, c' k * (t k - w.1) / (Real.sqrt ((t k - w.1)^2 + w.2))^3) = 0 ∧
          (∑ k, c' k / (Real.sqrt ((t k - w.1)^2 + w.2))^3) = 0}).encard := by
  classical
  let p := fun i : T => (⟨i.val.1, Real.sqrt i.val.2⟩ : ℂ)
  let U := {z : ℂ | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hu (i : T) : p i ∈ U := Real.sqrt_pos.mpr (hT i i.property)
  have hp : Function.Injective p := by
    intro i k h
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Complex.re h
    · have him := congrArg Complex.im h
      change Real.sqrt i.val.2 = Real.sqrt k.val.2 at him
      have hh : (Real.sqrt i.val.2) ^ 2 = (Real.sqrt k.val.2) ^ 2 :=
        congrArg (fun x : ℝ => x ^ 2) him
      rw [Real.sq_sqrt (hT i i.property).le, Real.sq_sqrt (hT k k.property).le] at hh
      exact hh
  let F := fun ε => field t (fun k => c k + if k = j then ε else 0)
  have hnear := finite_rescaled_roots F U hU p hp hu (by
    intro i
    obtain ⟨d,A,B,G,hd,hA,hB,hlim,hreg⟩ := hlocal i i.property
    obtain ⟨u, hz, hinv⟩ := power_plus_const_simple_root A B hA hB d hd
    refine ⟨u,d,G,hd,(hreg u).1,(hlim u).trans hz,?_,(hreg u).2⟩
    rw [funext hlim]
    exact hinv)
  filter_upwards [hnear] with ε hε
  obtain ⟨x, hxi, hxx⟩ := hε
  let y := fun i : T => ((x i).re, (x i).im ^ 2)
  have hyi : Function.Injective y := by
    intro i k h
    apply hxi
    apply Complex.ext
    · exact congrArg Prod.fst h
    · have hh := congrArg Prod.snd h
      change (x i).im ^ 2 = (x k).im ^ 2 at hh
      have hi : 0 < (x i).im := (hxx i).1
      have hk : 0 < (x k).im := (hxx k).1
      simpa [abs_of_pos hi, abs_of_pos hk] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hh
  have hcount := hyi.encard_range
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe] at hcount
  refine hcount.trans (Set.encard_le_encard ?_)
  rintro _ ⟨i, rfl⟩
  have hi : 0 < (x i).im := (hxx i).1
  have hre := congrArg Complex.re (hxx i).2
  have him := congrArg Complex.im (hxx i).2
  change _ = (0 : ℝ) at hre him
  exact ⟨pow_pos hi _, hre, (mul_eq_zero.mp him).resolve_left hi.ne'⟩

end OMA.MaxwellMeridianRescale

namespace OMA.MaxwellMeridianAssemble
open OMA.MaxwellMeridianRescale OMA.MaxwellMeridianJetOrder OMA.MaxwellMeridianChoose Filter
open scoped Topology

theorem expansions_of_local_forms {n : ℕ} (t c : Fin n → ℝ) (ht : Function.Injective t)
    (hc : ∃ i, c i ≠ 0) (w : ℂ) (hw : 0 < w.im) (hroot : field t c w = 0) :
    let u (i : Fin n) := (w - (t i : ℂ))⁻¹
    let C (i : Fin n) := -c i / ‖w - (t i : ℂ)‖
    let a := -(3/2 : ℂ)
    let b := -(1/2 : ℂ)
    (∀ᶠ h : ℂ in 𝓝 0, field t c (w+h) =
      ∑ i, (C i : ℂ) * u i * (1+u i*h)^a * (1+star (u i)*star h)^b) →
    (∀ d : ℕ, (∀ p k : ℕ, p+k ≤ d → (p,k) ≠ (d,0) →
      (∑ i, (C i : ℂ)*u i^(p+1)*star (u i)^k) = 0) →
      ∃ R : ℝ × ℂ → ℂ, ∀ v, ContDiffAt ℝ 1 R (0,v) ∧ ∀ᶠ z in 𝓝 ((0 : ℝ),v),
        (∑ i, (C i : ℂ)*u i*(1+(z.1 : ℂ)*(u i*z.2))^a*
          (1+(z.1 : ℂ)*(star (u i)*star z.2))^b) =
        (z.1 : ℂ)^d*(Ring.choose a d*(∑ i, (C i : ℂ)*u i^(d+1))*z.2^d) +
        (z.1 : ℂ)^(d+1)*R z) →
    ∃ d : ℕ, 0 < d ∧ ∃ A : ℂ, A ≠ 0 ∧ ∃ R : ℝ × ℂ → ℂ,
        (∀ u, ContDiffAt ℝ 1 R (0,u)) ∧ ∀ u, ∀ᶠ z : ℝ × ℂ in 𝓝 (0,u),
          field t c (w + z.1 • z.2) = z.1^d • (A*z.2^d + z.1 • R z) := by
  intro u C a b localForm scaled
  have hn : ∃ i, C i ≠ 0 := by
    obtain ⟨i,hi⟩ := hc
    refine ⟨i, div_ne_zero (neg_ne_zero.mpr hi) (norm_ne_zero_iff.mpr ?_)⟩
    intro hz
    have h := congrArg Complex.im (sub_eq_zero.mp hz)
    simp at h
    linarith
  have hfirst : (∑ i, (C i : ℂ)*u i) = 0 := by
    simpa [hroot] using localForm.self_of_nhds.symm
  obtain ⟨d,hd,_,hm,hvan⟩ := reciprocal_jet t C ht hn w hw hfirst
  obtain ⟨R,hR⟩ := scaled d (fun p k hpk hne => hvan p k hpk (by
    by_cases hk : k = 0
    · subst k; right; by_contra! h; apply hne; congr 1; omega
    · exact Or.inl hk))
  let A := Ring.choose a d * ∑ i, (C i : ℂ)*u i^(d+1)
  refine ⟨d,hd,A,mul_ne_zero (choose_neg_three_halves d) hm,R,fun v => (hR v).1,?_⟩
  intro v
  have hf : Tendsto (fun z : ℝ × ℂ => z.1 • z.2) (𝓝 (0,v)) (𝓝 0) := by
    have hh : Continuous (fun z : ℝ × ℂ => z.1 • z.2) := by fun_prop
    simpa using (hh.continuousAt (x := ((0 : ℝ),v))).tendsto
  filter_upwards [hf localForm,(hR v).2] with z hz hscaled
  rw [hz]
  have hconj : star (z.1 • z.2) = (z.1 : ℂ)*star z.2 := by simp [Complex.real_smul]
  simp only [hconj,Complex.real_smul] at *
  calc
    _ = ∑ i, (C i : ℂ)*u i*(1+(z.1 : ℂ)*(u i*z.2))^a*
          (1+(z.1 : ℂ)*(star (u i)*star z.2))^b := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [mul_left_comm (u i) (z.1 : ℂ), mul_left_comm (star (u i)) (z.1 : ℂ)]
    _ = _ := by rw [hscaled]; simp [A,pow_succ (z.1 : ℂ) d, mul_add, mul_assoc]

end OMA.MaxwellMeridianAssemble

/-! Truncating a complex binomial power leaves an analytic factored remainder. -/
namespace OMA.MaxwellMeridianBinomial
open Filter FormalMultilinearSeries
open scoped Topology NNReal ENNReal

theorem expand_cpow (a : ℂ) (d : ℕ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 0, (1 + z) ^ a =
        (∑ n ∈ Finset.range d, Ring.choose a n * z ^ n) + z ^ d * g z := by
  let p := binomialSeries ℂ a
  let q := ofScalars ℂ (fun n => Ring.choose a (n + d))
  let r : ℝ≥0 := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hpr : (r : ℝ≥0∞) < p.radius :=
    (show (r : ℝ≥0∞) < 1 by norm_num [r]).trans_le binomialSeries_radius_ge_one
  have hs := p.summable_norm_mul_pow hpr
  change Summable (fun n => ‖ofScalars ℂ (Ring.choose a) n‖ * (r : ℝ)^n) at hs
  simp only [ofScalars_norm] at hs
  have hd : (r : ℝ)^d ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr.ne')
  have hsShift := ((summable_nat_add_iff d).mpr hs).mul_right ((r : ℝ)^d)⁻¹
  have hqSummable : Summable (fun n => ‖q n‖ * (r : ℝ) ^ n) := by
    have heq : (fun n => ‖q n‖ * (r : ℝ) ^ n) =
        fun n => (‖Ring.choose a (n+d)‖ * (r : ℝ) ^ (n+d)) * ((r : ℝ)^d)⁻¹ := by
      funext n
      simp only [q, ofScalars_norm, pow_add]
      field_simp
    rw [heq]
    exact hsShift
  have hqr : (r : ℝ≥0∞) ≤ q.radius := q.le_radius_of_summable_norm hqSummable
  have hpos : 0 < q.radius := (by exact_mod_cast hr : 0 < (r : ℝ≥0∞)).trans_le hqr
  refine ⟨q.sum, (q.hasFPowerSeriesOnBall hpos).analyticAt, ?_⟩
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, z ∈ Metric.eball 0 r :=
    Metric.eball_mem_nhds _ (by exact_mod_cast hr)
  filter_upwards [hnear] with z hz
  have hz1 : z ∈ Metric.eball 0 1 := Metric.eball_subset_eball (by norm_num [r]) hz
  have hzp : z ∈ Metric.eball 0 p.radius := Metric.eball_subset_eball
    binomialSeries_radius_ge_one hz1
  have hp := p.hasSum hzp
  have hleft := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a) |>.sum hz1
  simp only [zero_add] at hleft
  change (1 + z) ^ a = p.sum z at hleft
  rw [hleft]
  simp only [p, q, binomialSeries, FormalMultilinearSeries.sum,
    ofScalars_apply_eq, smul_eq_mul] at hp ⊢
  rw [← hp.summable.sum_add_tsum_nat_add d]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [pow_add]
  ring

end OMA.MaxwellMeridianBinomial

open Filter
open scoped Topology

namespace OMA.MaxwellMeridianCoefficient

/-- The truncated product has one leading coefficient. The quotient of its
higher-degree terms by the next power is a finite polynomial. -/
theorem rectangle_factor (d : ℕ) (C : ℕ × ℕ → ℂ)
    (hvanish : ∀ j : ℕ × ℕ, j.1 + j.2 ≤ d → j ≠ (d,0) → C j = 0) (s : ℂ) :
    let T := (Finset.range (d+1)) ×ˢ (Finset.range (d+1))
    (∑ j ∈ T, s ^ (j.1+j.2) * C j) =
      s^d * C (d,0) + s^(d+1) *
        ∑ j ∈ T, if d < j.1+j.2 then s^(j.1+j.2-(d+1)) * C j else 0 := by
  classical
  intro T
  have hm : (d,0) ∈ T := by simp [T]
  have he (j : ℕ × ℕ) : s ^ (j.1+j.2) * C j =
      (if j = (d,0) then s^d * C (d,0) else 0) +
      s^(d+1) * (if d < j.1+j.2 then s^(j.1+j.2-(d+1)) * C j else 0) := by
    by_cases hj : j = (d,0)
    · subst j
      simp
    · by_cases hk : d < j.1+j.2
      · rw [if_neg hj, if_pos hk, zero_add, ← mul_assoc, ← pow_add]
        congr 2
        omega
      · rw [if_neg hj, if_neg hk, hvanish j (by omega) hj]
        simp
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [hm]

/-- Coefficients in a truncated binomial product reduce to pure or mixed
complex moments before evaluating the finite polynomial. -/
theorem weighted_rectangle (d : ℕ) {ι : Type*} [Fintype ι]
    (u c : ι → ℂ) (a b : ℕ → ℂ) (s x y : ℂ) :
    let T := (Finset.range (d+1)) ×ˢ (Finset.range (d+1))
    (∑ i, c i * u i *
      (∑ p ∈ Finset.range (d+1), a p * (s * (u i*x))^p) *
      (∑ q ∈ Finset.range (d+1), b q * (s * (star (u i)*y))^q)) =
      ∑ j ∈ T, s^(j.1+j.2) * (a j.1 * b j.2 * x^j.1 * y^j.2 *
        ∑ i, c i * u i^(j.1+1) * star (u i)^j.2) := by
  classical
  intro T
  simp only [T, Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2
    ext q
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro i _
  simp only [pow_add, mul_pow, pow_succ]
  ring

/-- Each binomial can be evaluated at a smoothly varying argument (s W);
the discarded part factors by the same real power of (s), with a C¹
remainder also at (s=0). -/
theorem scaled_cpow (a : ℂ) (d : ℕ) (W : ℂ → ℂ)
    (hW : ContDiff ℝ 1 W) :
    ∃ R : ℝ × ℂ → ℂ, ∀ u, ContDiffAt ℝ 1 R (0,u) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ),u), (1 + (z.1 : ℂ) * W z.2) ^ a =
        (∑ n ∈ Finset.range d, Ring.choose a n * ((z.1 : ℂ) * W z.2) ^ n) +
        (z.1 : ℂ) ^ d * R z := by
  obtain ⟨g,hg,hgEq⟩ := OMA.MaxwellMeridianBinomial.expand_cpow a d
  let Z : ℝ × ℂ → ℂ := fun z => (z.1 : ℂ) * W z.2
  let R : ℝ × ℂ → ℂ := fun z => (W z.2)^d * g (Z z)
  have hWcomp : ContDiff ℝ 1 (fun z : ℝ × ℂ => W z.2) := hW.comp contDiff_snd
  have hcast : ContDiff ℝ 1 (fun z : ℝ × ℂ => (z.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hZ : ContDiff ℝ 1 Z := hcast.mul hWcomp
  have hgR : ContDiffAt ℝ 1 g 0 := (show AnalyticAt ℝ g 0 from hg.restrictScalars).contDiffAt
  refine ⟨R, fun u => ⟨?_, ?_⟩⟩
  · have hgZ : ContDiffAt ℝ 1 (fun z => g (Z z)) (0,u) := by
      apply ContDiffAt.comp (g := g) (f := Z) (0,u) _ hZ.contDiffAt
      simpa [Z] using hgR
    exact (hWcomp.contDiffAt.pow d).mul hgZ
  · have ht : Tendsto Z (𝓝 ((0 : ℝ),u)) (𝓝 0) := by
      have hh : Tendsto Z (𝓝 ((0 : ℝ),u)) (𝓝 (Z (0,u))) := hZ.continuous.continuousAt
      rwa [show Z (0,u) = 0 by simp [Z]] at hh
    filter_upwards [ht hgEq] with z hz
    change (1 + Z z) ^ a = _ + _
    rw [hz]
    simp [R, Z, mul_pow, mul_assoc]


/-- Weighted binomial factors with cancelled low coefficients have a joint
C¹ rescaling with the prescribed leading complex power. -/
theorem scaled_sum {ι : Type*} [Fintype ι] (u c : ι → ℂ) (a b : ℂ) (d : ℕ)
    (hcancel : ∀ p q : ℕ, p+q≤d → (p,q) ≠ (d,0) →
      (∑ i, c i * u i ^ (p+1) * star (u i)^q) = 0) :
    ∃ R : ℝ × ℂ → ℂ, ∀ v, ContDiffAt ℝ 1 R (0,v) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ),v),
      (∑ i, c i * u i *
        (1 + (z.1 : ℂ) * (u i * z.2))^a *
        (1 + (z.1 : ℂ) * (star (u i) * star z.2))^b) =
      (z.1 : ℂ)^d * (Ring.choose a d * (∑ i, c i * u i ^ (d+1)) * z.2^d) +
        (z.1 : ℂ)^(d+1) * R z := by
  classical
  let D := Finset.range (d+1)
  let s := fun z : ℝ × ℂ => (z.1 : ℂ)
  let P := fun (i : ι) (z : ℝ × ℂ) =>
    ∑ p ∈ D, Ring.choose a p * (s z * (u i * z.2)) ^ p
  let Q := fun (i : ι) (z : ℝ × ℂ) =>
    ∑ q ∈ D, Ring.choose b q * (s z * (star (u i) * star z.2)) ^ q
  have h₁ (i : ι) := scaled_cpow a (d+1) (fun v => u i*v)
    (by fun_prop : ContDiff ℝ 1 (fun v : ℂ => u i*v))
  have hStar : ContDiff ℝ 1 (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have h₂ (i : ι) := scaled_cpow b (d+1) (fun v => star (u i)*star v)
    (contDiff_const.mul hStar)
  choose A hA using h₁
  choose B hB using h₂
  let R₀ := fun z : ℝ × ℂ => ∑ i, c i * u i *
    (P i z * B i z + A i z * Q i z + s z^(d+1) * A i z * B i z)
  let C := fun (z : ℝ × ℂ) (pq : ℕ × ℕ) =>
    Ring.choose a pq.1 * Ring.choose b pq.2 * z.2^pq.1 * (star z.2)^pq.2 *
      ∑ i, c i * u i^(pq.1+1) * star (u i)^pq.2
  let R₁ := fun z : ℝ × ℂ => ∑ pq ∈ D ×ˢ D,
    if d < pq.1+pq.2 then s z^(pq.1+pq.2-(d+1))*C z pq else 0
  have hs : ContDiff ℝ 1 s := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hStarSnd : ContDiff ℝ 1 (fun z : ℝ × ℂ => star z.2) := hStar.comp contDiff_snd
  have hP (i : ι) : ContDiff ℝ 1 (P i) := by
    unfold P
    apply ContDiff.sum
    intro p _
    fun_prop
  have hQ (i : ι) : ContDiff ℝ 1 (Q i) := by
    unfold Q
    apply ContDiff.sum
    intro q _
    fun_prop
  refine ⟨R₀+R₁, fun v => ⟨?_,?_⟩⟩
  · apply ContDiffAt.add
    · unfold R₀
      apply ContDiffAt.sum
      intro i _
      exact contDiffAt_const.mul (((hP i).contDiffAt.mul (hB i v).1).add
        ((hA i v).1.mul (hQ i).contDiffAt) |>.add
        (((hs.contDiffAt.pow _).mul (hA i v).1).mul (hB i v).1))
    · unfold R₁
      apply ContDiffAt.sum
      intro pq _
      split_ifs
      · unfold C
        fun_prop
      · exact contDiffAt_const
  · have haNear := eventually_all.mpr (fun i => (hA i v).2)
    have hbNear := eventually_all.mpr (fun i => (hB i v).2)
    filter_upwards [haNear,hbNear] with z ha hb
    have htotal : (∑ i, c i * u i *
        (1 + s z * (u i * z.2))^a * (1 + s z * (star (u i) * star z.2))^b) =
        (∑ i,c i*u i*P i z*Q i z) + (s z)^(d+1) * R₀ z := by
      simp only [R₀, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [ha i,hb i]
      change c i * u i * (P i z + s z^(d+1) * A i z) *
          (Q i z + s z^(d+1) * B i z) = _
      ring
    have hpoly := weighted_rectangle d u c (Ring.choose a) (Ring.choose b)
      (s z) z.2 (star z.2)
    have hfactor := rectangle_factor d (C z)
      (fun pq hdeg hne => by
        change _ * (∑ i, c i * u i^(pq.1+1) * star (u i)^pq.2) = 0
        rw [hcancel pq.1 pq.2 hdeg hne, mul_zero]) (s z)
    change _ = s z^d*(Ring.choose a d * (∑ i,c i*u i^(d+1))*z.2^d) + _
    rw [htotal]
    change (∑ i,c i*u i*P i z*Q i z) + s z^(d+1)*R₀ z = _
    change (∑ i,c i*u i*P i z*Q i z) = ∑ pq ∈ D ×ˢ D,
      s z^(pq.1+pq.2)*C z pq at hpoly
    rw [hpoly, hfactor]
    change s z^d * C z (d,0) + s z^(d+1)*R₁ z + s z^(d+1)*R₀ z =
      s z^d * (Ring.choose a d * (∑ i,c i*u i^(d+1)) * z.2^d) +
        s z^(d+1)*(R₀ z + R₁ z)
    have hc : C z (d,0) = Ring.choose a d * (∑ i,c i*u i^(d+1))*z.2^d := by
      simp only [C, Ring.choose_zero_right, pow_zero, mul_one]
      ring
    rw [hc]
    ring


end OMA.MaxwellMeridianCoefficient

namespace OMA.MaxwellMeridianFactor
open Complex
open scoped ComplexConjugate

noncomputable def K (x : ℂ) := x⁻¹ * (‖x‖ : ℂ)⁻¹

theorem factor_half_powers (x : ℂ) (hx : x ≠ 0) (harg : x.arg ≠ Real.pi) :
    x ^ (-(3 / 2 : ℂ)) * conj x ^ (-(1 / 2 : ℂ)) = K x := by
  let w := x ^ (-(1 / 2 : ℂ))
  have hw : w ^ 2 = x⁻¹ := by
    rw [show w ^ 2 = x ^ ((-(1 / 2 : ℂ)) * (2 : ℕ)) by
      simpa [w] using (Complex.cpow_mul_nat x (-(1 / 2 : ℂ)) 2).symm]
    norm_num [Complex.cpow_neg_one]
  have hnorm : ‖w‖ ^ 2 = ‖x‖⁻¹ := by
    rw [← norm_pow, hw, norm_inv]
  have hconj : conj x ^ (-(1 / 2 : ℂ)) = conj w := by
    rw [Complex.conj_cpow _ _ harg]
    simp [w, Complex.conj_ofNat]
  rw [show -(3 / 2 : ℂ) = -1 + -(1 / 2 : ℂ) by ring,
    Complex.cpow_add _ _ hx, Complex.cpow_neg_one, hconj]
  change x⁻¹ * w * conj w = x⁻¹ * (‖x‖ : ℂ)⁻¹
  rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, hnorm, Complex.ofReal_inv]

theorem K_add_factor (z h : ℂ) (hz : z ≠ 0) :
    K (z+h) = K z * K (1+z⁻¹*h) := by
  have he : z+h = z*(1+z⁻¹*h) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  rw [he]
  simp only [K, mul_inv_rev, norm_mul, Complex.ofReal_mul]
  ring

end OMA.MaxwellMeridianFactor

/-! Exact local complex expansion of a physical collinear Coulomb force. -/
namespace OMA.MaxwellMeridianPhysical
open Complex Filter OMA.MaxwellMeridianFactor
open scoped Topology ComplexConjugate

/-- The physical force near a pole-free point factors into two principal
complex powers. The identity is valid on a whole neighborhood, not merely
as a formal power series. -/
theorem physical_expansion (q t : ℝ) (w0 : ℂ) (hw : w0 ≠ (t : ℂ)) :
    ∀ᶠ h : ℂ in 𝓝 0,
      -(q : ℂ) / ((‖w0 + h - (t : ℂ)‖ : ℂ) * (w0 + h - t)) =
        (-(q : ℂ) / (‖w0 - (t : ℂ)‖ : ℂ)) * (w0 - t)⁻¹ *
          (1 + (w0 - t)⁻¹ * h) ^ (-(3 / 2 : ℂ)) *
          (1 + conj ((w0 - t)⁻¹ * h)) ^ (-(1 / 2 : ℂ)) := by
  let z : ℂ := w0 - t
  have hz : z ≠ 0 := sub_ne_zero.mpr hw
  have hcont : ContinuousAt (fun h : ℂ => (1 + z⁻¹ * h).re) 0 := by fun_prop
  have hpos : ∀ᶠ h : ℂ in 𝓝 0, 0 < (1 + z⁻¹ * h).re := by
    exact hcont.tendsto (isOpen_Ioi.mem_nhds (by simp :
      0 < (1 + z⁻¹ * (0 : ℂ)).re))
  filter_upwards [hpos] with h hh
  let v : ℂ := 1 + z⁻¹ * h
  have hv : v ≠ 0 := by
    intro he
    have hhv : 0 < v.re := hh
    rw [he] at hhv
    norm_num at hhv
  have harg : v.arg ≠ Real.pi := by
    have hh' : 0 ≤ v.re := hh.le
    exact ne_of_lt (Complex.arg_lt_pi_iff.mpr (Or.inl hh'))
  have hp := factor_half_powers v hv harg
  have hf := K_add_factor z h hz
  have he : w0 + h - (t : ℂ) = z + h := by dsimp [z]; ring
  rw [he]
  have hvconj : conj v = 1 + conj (z⁻¹ * h) := by simp [v]
  rw [← hvconj]
  change -(q : ℂ) / ((‖z + h‖ : ℂ) * (z+h)) =
      (-(q : ℂ) / (‖z‖ : ℂ)) * z⁻¹ *
        v ^ (-(3 / 2 : ℂ)) * (conj v) ^ (-(1 / 2 : ℂ))
  calc
    _ = -(q : ℂ) * K (z+h) := by
      simp only [K, div_eq_mul_inv, mul_inv_rev]
    _ = -(q : ℂ) * (K z * K v) := by rw [hf]
    _ = _ := by
      rw [show (-(q : ℂ) / (‖z‖ : ℂ)) * z⁻¹ * v ^ (-(3 / 2 : ℂ)) *
          conj v ^ (-(1 / 2 : ℂ)) = (-(q : ℂ) / (‖z‖ : ℂ)) * z⁻¹ *
            (v ^ (-(3 / 2 : ℂ)) * conj v ^ (-(1 / 2 : ℂ))) by ring, hp]
      simp only [K, div_eq_mul_inv]
      ring

end OMA.MaxwellMeridianPhysical

namespace OMA.MaxwellMeridianPhysical
open Complex
open scoped BigOperators

/-- The real/sqrt meridional force equals the sum of physical complex
Coulomb forces, including the totalized value at a pole. -/
theorem field_eq_complex_sum {n : ℕ} (t c : Fin n → ℝ) (z : ℂ) :
    OMA.MaxwellMeridianRescale.field t c z =
      ∑ j, -(c j : ℂ) / ((‖z - (t j : ℂ)‖ : ℂ) * (z - t j)) := by
  classical
  have hone (j : Fin n) :
      -(c j : ℂ) / ((‖z - (t j : ℂ)‖ : ℂ) * (z - t j)) =
        ⟨c j * (t j - z.re) / (Real.sqrt ((t j-z.re)^2 + z.im^2))^3,
          z.im * (c j / (Real.sqrt ((t j-z.re)^2 + z.im^2))^3)⟩ := by
    by_cases hz : z = (t j : ℂ)
    · subst z
      apply Complex.ext <;> simp
    · have hn : ‖z - (t j : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
      have hnorm : ‖z - (t j : ℂ)‖ = Real.sqrt ((t j-z.re)^2 + z.im^2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
        congr 1
        ring
      have hr : Real.sqrt ((t j-z.re)^2 + z.im^2) ≠ 0 := by
        rw [← hnorm]
        exact hn
      have hbase : (z.re - t j)^2 + z.im^2 =
          (Real.sqrt ((t j-z.re)^2 + z.im^2))^2 := by
        rw [Real.sq_sqrt (by positivity)]
        ring
      apply Complex.ext <;> simp [div_eq_mul_inv, mul_inv_rev, Complex.mul_re, Complex.mul_im,
        Complex.inv_re, Complex.inv_im, Complex.normSq_apply, hnorm] <;>
        simp only [← pow_two] <;> rw [hbase] <;> field_simp <;> ring

  simp_rw [hone]
  apply Complex.ext <;> simp [OMA.MaxwellMeridianRescale.field, Complex.re_sum, Complex.im_sum, Finset.mul_sum]

end OMA.MaxwellMeridianPhysical

/-! Convert a smooth factorization of the old force into the perturbed local model. -/
namespace OMA.MaxwellMeridianPerturb
open Filter OMA.MaxwellMeridianRescale
open scoped Topology

noncomputable def unitField (a : ℝ) (z : ℂ) : ℂ :=
  ⟨(a-z.re) / (Real.sqrt ((a-z.re)^2+z.im^2))^3,
    z.im / (Real.sqrt ((a-z.re)^2+z.im^2))^3⟩

theorem unitField_ne (a : ℝ) (w : ℂ) (hw : 0 < w.im) : unitField a w ≠ 0 := by
  intro he
  have him := congrArg Complex.im he
  change w.im / (Real.sqrt ((a-w.re)^2+w.im^2))^3 = 0 at him
  have hden : 0 < (Real.sqrt ((a-w.re)^2+w.im^2))^3 := by positivity
  exact (div_ne_zero hw.ne' hden.ne') him

theorem unitField_smooth (a : ℝ) (w : ℂ) (hw : 0 < w.im) :
    ContDiffAt ℝ 1 (unitField a) w := by
  unfold unitField
  simp only [Complex.mk_eq_add_mul_I]
  have hsq : 0 < (a-w.re)^2+w.im^2 := by positivity
  have hA : ContDiffAt ℝ 1 (fun z : ℂ => a-z.re) w :=
    contDiffAt_const.sub Complex.reCLM.contDiff.contDiffAt
  have hI : ContDiffAt ℝ 1 Complex.im w := Complex.imCLM.contDiff.contDiffAt
  have hD : ContDiffAt ℝ 1 (fun z : ℂ => (Real.sqrt ((a-z.re)^2+z.im^2))^3) w :=
    (((hA.pow 2).add (hI.pow 2)).sqrt hsq.ne').pow 3
  have hne : (Real.sqrt ((a-w.re)^2+w.im^2))^3 ≠ 0 := by positivity
  have hre := hA.div hD hne
  have him := hI.div hD hne
  exact ((Complex.ofRealCLM.contDiff.contDiffAt).comp w hre).add
    (((Complex.ofRealCLM.contDiff.contDiffAt).comp w him).mul contDiffAt_const)

theorem field_add_site {n : ℕ} (t c : Fin n → ℝ) (j : Fin n) (r : ℝ) (z : ℂ) :
    field t (fun i => c i + if i = j then r else 0) z =
    field t c z + r • unitField (t j) z := by
  classical
  apply Complex.ext
  · simp [field,unitField,add_mul,add_div,Finset.sum_add_distrib,
      ite_mul,ite_div,Complex.real_smul, mul_div_assoc]
  · simp [field,unitField,add_div,Finset.sum_add_distrib,ite_div,
      Complex.real_smul, mul_add]
    ring

theorem perturbed_model {n : ℕ} (t c : Fin n → ℝ) (j : Fin n) (w : ℂ) (hw : 0 < w.im)
    (d : ℕ) (A : ℂ) (R : ℝ × ℂ → ℂ) (hR : ∀ u, ContDiffAt ℝ 1 R (0,u))
    (hexp : ∀ u, ∀ᶠ z : ℝ × ℂ in 𝓝 (0,u),
      field t c (w + z.1 • z.2) = z.1^d • (A*z.2^d + z.1 • R z)) :
    ∃ (B : ℂ) (G : ℝ × ℂ → ℂ), B ≠ 0 ∧
      (∀ u, G (0,u) = A*u^d+B) ∧ ∀ u, ContDiffAt ℝ 1 G (0,u) ∧
        ∀ᶠ z in 𝓝 (0,u), 0 < z.1 → field t (fun k => c k + if k = j then z.1^d else 0)
          (w + z.1 • z.2) = z.1^d • G z := by
  let H (z : ℝ × ℂ) := w + z.1 • z.2
  let G (z : ℝ × ℂ) := (A*z.2^d + z.1 • R z) + unitField (t j) (H z)
  refine ⟨unitField (t j) w,G,unitField_ne _ _ hw,fun u => by simp [G,H],?_⟩
  intro u
  have hH : ContDiff ℝ 1 H := by unfold H; fun_prop
  have hK : ContDiffAt ℝ 1 (fun z => unitField (t j) (H z)) (0,u) := by
    apply ContDiffAt.comp (g := unitField (t j)) (f := H) (0,u) _ hH.contDiffAt
    simpa [H] using unitField_smooth (t j) w hw
  refine ⟨?_,?_⟩
  · unfold G
    fun_prop (disch := exact hR u)
  · filter_upwards [hexp u] with z hz
    intro _
    rw [field_add_site,hz]
    exact (smul_add _ _ _).symm

end OMA.MaxwellMeridianPerturb

/-! Regularize the axial zeros of a nonneutral array while retaining the cardinality of a finite off-axis sample. -/
open Filter Set OMA.MaxwellMeridianRescale OMA.MaxwellMeridianPerturb OMA.MaxwellMeridianPhysical OMA.MaxwellMeridianCoefficient
open scoped Topology

namespace OMA.MaxwellMeridianRegular
noncomputable def column (t x : ℝ) : ℝ := (t-x)/|x-t|^3

theorem column_differentiable (t x : ℝ) (hx : x ≠ t) :
    DifferentiableAt ℝ (column t) x := by
  have he : x - t ≠ 0 := sub_ne_zero.mpr hx
  have hd : DifferentiableAt ℝ (fun y : ℝ => t-y) x := by fun_prop
  exact hd.div
    (((differentiableAt_id.sub_const t).abs he).pow 3) (pow_ne_zero _ (abs_ne_zero.mpr he))

theorem regular_parameter {n : ℕ} (t c : Fin n → ℝ) (j : Fin n) (hj : c j ≠ 0)
    (hq : ∑ i, c i ≠ 0) (P : ℝ → Prop) (hp : ∀ᶠ ε in 𝓝[>] 0, P ε) :
    ∃ ε : ℝ, let b (i : Fin n) := c i + if i=j then ε else 0
      (∑ i, b i) ≠ 0 ∧ (∀ x : ℝ, (∀ i, b i ≠ 0 → x ≠ t i) →
        let f := fun y : ℝ => ∑ i, b i * (t i-y) / |y-t i|^3
        f x = 0 → deriv f x ≠ 0) ∧ P ε := by
  classical
  let S := {x : ℝ | ∀ i, c i ≠ 0 → x ≠ t i}
  let F := fun x : ℝ => ∑ i, c i * column (t i) x
  have hf (x : ℝ) (hx : x ∈ S) : DifferentiableAt ℝ F x := by
    apply DifferentiableAt.fun_sum
    intro i _
    by_cases hci : c i = 0
    · simp [hci]
    · exact (column_differentiable _ _ (hx i hci)).const_mul _
  have hne (a : ℝ) (ha : a ≠ 0) : ∀ᶠ ε in 𝓝[>] (0:ℝ), a+ε ≠ 0 := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (continuous_const.add continuous_id).continuousAt.eventually_ne (by simpa using ha)
  obtain ⟨r,hr,hrP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hp.and ((hne _ hj).and (hne _ hq)))
  obtain ⟨ε,hε,hreg⟩ := regular_strength F (column (t j)) S hf
    (fun x hx => column_differentiable _ _ (hx j hj))
    (fun x hx => div_ne_zero (sub_ne_zero.mpr (hx j hj).symm)
      (pow_ne_zero _ (abs_ne_zero.mpr (sub_ne_zero.mpr (hx j hj))))) 0 r hr
  obtain ⟨hP,hjn,hqn⟩ := hrP hε
  let b (i : Fin n) := c i + if i=j then ε else 0
  refine ⟨ε,?_,?_,hP⟩
  · simpa [Finset.sum_add_distrib] using hqn
  · intro x hx
    have hS : x ∈ S := by
      intro i hi
      apply hx i
      by_cases h : i=j
      · simpa [h] using hjn
      · simpa [h] using hi
    have he : (fun y : ℝ => ∑ i, b i * (t i-y) / |y-t i|^3) =
        (fun y => F y + ε * column (t j) y) := by
      funext y
      simp [b,F,column,add_mul,add_div,Finset.sum_add_distrib,ite_mul,ite_div,mul_div_assoc]
    change (fun y : ℝ => ∑ i, b i * (t i-y) / |y-t i|^3) x = 0 →
      deriv (fun y : ℝ => ∑ i, b i * (t i-y) / |y-t i|^3) x ≠ 0
    rw [he]
    exact hreg x hS

end OMA.MaxwellMeridianRegular

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro m hm t c ht hc hq T hT
  obtain ⟨j,hj⟩ := hc
  have hc : ∃ i, c i ≠ 0 := ⟨j,hj⟩
  have expansions : ∀ {n : ℕ} (t c : Fin n → ℝ), Function.Injective t → (∃ i, c i ≠ 0) →
      ∀ w : ℂ, 0 < w.im → field t c w = 0 →
      ∃ d : ℕ, 0 < d ∧ ∃ A : ℂ, A ≠ 0 ∧ ∃ R : ℝ × ℂ → ℂ,
        (∀ u, ContDiffAt ℝ 1 R (0,u)) ∧ ∀ u, ∀ᶠ z : ℝ × ℂ in 𝓝 (0,u),
          field t c (w + z.1 • z.2) = z.1^d • (A*z.2^d + z.1 • R z) := by
    intro n t c ht hc w hw hroot
    apply OMA.MaxwellMeridianAssemble.expansions_of_local_forms t c ht hc w hw hroot
    · have hsite (i : Fin n) : w ≠ (t i : ℂ) := by
        intro h
        have he := congrArg Complex.im h
        simp at he
        linarith
      have hfamily := Filter.eventually_all.mpr (fun i : Fin n => physical_expansion (c i) (t i) w (hsite i))
      filter_upwards [hfamily] with h hh
      rw [field_eq_complex_sum]
      apply Finset.sum_congr rfl
      intro i _
      simpa [map_mul] using hh i
    · intro d hd
      exact scaled_sum _ _ _ _ d hd
  have hnear := meridional_sample_of_leading_power t c j T (fun w hw => (hT w hw).1) (by
    intro v hv
    let w : ℂ := ⟨v.1,Real.sqrt v.2⟩
    obtain ⟨hr,hz,hy⟩ := hT v hv
    have hw : 0 < w.im := Real.sqrt_pos.mpr hr
    have hfield : field t c w = 0 := by
      apply Complex.ext
      · simpa [field,w,Real.sq_sqrt hr.le] using hz
      · simp [field,w,Real.sq_sqrt hr.le,hy]
    obtain ⟨d,hd,A,hA,R,hR,hexp⟩ := expansions t c ht hc w hw hfield
    obtain ⟨B,G,hB,hG,hlocal⟩ := perturbed_model t c j w hw d A R hR hexp
    exact ⟨d,A,B,G,hd,hA,hB,hG,hlocal⟩)
  obtain ⟨ε,hq',hax,hb⟩ := OMA.MaxwellMeridianRegular.regular_parameter t c j hj hq _ hnear
  exact ⟨_,hq',hax,hb⟩
