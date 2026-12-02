import OMAStatements.S_arxiv_2405_19881
import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open OMA.S_arxiv_2405_19881

namespace Arxiv240519881Proof

abbrev Ω := Σ m : ℕ, Fin (2 ^ m)

instance : MeasurableSpace Ω := ⊤
instance : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩

noncomputable def weight (ω : Ω) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞)⁻¹) ^ (2 * ω.1 + 1)

noncomputable def μ : Measure Ω :=
  Measure.sum (fun ω : Ω => weight ω • Measure.dirac ω)

lemma tsum_inv_two_pow : ∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ m = 2 := by
  rw [ENNReal.tsum_geometric]
  have h1 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by simp)]
    have : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 2 * (2 : ℝ≥0∞)⁻¹ := by rw [two_mul]
    rw [this, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  rw [h1, inv_inv]

lemma tsum_weight : ∑' ω : Ω, weight ω = 1 := by
  rw [ENNReal.tsum_sigma']
  have hfiber : ∀ m : ℕ, (∑' _ : Fin (2 ^ m), weight ⟨m, ‹_›⟩) = ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
    intro m
    rw [tsum_fintype]
    simp only [weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have hpow : ((2 : ℝ≥0∞)⁻¹) ^ (2 * m + 1) = ((2 : ℝ≥0∞)⁻¹) ^ m * ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
      one_pow, one_mul]
  simp_rw [hfiber]
  have hshift : (fun m : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (m + 1)) =
      fun m => (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ m := by
    funext m; rw [pow_succ']
  rw [hshift, ENNReal.tsum_mul_left, tsum_inv_two_pow,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

instance : IsProbabilityMeasure μ := by
  constructor
  unfold μ
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact tsum_weight

noncomputable def A1 : (Fin 1 → ℝ) ≃ₗ[ℝ] Point 1 :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm

lemma norm_A1 (v : Fin 1 → ℝ) : ‖A1 v‖ = |v 0| := by
  rw [PiLp.norm_eq_of_L2]
  simp [A1, Real.sqrt_sq_eq_abs]

noncomputable def p1 (z : Site 1) (ω : Ω) : Point 1 :=
  A1 (fun _ => -((((z 0 - (ω.2.val : ℤ)) % ((2 ^ ω.1 : ℕ) : ℤ) : ℤ)) : ℝ))

def shiftFin (m : ℕ) (k : ℤ) (φ : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨(((φ.val : ℤ) - k) % ((2 ^ m : ℕ) : ℤ)).toNat, by
    have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
    have hnn : 0 ≤ ((φ.val : ℤ) - k) % ((2 ^ m : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
    have hlt : ((φ.val : ℤ) - k) % ((2 ^ m : ℕ) : ℤ) < ((2 ^ m : ℕ) : ℤ) := Int.emod_lt_of_pos _ hpos
    omega⟩

def shiftEquiv (k : ℤ) : Ω ≃ Ω where
  toFun ω := ⟨ω.1, shiftFin ω.1 k ω.2⟩
  invFun ω := ⟨ω.1, shiftFin ω.1 (-k) ω.2⟩
  left_inv ω := by
    rcases ω with ⟨m, φ⟩
    dsimp
    congr 1
    apply Fin.ext
    dsimp [shiftFin]
    have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
    have hnn : 0 ≤ ((φ.val : ℤ) - k) % ((2 ^ m : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
    have h1 : (((((φ.val : ℤ) - k) % ((2 ^ m : ℕ) : ℤ)).toNat : ℤ) - (-k)) % ((2 ^ m : ℕ) : ℤ) =
        (φ.val : ℤ) := by
      rw [Int.toNat_of_nonneg hnn, sub_neg_eq_add, Int.add_emod, Int.emod_emod, ← Int.add_emod,
          sub_add_cancel, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast φ.isLt)]
    push_cast at h1
    rw [h1]
    exact Int.toNat_natCast φ.val
  right_inv ω := by
    rcases ω with ⟨m, φ⟩
    dsimp
    congr 1
    apply Fin.ext
    dsimp [shiftFin]
    have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
    have hnn : 0 ≤ ((φ.val : ℤ) - (-k)) % ((2 ^ m : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
    have h1 : (((((φ.val : ℤ) - (-k)) % ((2 ^ m : ℕ) : ℤ)).toNat : ℤ) - k) % ((2 ^ m : ℕ) : ℤ) =
        (φ.val : ℤ) := by
      rw [Int.toNat_of_nonneg hnn, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
          sub_neg_eq_add, add_sub_cancel_right,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast φ.isLt)]
    push_cast at h1
    rw [h1]
    exact Int.toNat_natCast φ.val

lemma p1_shift (a z : Site 1) (ω : Ω) : p1 (z + a) ω = p1 z (shiftEquiv (a 0) ω) := by
  rcases ω with ⟨m, φ⟩
  have hpos : (0 : ℤ) < ((2 ^ m : ℕ) : ℤ) := by positivity
  have hnn : 0 ≤ ((φ.val : ℤ) - a 0) % ((2 ^ m : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
  have hmod : ((z + a) 0 - (φ.val : ℤ)) % ((2 ^ m : ℕ) : ℤ) =
      (z 0 - ((((φ.val : ℤ) - a 0) % ((2 ^ m : ℕ) : ℤ)).toNat : ℤ)) % ((2 ^ m : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg hnn]
    change (z 0 + a 0 - (φ.val : ℤ)) % ((2 ^ m : ℕ) : ℤ) =
      (z 0 - (((φ.val : ℤ) - a 0) % ((2 ^ m : ℕ) : ℤ))) % ((2 ^ m : ℕ) : ℤ)
    rw [Int.sub_emod (z 0), Int.emod_emod, ← Int.sub_emod]
    congr 1
    ring
  change A1 (fun _ => -(((((z + a) 0 - (φ.val : ℤ)) % ((2 ^ m : ℕ) : ℤ) : ℤ)) : ℝ)) =
    A1 (fun _ => -((((z 0 - ((((φ.val : ℤ) - a 0) % ((2 ^ m : ℕ) : ℤ)).toNat : ℤ)) % ((2 ^ m : ℕ) : ℤ) : ℤ)) : ℝ))
  rw [hmod]

lemma map_shiftEquiv (k : ℤ) : Measure.map (shiftEquiv k) μ = μ := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  unfold μ
  have hpre : MeasurableSet (shiftEquiv k ⁻¹' s) := hs.preimage (measurable_of_countable _)
  rw [Measure.sum_apply _ hpre, Measure.sum_apply _ hs]
  calc
    ∑' ω, (weight ω • Measure.dirac ω) (shiftEquiv k ⁻¹' s)
        = ∑' ω, (weight (shiftEquiv k ω) • Measure.dirac (shiftEquiv k ω)) s := by
          refine tsum_congr fun ω => ?_
          have hw : weight (shiftEquiv k ω) = weight ω := rfl
          rw [hw, Measure.smul_apply, Measure.smul_apply,
              Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hs]
          simp only [Set.indicator, Set.mem_preimage, Pi.one_apply]
          rfl
    _ = ∑' ω, (weight ω • Measure.dirac ω) s :=
          (shiftEquiv k).tsum_eq (fun ω => (weight ω • Measure.dirac ω) s)

lemma p1_stat (a : Site 1) :
    Measure.map (fun ω z => p1 (z + a) ω) μ = Measure.map (fun ω z => p1 z ω) μ := by
  have hfun : (fun ω z => p1 (z + a) ω) = (fun ω z => p1 z ω) ∘ (shiftEquiv (a 0)) := by
    funext ω z
    exact p1_shift a z ω
  rw [hfun, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      map_shiftEquiv]

lemma count_lt_top_all (r : ℝ) (x : Ω × (Fin 1 → ℝ)) : count A1 p1 r x < ∞ := by
  rcases x with ⟨ω, u⟩
  unfold count
  let B : ℤ := ⌈|r| + |u 0| + ((2 ^ ω.1 : ℕ) : ℝ)⌉ + 1
  let S : Finset (Site 1) := (Finset.Icc (-B) B).image (fun k : ℤ => fun _ : Fin 1 => k)
  have hsupp : ∀ z : Site 1, z ∉ S →
      (if ‖A1 (fun i => (z i : ℝ) + u i) + p1 z ω‖ ≤ r then (1 : ℝ≥0∞) else 0) = 0 := by
    intro z hz
    rw [if_neg]
    intro hle
    apply hz
    have hsum : A1 (fun i => (z i : ℝ) + u i) + p1 z ω =
        A1 (fun _ => (z 0 : ℝ) + u 0 - ((((z 0 - (ω.2.val : ℤ)) % ((2 ^ ω.1 : ℕ) : ℤ) : ℤ)) : ℝ)) := by
      unfold p1
      rw [← map_add]
      congr 1; funext i
      simp only [Pi.add_apply]
      rw [Fin.eq_zero i]
      ring
    rw [hsum, norm_A1] at hle
    have hpos : (0 : ℤ) < ((2 ^ ω.1 : ℕ) : ℤ) := by positivity
    have hmod_nn : 0 ≤ (z 0 - (ω.2.val : ℤ)) % ((2 ^ ω.1 : ℕ) : ℤ) := Int.emod_nonneg _ hpos.ne'
    have hmod_lt : (z 0 - (ω.2.val : ℤ)) % ((2 ^ ω.1 : ℕ) : ℤ) < ((2 ^ ω.1 : ℕ) : ℤ) :=
      Int.emod_lt_of_pos _ hpos
    have hmod_abs : |((((z 0 - (ω.2.val : ℤ)) % ((2 ^ ω.1 : ℕ) : ℤ) : ℤ)) : ℝ)| ≤ ((2 ^ ω.1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast hmod_nn)]
      exact_mod_cast hmod_lt.le
    have hz_abs : |(z 0 : ℝ)| ≤ |r| + |u 0| + ((2 ^ ω.1 : ℕ) : ℝ) := by
      let s : ℝ := (z 0 : ℝ) + u 0 - ((((z 0 - (ω.2.val : ℤ)) % ((2 ^ ω.1 : ℕ) : ℤ) : ℤ)) : ℝ)
      let t : ℝ := ((((z 0 - (ω.2.val : ℤ)) % ((2 ^ ω.1 : ℕ) : ℤ) : ℤ)) : ℝ)
      have hstep : (z 0 : ℝ) = (s - u 0) + t := by dsimp [s, t]; ring
      have ha1 : |(s - u 0) + t| ≤ |s - u 0| + |t| := abs_add_le (s - u 0) t
      have ha2 : |s - u 0| ≤ |s| + |u 0| := abs_sub s (u 0)
      have hs_le : |s| ≤ r := hle
      have ht_le : |t| ≤ ((2 ^ ω.1 : ℕ) : ℝ) := hmod_abs
      have h1 : |(z 0 : ℝ)| ≤ |s| + |u 0| + |t| := by rw [hstep]; linarith
      linarith [le_abs_self r]
    have hB_ge : |r| + |u 0| + ((2 ^ ω.1 : ℕ) : ℝ) ≤ (B : ℝ) := by
      dsimp [B]
      rw [Int.cast_add, Int.cast_one]
      linarith [Int.le_ceil (|r| + |u 0| + ((2 ^ ω.1 : ℕ) : ℝ))]
    have hz_le_B : -B ≤ z 0 ∧ z 0 ≤ B := by
      have h1 : -(B : ℝ) ≤ (z 0 : ℝ) ∧ (z 0 : ℝ) ≤ (B : ℝ) := abs_le.mp (hz_abs.trans hB_ge)
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    refine Finset.mem_image.mpr ⟨z 0, Finset.mem_Icc.mpr hz_le_B, ?_⟩
    funext i; rw [Fin.eq_zero i]
  rw [tsum_eq_sum hsupp]
  exact ENNReal.sum_lt_top.mpr fun z _ => by split_ifs <;> simp

lemma uniformShift_cube : uniformShift 1 Set.univ = 1 := by
  unfold uniformShift cube
  rw [Measure.restrict_apply_univ]
  change Measure.pi (fun _ : Fin 1 => (volume : Measure ℝ)) (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  simp

lemma evariance_eq_top {r : ℝ} (hr : 1 ≤ r) :
    evariance (fun x => (count A1 p1 r x).toReal) (μ.prod (uniformShift 1)) = ⊤ := by
  unfold evariance
  let P := μ.prod (uniformShift 1)
  let X : Ω × (Fin 1 → ℝ) → ℝ := fun x => (count A1 p1 r x).toReal
  let c : ℝ := ∫ y, X y ∂P
  let M₀ : ℕ := Nat.ceil (2 * |c| + 4)
  have hX_ge : ∀ (m : ℕ) (u : Fin 1 → ℝ), u ∈ cube 1 →
      ((2 ^ m : ℕ) : ℝ) ≤ X (⟨m, ⟨0, pow_pos (by norm_num) m⟩⟩, u) := by
    intro m u hu
    let ω₀ : Ω := ⟨m, ⟨0, pow_pos (by norm_num) m⟩⟩
    have hfin : count A1 p1 r (ω₀, u) < ∞ := count_lt_top_all r (ω₀, u)
    let S : Finset (Site 1) := (Finset.range (2 ^ m)).image (fun k : ℕ => fun _ : Fin 1 => (k : ℤ))
    have hScard : S.card = 2 ^ m := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (2 ^ m)
      · intro k₁ k₂ h
        have h0 := congrFun h 0
        exact Nat.cast_injective h0
    have hle_count : ((2 ^ m : ℕ) : ℝ≥0∞) ≤ count A1 p1 r (ω₀, u) := by
      unfold count
      calc
        ((2 ^ m : ℕ) : ℝ≥0∞) = ∑ _z ∈ S, (1 : ℝ≥0∞) := by simp [hScard]
        _ = ∑ z ∈ S, (if ‖A1 (fun i => (z i : ℝ) + u i) + p1 z ω₀‖ ≤ r then (1 : ℝ≥0∞) else 0) := by
              refine Finset.sum_congr rfl fun z hz => ?_
              rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
              have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
              have hsum : A1 (fun i => ((k : ℤ) : ℝ) + u i) + p1 (fun _ => (k : ℤ)) ω₀ =
                  A1 (fun _ => u 0) := by
                unfold p1
                rw [← map_add]
                congr 1; funext i
                rw [Fin.eq_zero i]
                dsimp [ω₀]
                rw [sub_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hk_lt)]
                push_cast; ring
              rw [hsum, norm_A1]
              have hu0 : u 0 ∈ Set.Ico (0 : ℝ) 1 := hu 0 (Set.mem_univ 0)
              have hnorm_le : |u 0| ≤ r := by
                rw [abs_of_nonneg hu0.1]; linarith [hu0.2]
              rw [if_pos hnorm_le]
        _ ≤ ∑' z : Site 1, if ‖A1 (fun i => (z i : ℝ) + u i) + p1 z ω₀‖ ≤ r then (1 : ℝ≥0∞) else 0 :=
              ENNReal.sum_le_tsum S
    have htoReal : ((2 ^ m : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ≥0∞).toReal := by simp
    rw [htoReal]
    exact ENNReal.toReal_mono hfin.ne hle_count
  have hmeas_X : Measurable X := by
    have hmeas_c : Measurable (count A1 p1 r) := by
      unfold count
      refine Measurable.ennreal_tsum fun z => ?_
      refine Measurable.ite ?_ measurable_const measurable_const
      refine measurableSet_le ?_ measurable_const
      have h1 : Measurable (fun x : Ω × (Fin 1 → ℝ) => A1 (fun i => (z i : ℝ) + x.2 i)) := by
        refine A1.toContinuousLinearEquiv.continuous.measurable.comp ?_
        refine measurable_pi_lambda _ fun i => measurable_const.add ((measurable_pi_apply i).comp measurable_snd)
      have h2 : Measurable (fun x : Ω × (Fin 1 → ℝ) => p1 z x.1) :=
        (measurable_of_countable (fun ω : Ω => p1 z ω)).comp measurable_fst
      exact (h1.add h2).norm
    exact hmeas_c.ennreal_toReal
  have hmeas_integrand : Measurable (fun x : Ω × (Fin 1 → ℝ) => edist (X x) c ^ 2) :=
    ((hmeas_X.edist measurable_const).pow_const 2)
  haveI : IsFiniteMeasure (uniformShift 1) := ⟨by rw [uniformShift_cube]; exact ENNReal.one_lt_top⟩
  have hev_eq : (∫⁻ ω : Ω × (Fin 1 → ℝ), ‖X ω - c‖ₑ ^ 2 ∂P) =
      ∫⁻ x : Ω × (Fin 1 → ℝ), edist (X x) c ^ 2 ∂P := by
    refine lintegral_congr fun x => ?_
    rw [edist_eq_enorm_sub]
  change (∫⁻ ω : Ω × (Fin 1 → ℝ), ‖X ω - c‖ₑ ^ 2 ∂P) = ⊤
  rw [hev_eq, eq_top_iff]
  have hprod : ∫⁻ x, edist (X x) c ^ 2 ∂P =
      ∑' ω : Ω, weight ω * ∫⁻ u, edist (X (ω, u)) c ^ 2 ∂uniformShift 1 := by
    dsimp [P]
    rw [lintegral_prod _ hmeas_integrand.aemeasurable]
    unfold μ
    rw [lintegral_sum_measure]
    refine tsum_congr fun ω => ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ hmeas_integrand.lintegral_prod_right', smul_eq_mul]
  rw [hprod]
  let ω₀ : ℕ → Ω := fun m => ⟨m, ⟨0, pow_pos (by norm_num) m⟩⟩
  have hω₀_inj : Function.Injective ω₀ := fun m₁ m₂ h => by
    have := congrArg Sigma.fst h
    exact this
  have hterm_ge : ∀ m : ℕ, M₀ ≤ m →
      (1 / 8 : ℝ≥0∞) ≤ weight (ω₀ m) * ∫⁻ u, edist (X (ω₀ m, u)) c ^ 2 ∂uniformShift 1 := by
    intro m hm
    have h2m_ge : 2 * |c| + 4 ≤ ((2 ^ m : ℕ) : ℝ) := by
      have h1 : (M₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have h2 : 2 * |c| + 4 ≤ (M₀ : ℝ) := Nat.le_ceil _
      have h3 : (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      linarith
    have hint_ge : ((4 : ℝ≥0∞) ^ m) / 4 ≤ ∫⁻ u, edist (X (ω₀ m, u)) c ^ 2 ∂uniformShift 1 := by
      have hbound : ∀ u ∈ cube 1, ((4 : ℝ≥0∞) ^ m) / 4 ≤ edist (X (ω₀ m, u)) c ^ 2 := by
        intro u hu
        have hX := hX_ge m u hu
        have hdiff : ((2 ^ m : ℕ) : ℝ) / 2 ≤ |X (ω₀ m, u) - c| := by
          have h1 : X (ω₀ m, u) - c ≥ ((2 ^ m : ℕ) : ℝ) - |c| := by linarith [le_abs_self c]
          have h2 : ((2 ^ m : ℕ) : ℝ) / 2 ≤ ((2 ^ m : ℕ) : ℝ) - |c| := by linarith
          have h3 : 0 ≤ X (ω₀ m, u) - c := by linarith
          rw [abs_of_nonneg h3]; linarith
        rw [edist_dist, Real.dist_eq]
        have hreal : ENNReal.ofReal (((2 ^ m : ℕ) : ℝ) / 2) ^ 2 = ((4 : ℝ≥0∞) ^ m) / 4 := by
          rw [← ENNReal.ofReal_pow (by positivity)]
          have hsq : (((2 ^ m : ℕ) : ℝ) / 2) ^ 2 = ((4 : ℝ) ^ m) / 4 := by
            push_cast
            rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul]
            norm_num
          rw [hsq, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow (by norm_num)]
          norm_num
        rw [← hreal]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hdiff) 2
      calc
        ((4 : ℝ≥0∞) ^ m) / 4 = ∫⁻ _u, (((4 : ℝ≥0∞) ^ m) / 4) ∂uniformShift 1 := by
              rw [lintegral_const, uniformShift_cube, mul_one]
        _ ≤ ∫⁻ u, edist (X (ω₀ m, u)) c ^ 2 ∂uniformShift 1 := by
              unfold uniformShift
              refine setLIntegral_mono_ae (by fun_prop) ?_
              exact Filter.Eventually.of_forall hbound
    calc
      (1 / 8 : ℝ≥0∞) = weight (ω₀ m) * (((4 : ℝ≥0∞) ^ m) / 4) := by
            unfold weight
            dsimp [ω₀]
            have h2sq : ((2 : ℝ≥0∞)⁻¹) ^ 2 = (4 : ℝ≥0∞)⁻¹ := by
              rw [sq, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
              norm_num
            have hpow : ((2 : ℝ≥0∞)⁻¹) ^ (2 * m + 1) = (2 : ℝ≥0∞)⁻¹ * ((4 : ℝ≥0∞)⁻¹) ^ m := by
              rw [pow_succ', pow_mul, h2sq]
            have h4canc : ((4 : ℝ≥0∞)⁻¹) ^ m * (4 : ℝ≥0∞) ^ m = 1 := by
              rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
            rw [hpow, div_eq_mul_inv (1 : ℝ≥0∞), div_eq_mul_inv ((4 : ℝ≥0∞) ^ m), one_mul,
                mul_assoc, ← mul_assoc (((4 : ℝ≥0∞)⁻¹) ^ m) ((4 : ℝ≥0∞) ^ m),
                h4canc, one_mul, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            norm_num
      _ ≤ weight (ω₀ m) * ∫⁻ u, edist (X (ω₀ m, u)) c ^ 2 ∂uniformShift 1 := by gcongr
  calc
    (⊤ : ℝ≥0∞) = ∑' k : ℕ, (1 / 8 : ℝ≥0∞) := by
          symm
          exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
    _ ≤ ∑' k : ℕ, weight (ω₀ (k + M₀)) * ∫⁻ u, edist (X (ω₀ (k + M₀), u)) c ^ 2 ∂uniformShift 1 :=
          ENNReal.tsum_le_tsum fun k => hterm_ge (k + M₀) (by omega)
    _ ≤ ∑' ω : Ω, weight ω * ∫⁻ u, edist (X (ω, u)) c ^ 2 ∂uniformShift 1 := by
          refine ENNReal.tsum_comp_le_tsum_of_injective ?_ _
          intro k₁ k₂ h
          have h1 := hω₀_inj h
          omega

end Arxiv240519881Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_19881.main) := by
  intro hmain
  have htend := hmain 1 (by norm_num) Arxiv240519881Proof.A1 Arxiv240519881Proof.Ω
    Arxiv240519881Proof.μ Arxiv240519881Proof.p1
    (fun _ => measurable_of_countable _)
    Arxiv240519881Proof.p1_stat
    (fun r => Filter.Eventually.of_forall fun x => Arxiv240519881Proof.count_lt_top_all r x)
  have hev : ∀ᶠ r : ℝ in atTop,
      evariance (fun ω => (count Arxiv240519881Proof.A1 Arxiv240519881Proof.p1 r ω).toReal)
        (Arxiv240519881Proof.μ.prod (uniformShift 1)) / ENNReal.ofReal r ^ 1 = ⊤ := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Arxiv240519881Proof.evariance_eq_top hr, pow_one,
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  have htend_top : Tendsto
      (fun r : ℝ => evariance (fun ω => (count Arxiv240519881Proof.A1 Arxiv240519881Proof.p1 r ω).toReal)
        (Arxiv240519881Proof.μ.prod (uniformShift 1)) / ENNReal.ofReal r ^ 1)
      atTop (𝓝 ⊤) := tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  have h0top : (0 : ℝ≥0∞) = ⊤ := tendsto_nhds_unique htend htend_top
  exact ENNReal.zero_ne_top h0top
