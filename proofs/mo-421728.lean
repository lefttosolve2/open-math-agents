import OMAStatements.S_mo_421728

open OMA.S_mo_421728 Filter Matrix
open scoped Topology PowerSeries PowerSeries.WithPiTopology LaurentSeries WithZero
open MonoidWithZeroHom.ValueGroup₀


variable (p : ℕ) [Fact p.Prime]

private theorem continuous_coeff_inclusion :
    Continuous (algebraMap (Integers p) (OMA.S_mo_421728.Field p)) := by
  rw [continuous_iff_continuousAt]
  intro f
  apply Filter.tendsto_def.mpr
  intro U hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hU
  let D := -(WithZero.log (embedding γ.val) - 1)
  have hD : WithZero.exp (-D) < embedding γ.val := by
    rw [← WithZero.lt_log_iff_exp_lt (by simp)]
    dsimp [D]
    omega
  let d : ℕ := D.toNat
  have hlarge : ∀ᶠ g : Integers p in 𝓝 f,
      ∀ n : ℕ, n < d → PowerSeries.coeff n g = PowerSeries.coeff n f := by
    classical
    have hfinite : (Set.Iio d).Finite := Set.finite_Iio d
    have hev : ∀ n ∈ Set.Iio d, ∀ᶠ g : Integers p in 𝓝 f,
        PowerSeries.coeff n g = PowerSeries.coeff n f := by
      intro n _
      have hh := (PowerSeries.WithPiTopology.continuous_coeff (ZMod p) n).continuousAt (x := f)
      exact hh.eventually ((isOpen_discrete {PowerSeries.coeff n f}).mem_nhds (by simp))
    exact (hfinite.eventually_all.mpr hev)
  filter_upwards [hlarge] with g hg
  apply hγ
  change Valued.v.restrict (_ - _) < γ.val
  rw [Valued.v.restrict_lt_iff_lt_embedding]
  apply lt_of_le_of_lt _ hD
  rw [← map_sub, LaurentSeries.coe_algebraMap]
  apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (ZMod p)).mpr
  intro n hn
  by_cases h : 0 ≤ n
  · lift n to ℕ using h
    rw [PowerSeries.coeff_coe, if_neg (not_lt_of_ge (Int.natCast_nonneg n)),
      Int.natAbs_natCast, map_sub, sub_eq_zero]
    apply hg
    change n < D.toNat
    omega
  · rw [PowerSeries.coeff_coe, if_pos (lt_of_not_ge h)]

private theorem continuous_derivative :
    Continuous (PowerSeries.derivative (R := ZMod p)) := by
  change Continuous (fun f : Integers p => fun n : Unit →₀ ℕ =>
    (PowerSeries.derivative (R := ZMod p) f : Integers p) n)
  apply continuous_pi
  intro n
  have e : n = Finsupp.single () (n ()) := by
    apply Finsupp.ext
    intro i
    cases i
    simp
  rw [e]
  change Continuous (fun f : Integers p => PowerSeries.coeff (n ())
    (PowerSeries.derivative (R := ZMod p) f))
  simp only [PowerSeries.coeff_derivative]
  exact (PowerSeries.WithPiTopology.continuous_coeff (ZMod p) (n () + 1)).mul continuous_const

private noncomputable def diff (g : CompactOpen p) : MatrixSpace p :=
  Matrix.of fun i j => algebraMap (Integers p) (OMA.S_mo_421728.Field p)
    (PowerSeries.derivative (R := ZMod p) (g.val i j))

private theorem embed_mul (g h : CompactOpen p) :
    embed p (g * h) = embed p g * embed p h := by
  exact (algebraMap (Integers p) (OMA.S_mo_421728.Field p)).mapMatrix.map_mul g.val h.val

private theorem embed_mul_inv (g : CompactOpen p) : embed p g * embed p g⁻¹ = 1 := by
  rw [← embed_mul, mul_inv_cancel]
  simp [embed]

private theorem embed_inv_mul (g : CompactOpen p) : embed p g⁻¹ * embed p g = 1 := by
  rw [← embed_mul, inv_mul_cancel]
  simp [embed]

private theorem diff_mul (g h : CompactOpen p) :
    diff p (g * h) = diff p g * embed p h + embed p g * diff p h := by
  apply Matrix.ext
  intro i j
  simp [diff, embed, Matrix.mul_apply, Fin.sum_univ_two, Derivation.leibniz, smul_eq_mul]
  ring

private noncomputable def cocycle (g : CompactOpen p) : MatrixSpace p :=
  diff p g * embed p g⁻¹

private theorem cocycle_trace (g : CompactOpen p) : (cocycle p g).trace = 0 := by
  have hh := congrArg (fun a : Integers p =>
    algebraMap (Integers p) (OMA.S_mo_421728.Field p) (PowerSeries.derivative (R := ZMod p) a)) g.property
  simp only [Matrix.det_fin_two, map_sub, Derivation.leibniz, smul_eq_mul, map_add,
    map_mul, Derivation.map_one_eq_zero, map_zero] at hh
  simp [cocycle, diff, embed, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.adjugate_fin_two]
  linear_combination hh

private theorem cocycle_continuous : Continuous (cocycle p) := by
  have hval (i j : Fin 2) : Continuous (fun g : CompactOpen p => g.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hd : Continuous (diff p) := by
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_coeff_inclusion p).comp ((continuous_derivative p).comp (hval i j))
  have hi : Continuous (fun g : CompactOpen p => embed p g⁻¹) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [embed, Matrix.adjugate_fin_two]
    all_goals first
      | exact (continuous_coeff_inclusion p).comp (hval _ _)
      | exact ((continuous_coeff_inclusion p).comp (hval _ _)).neg
  exact hd.mul hi

theorem OMA.solution : type_of% @OMA.S_mo_421728.main := by
  intro p hp hgt
  refine ⟨cocycle p, cocycle_continuous p, cocycle_trace p, ?_, ?_⟩
  · intro g h
    rw [cocycle, diff_mul, _root_.mul_inv_rev, embed_mul, add_mul]
    simp only [mul_assoc, ← mul_assoc (embed p h), embed_mul_inv, one_mul,
      cocycle]
  · intro a _ ha
    let u : Integers p := PowerSeries.X + 1
    have hu : PowerSeries.constantCoeff u ≠ 0 := by simp [u]
    let g : CompactOpen p :=
      ⟨!![u, 0; 0, u⁻¹], by
        simpa [Matrix.det_fin_two, mul_comm] using PowerSeries.inv_mul_cancel u hu⟩
    have hg : g.val = !![u, 0; 0, u⁻¹] := rfl
    have hinv : (g⁻¹).val = !![u⁻¹, 0; 0, u] := by
      refine (Matrix.SpecialLinearGroup.coe_inv g).trans ?_
      rw [hg, Matrix.adjugate_fin_two_of]
      simp
    have he := congrArg (fun m : MatrixSpace p => m 0 0) (ha g)
    let j := algebraMap (Integers p) (OMA.S_mo_421728.Field p)
    have hj : j u * j u⁻¹ = 1 := by
      rw [← map_mul, mul_comm u, PowerSeries.inv_mul_cancel u hu, map_one]
    have he' : j u⁻¹ = j u * a 0 0 * j u⁻¹ - a 0 0 := by
      simpa [cocycle, diff, embed, hg, hinv, u, j, Matrix.mul_apply, Fin.sum_univ_two] using he
    have hz : j u⁻¹ = 0 := by
      rw [he', mul_comm (j u) (a 0 0), mul_assoc, hj, mul_one, sub_self]
    rw [hz, mul_zero] at hj
    exact zero_ne_one hj
