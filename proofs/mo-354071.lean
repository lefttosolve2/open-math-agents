import OMAStatements.S_mo_354071


namespace OMA.X_mo_354071

open scoped Manifold ContDiff Topology
open OMA.S_mo_354071

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ_p ⋊ C₂`, with `C₂` acting by negation. -/
def G : Type := ℤ_[p] × Bool

def sg (b : Bool) : ℤ_[p] := if b then -1 else 1

instance : Mul (G p) := ⟨fun a b => ((a.1 + sg p a.2 * b.1 : ℤ_[p]), xor a.2 b.2)⟩
instance : One (G p) := ⟨((0 : ℤ_[p]), false)⟩
instance : Inv (G p) := ⟨fun a => ((-(sg p a.2 * a.1) : ℤ_[p]), a.2)⟩

theorem mul_def (a b : G p) :
    a * b = (((a.1 + sg p a.2 * b.1 : ℤ_[p]), xor a.2 b.2) : ℤ_[p] × Bool) := rfl
theorem one_def : (1 : G p) = (((0 : ℤ_[p]), false) : ℤ_[p] × Bool) := rfl
theorem inv_def (a : G p) : a⁻¹ = (((-(sg p a.2 * a.1) : ℤ_[p]), a.2) : ℤ_[p] × Bool) := rfl

instance : Group (G p) where
  mul_assoc a b c := by
    refine Prod.ext ?_ ?_
    · show a.1 + sg p a.2 * b.1 + sg p (xor a.2 b.2) * c.1
        = a.1 + sg p a.2 * (b.1 + sg p b.2 * c.1)
      generalize a.2 = s
      generalize b.2 = t
      cases s <;> cases t <;> simp [sg] <;> ring
    · show xor (xor a.2 b.2) c.2 = xor a.2 (xor b.2 c.2)
      exact Bool.xor_assoc _ _ _
  one_mul a := by
    refine Prod.ext ?_ ?_
    · show 0 + sg p false * a.1 = a.1
      simp [sg]
    · show xor false a.2 = a.2
      exact Bool.false_xor _
  mul_one a := by
    refine Prod.ext ?_ ?_
    · show a.1 + sg p a.2 * 0 = a.1
      simp
    · show xor a.2 false = a.2
      exact Bool.xor_false _
  inv_mul_cancel a := by
    refine Prod.ext ?_ ?_
    · show -(sg p a.2 * a.1) + sg p a.2 * a.1 = 0
      exact neg_add_cancel _
    · show xor a.2 a.2 = false
      exact Bool.xor_self _

instance : TopologicalSpace (G p) := inferInstanceAs (TopologicalSpace (ℤ_[p] × Bool))
instance : T2Space (G p) := inferInstanceAs (T2Space (ℤ_[p] × Bool))
instance : CompactSpace (G p) := inferInstanceAs (CompactSpace (ℤ_[p] × Bool))
instance : Nonempty (G p) := ⟨1⟩

/-- The coordinate: `ℤ_p × {false}` goes to `ℤ_p`, `ℤ_p × {true}` to `1/p + ℤ_p`. -/
noncomputable def e (a : G p) : ℚ_[p] := (a.1 : ℚ_[p]) + if a.2 then (p : ℚ_[p])⁻¹ else 0

/-- The indicator of the complement of the unit ball. -/
noncomputable def chi (u : ℚ_[p]) : ℚ_[p] := if ‖u‖ ≤ 1 then 0 else 1

theorem one_lt_norm_inv : 1 < ‖(p : ℚ_[p])⁻¹‖ := by
  rw [norm_inv, Padic.norm_p, inv_inv]
  exact_mod_cast (Fact.out : p.Prime).one_lt

theorem norm_coe_le (x : ℤ_[p]) : ‖(x : ℚ_[p])‖ ≤ 1 := x.2

theorem not_le_shift (x : ℤ_[p]) : ¬ ‖(x : ℚ_[p]) + (p : ℚ_[p])⁻¹‖ ≤ 1 := by
  intro h
  have h1 := Padic.nonarchimedean ((x : ℚ_[p]) + (p : ℚ_[p])⁻¹) (-(x : ℚ_[p]))
  rw [add_neg_cancel_comm, norm_neg] at h1
  have h2 := norm_coe_le p x
  have h3 := one_lt_norm_inv p
  have : max ‖(x : ℚ_[p]) + (p : ℚ_[p])⁻¹‖ ‖(x : ℚ_[p])‖ ≤ 1 := max_le h h2
  linarith

theorem chi_e (a : G p) : chi p (e p a) = if a.2 then 1 else 0 := by
  obtain ⟨x, s⟩ := a
  cases s
  · simp [chi, e, PadicInt.norm_le_one x]
  · simp [chi, e, not_le_shift p x]

theorem e_injective : Function.Injective (e p) := by
  intro a b h
  have hc := congrArg (chi p) h
  rw [chi_e, chi_e] at hc
  obtain ⟨x, s⟩ := a
  obtain ⟨y, t⟩ := b
  have hst : s = t := by
    cases s <;> cases t <;> simp at hc <;> rfl
  subst hst
  have hxy : (x : ℚ_[p]) = y := by
    simpa [e] using h
  exact Prod.ext (Subtype.ext hxy) rfl

theorem e_continuous : Continuous (e p) := by
  have h1 : Continuous fun a : ℤ_[p] × Bool => (a.1 : ℚ_[p]) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun a : ℤ_[p] × Bool => (if a.2 then (p : ℚ_[p])⁻¹ else 0) :=
    (continuous_of_discreteTopology (f := fun b : Bool => if b then (p : ℚ_[p])⁻¹ else 0)).comp
      continuous_snd
  exact h1.add h2

theorem e_isOpenMap : IsOpenMap (e p) := by
  intro U hU
  have hU' : IsOpen (U : Set (ℤ_[p] × Bool)) := hU
  let U0 : Set ℤ_[p] := {x | ((x, false) : ℤ_[p] × Bool) ∈ U}
  let U1 : Set ℤ_[p] := {x | ((x, true) : ℤ_[p] × Bool) ∈ U}
  have hU0 : IsOpen U0 := hU'.preimage (continuous_id.prodMk continuous_const)
  have hU1 : IsOpen U1 := hU'.preimage (continuous_id.prodMk continuous_const)
  have hset : e p '' U = ((↑) '' U0) ∪ ((fun u => u + (p : ℚ_[p])⁻¹) '' ((↑) '' U1)) := by
    ext u
    constructor
    · rintro ⟨⟨x, s⟩, hx, rfl⟩
      cases s
      · left; exact ⟨x, hx, by simp [e]⟩
      · right; exact ⟨x, ⟨x, hx, rfl⟩, by simp [e]⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
      · exact ⟨(x, false), hx, by simp [e]⟩
      · exact ⟨(x, true), hx, by simp [e]⟩
  rw [hset]
  exact (PadicInt.isOpenEmbedding_coe.isOpenMap _ hU0).union
    ((Homeomorph.addRight _).isOpenMap _ (PadicInt.isOpenEmbedding_coe.isOpenMap _ hU1))

theorem isOpenEmbedding_e : Topology.IsOpenEmbedding (e p) :=
  .of_continuous_injective_isOpenMap (e_continuous p) (e_injective p) (e_isOpenMap p)

noncomputable instance : ChartedSpace ℚ_[p] (G p) := (isOpenEmbedding_e p).singletonChartedSpace

instance : IsManifold 𝓘(ℚ_[p], ℚ_[p]) ω (G p) := (isOpenEmbedding_e p).isManifold_singleton

theorem chi_contDiff : ContDiff ℚ_[p] ω (chi p) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : ‖u‖ ≤ 1
  · have hopen : IsOpen {v : ℚ_[p] | ‖v‖ ≤ 1} := by
      have := IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) (r := 1) one_ne_zero
      simpa [Metric.closedBall, dist_zero_right] using this
    have hev : chi p =ᶠ[𝓝 u] fun _ => (0 : ℚ_[p]) := by
      filter_upwards [hopen.mem_nhds hu] with v hv
      simp [chi, show ‖v‖ ≤ 1 from hv]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hopen : IsOpen {v : ℚ_[p] | ¬ ‖v‖ ≤ 1} := by
      simpa only [not_le] using isOpen_lt continuous_const continuous_norm
    have hev : chi p =ᶠ[𝓝 u] fun _ => (1 : ℚ_[p]) := by
      filter_upwards [hopen.mem_nhds hu] with v hv
      simp [chi, hv]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Multiplication in the coordinate. -/
noncomputable def F2 (w : ℚ_[p] × ℚ_[p]) : ℚ_[p] :=
  w.1 - chi p w.1 * (p : ℚ_[p])⁻¹ + (1 - 2 * chi p w.1) * (w.2 - chi p w.2 * (p : ℚ_[p])⁻¹)
    + (chi p w.1 + chi p w.2 - 2 * chi p w.1 * chi p w.2) * (p : ℚ_[p])⁻¹

/-- Inversion in the coordinate. -/
noncomputable def F1 (u : ℚ_[p]) : ℚ_[p] :=
  -((1 - 2 * chi p u) * (u - chi p u * (p : ℚ_[p])⁻¹)) + chi p u * (p : ℚ_[p])⁻¹

theorem e_mul (a b : G p) : e p (a * b) = F2 p (e p a, e p b) := by
  simp only [F2, chi_e]
  show ((a.1 + sg p a.2 * b.1 : ℤ_[p]) : ℚ_[p]) + (if xor a.2 b.2 then (p : ℚ_[p])⁻¹ else 0)
    = _
  simp only [e]
  generalize a.1 = x
  generalize b.1 = y
  generalize a.2 = s
  generalize b.2 = t
  cases s <;> cases t <;> simp [sg] <;> ring

theorem e_inv (a : G p) : e p a⁻¹ = F1 p (e p a) := by
  simp only [F1, chi_e]
  show ((-(sg p a.2 * a.1) : ℤ_[p]) : ℚ_[p]) + (if a.2 then (p : ℚ_[p])⁻¹ else 0) = _
  simp only [e]
  generalize a.1 = x
  generalize a.2 = s
  cases s <;> simp [sg] <;> ring

theorem F2_contDiff : ContDiff ℚ_[p] ω (F2 p) := by
  have h1 : ContDiff ℚ_[p] ω fun w : ℚ_[p] × ℚ_[p] => chi p w.1 :=
    (chi_contDiff p).comp contDiff_fst
  have h2 : ContDiff ℚ_[p] ω fun w : ℚ_[p] × ℚ_[p] => chi p w.2 :=
    (chi_contDiff p).comp contDiff_snd
  unfold F2
  fun_prop

theorem F1_contDiff : ContDiff ℚ_[p] ω (F1 p) := by
  have h1 := chi_contDiff p
  unfold F1
  fun_prop

instance : LieGroup 𝓘(ℚ_[p], ℚ_[p]) ω (G p) where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_e p)
    have : (e p) ∘ (fun x : G p × G p => x.1 * x.2) =
        F2 p ∘ (fun x : G p × G p => (e p x.1, e p x.2)) := by
      funext x
      exact e_mul p x.1 x.2
    rw [this]
    have h2 : ContMDiff (𝓘(ℚ_[p], ℚ_[p]).prod 𝓘(ℚ_[p], ℚ_[p])) 𝓘(ℚ_[p], ℚ_[p] × ℚ_[p]) ω
        (fun x : G p × G p => (e p x.1, e p x.2)) :=
      ((contMDiff_isOpenEmbedding (isOpenEmbedding_e p)).comp contMDiff_fst).prodMk_space
        ((contMDiff_isOpenEmbedding (isOpenEmbedding_e p)).comp contMDiff_snd)
    refine ContMDiff.comp ?_ h2
    rw [contMDiff_iff_contDiff]
    exact F2_contDiff p
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_e p)
    have : (e p) ∘ (fun x : G p => x⁻¹) = F1 p ∘ e p := by
      funext x
      exact e_inv p x
    rw [this]
    refine ContMDiff.comp ?_ (contMDiff_isOpenEmbedding (isOpenEmbedding_e p))
    rw [contMDiff_iff_contDiff]
    exact F1_contDiff p

theorem gl_comm (A B : Matrix.GeneralLinearGroup (Fin 1) ℚ_[p]) : A * B = B * A := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem notClaim : ¬ EmbeddingClaim ℚ_[p] 1 := by
  intro h
  rcases h ℚ_[p] (Module.finrank_self ℚ_[p]) (G p) with ⟨f, hf, -⟩ | ⟨f, hf⟩
  · let a : G p := (((0 : ℤ_[p]), true) : ℤ_[p] × Bool)
    have haa : a * a = 1 := by
      exact Prod.ext (show (0 : ℤ_[p]) + sg p true * 0 = 0 by simp) rfl
    have hfa : f a = 1 := by
      have h2 : f a * f a = 1 := by rw [← map_mul, haa, map_one]
      have h3 : (f a).toAdd + (f a).toAdd = 0 := by
        rw [← toAdd_mul, h2, toAdd_one]
      have h4 : (f a).toAdd = 0 := by
        funext i
        have := congrFun h3 i
        simp only [Pi.add_apply, Pi.zero_apply] at this
        simpa using (add_self_eq_zero.mp this)
      rw [← ofAdd_toAdd (f a), h4, ofAdd_zero]
    have : a = 1 := hf.injective (by rw [hfa, map_one])
    have := congrArg Prod.snd this
    simp [a, one_def] at this
  · let a : G p := (((0 : ℤ_[p]), true) : ℤ_[p] × Bool)
    let b : G p := (((1 : ℤ_[p]), false) : ℤ_[p] × Bool)
    have hab : a * b = b * a := hf.injective (by rw [map_mul, map_mul, gl_comm])
    have h1 : (0 : ℤ_[p]) + sg p true * 1 = 1 + sg p false * 0 := congrArg Prod.fst hab
    have h2 : ((2 : ℤ_[p]) : ℚ_[p]) = 0 := by
      have : (-1 : ℤ_[p]) = 1 := by simpa [sg] using h1
      have h3 : (2 : ℤ_[p]) = 0 := by
        calc (2 : ℤ_[p]) = 1 - (-1) := by ring
          _ = 0 := by rw [this, sub_self]
      rw [h3]; rfl
    norm_num at h2

theorem main' : (¬ ∀ (K : Type) [NontriviallyNormedField K] [LocallyCompactSpace K]
      [IsUltrametricDist K] [CharZero K] (n : ℕ), EmbeddingClaim K n) ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ EmbeddingClaim ℚ_[p] 1 :=
  ⟨fun h => notClaim 2 (h ℚ_[2] 1), fun p _ => notClaim p⟩

end

end OMA.X_mo_354071

theorem OMA.solution : type_of% @OMA.S_mo_354071.main := by
  exact OMA.X_mo_354071.main'
