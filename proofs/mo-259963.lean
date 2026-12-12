import OMAStatements.S_mo_259963
import Mathlib

open unitInterval OMA.S_mo_259963 Topology.RelCWComplex

private theorem circ_eq {a b : ℝ} (h : (a : AddCircle (1:ℝ)) = b) : ∃ m : ℤ, b = a + m := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1
    (by rw [AddCircle.coe_sub, ← h, sub_self] : ((b - a : ℝ) : AddCircle (1:ℝ)) = 0)
  exact ⟨m, by simp at hm; linarith⟩

private theorem int_const (γ : C(I, ℝ)) (h : ∀ t, ∃ m : ℤ, γ t = γ 0 + m) : γ 1 = γ 0 := by
  have := (isPreconnected_univ (α := I)).constant_of_mapsTo
    (isDiscrete_iff_discreteTopology.2 (NormedSpace.discreteTopology_zmultiples (1:ℝ)))
    (f := fun t => γ t - γ 0) (by fun_prop)
    (fun t _ => by obtain ⟨m, hm⟩ := h t; exact ⟨m, by simp [hm]⟩) (Set.mem_univ 1) (Set.mem_univ 0)
  linarith [show γ 1 - γ 0 = 0 by simpa using this]

private theorem fp {K : Type} [TopologicalSpace K] [Topology.CWComplex (Set.univ : Set K)]
    (hF : Topology.CWComplex.Finite (Set.univ : Set K)) : Finite (ZerothHomotopy K) := by
  have := finite_cells_of_finite (finite := hF)
  refine Finite.of_surjective (fun c : Σ n, cell (Set.univ : Set K) n =>
    (Quotient.mk _ (map c.1 c.2 0) : ZerothHomotopy K)) fun z => ?_
  induction z using Quotient.inductionOn with
  | h x =>
    obtain ⟨n, j, hj⟩ := Set.mem_iUnion₂.1 (by rw [Topology.CWComplex.union]; trivial :
      x ∈ ⋃ (n : ℕ) (j : cell (Set.univ : Set K) n), closedCell n j)
    refine ⟨⟨n, j⟩, Quotient.sound (((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩).image' (continuousOn n j)
      |>.joinedIn _ ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩ _ hj).joined⟩

private theorem ft {A B : Σ T : Type, TopologicalSpace T}
    (h : Relation.EqvGen (fun (A B : Σ T : Type, TopologicalSpace T) =>
      letI := A.2; letI := B.2; ∃ f : C(A.1, B.1), IsWeakHomotopyEquiv f) A B) :
    (@Finite (@ZerothHomotopy A.1 A.2)) ↔ (@Finite (@ZerothHomotopy B.1 B.2)) := by
  induction h with
  | rel X Y hxy =>
    let _ := X.2; let _ := Y.2
    obtain ⟨f, hf⟩ := hxy
    exact Equiv.finite_iff (.ofBijective _ hf.1)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem OMA.solution : type_of% @OMA.S_mo_259963.main := by
  intro h
  have cov := AddCircle.isCoveringMap_coe (1:ℝ)
  obtain ⟨En, inst, q, g, Φ, hq, hcomm, hΦp, hweq, hfin⟩ := h ℝ (AddCircle (1:ℝ)) (↑)
    ⟨cov.continuous, fun k H f hH => ⟨_, cov.liftHomotopy_lifts H f hH, cov.liftHomotopy_zero H f hH⟩⟩
  have hne : ∃ N, Nonempty (En N) := by
    obtain ⟨c, -⟩ := hweq.1.2 (Quotient.mk _ (0:ℝ))
    refine Quotient.inductionOn c (fun w => ?_)
    exact Quot.ind (β := fun _ => ∃ N, Nonempty (En N)) (fun a => ⟨a.1, ⟨a.2.1⟩⟩) w
  obtain ⟨N, ⟨x⟩⟩ := hne
  let F : C(En N, ℝ) := ⟨fun y => Φ (Quot.mk _ ⟨N, y, 0⟩),
    Φ.continuous.comp (continuous_quot_mk.comp
      (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const)))⟩
  have hFp : ∀ y, ((F y : ℝ) : AddCircle (1:ℝ)) = q N y := fun y => hΦp N y 0
  have lift : ∀ (γ : C(I, AddCircle (1:ℝ))) (y : En N), γ 0 = q N y →
      ∃ Γ : C(I, En N), (∀ t, q N (Γ t) = γ t) ∧ Γ 0 = y := by
    intro γ y hγ
    obtain ⟨H', h1, h2⟩ := (hq N).2 0 (γ.comp ContinuousMap.fst) (ContinuousMap.const _ y)
      (fun z => by simp [hγ])
    refine ⟨H'.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I (fun i => i.elim0))),
      fun t => ?_, ?_⟩
    · simpa using congrFun h1 (t, fun i => i.elim0)
    · simpa using h2 (fun i => i.elim0)
  have hy : ∀ k : ℤ, ∃ y : En N, q N y = 0 ∧ F y = k := by
    intro k
    set r := F x with hr
    let γ : C(I, AddCircle (1:ℝ)) := ⟨fun t => ((r + (t : ℝ) * (k - r) : ℝ) : AddCircle (1:ℝ)),
      continuous_quot_mk.comp (show Continuous (fun t : I => r + (t : ℝ) * (k - r)) by fun_prop)⟩
    obtain ⟨Γ, hΓ, hΓ0⟩ := lift γ x (by simp [γ, ← hFp, hr])
    refine ⟨Γ 1, ?_, ?_⟩
    · rw [hΓ]
      show ((r + ((1 : I) : ℝ) * (k - r) : ℝ) : AddCircle (1:ℝ)) = 0
      simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨k, by simp⟩
    · let δ : C(I, ℝ) := ⟨fun t => F (Γ t) - (t : ℝ) * (k - r), by fun_prop⟩
      have := int_const δ fun t => by
        obtain ⟨m, hm⟩ := circ_eq ((hFp (Γ t)).trans (hΓ t)).symm
        exact ⟨m, by simp only [δ, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul, sub_zero, hΓ0]; linarith [hr]⟩
      simp only [δ, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul, sub_zero, hΓ0,
        Set.Icc.coe_one, one_mul] at this
      linarith
  choose y hyq hyF using hy
  let Fib := {z : En N // q N z = 0}
  have hinj : Function.Injective fun k : ℤ => (Quotient.mk _ ⟨y k, hyq k⟩ : ZerothHomotopy Fib) := by
    intro a b hab
    obtain ⟨δ⟩ : Joined (⟨y a, hyq a⟩ : Fib) ⟨y b, hyq b⟩ := Quotient.exact hab
    let ε : C(I, ℝ) := ⟨fun t => F (δ t).1, by fun_prop⟩
    have := int_const ε fun t => circ_eq (by simp only [ε, ContinuousMap.coe_mk, hFp, (δ 0).2, (δ t).2])
    simp only [ε, ContinuousMap.coe_mk, Path.source, Path.target, hyF] at this
    exact_mod_cast this.symm
  have : Infinite (ZerothHomotopy Fib) := Infinite.of_injective _ hinj
  obtain ⟨K, tK, cw, hK, hW⟩ := hfin N 0
  have := (ft hW).2 (fp hK)
  exact not_finite (ZerothHomotopy Fib)
