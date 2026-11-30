import OMAStatements.S_mo_211770

open scoped unitInterval

private structure FibrationTarget where
  val : ℤ

local instance : TopologicalSpace FibrationTarget := ⊤

local instance : AddAction ℤ FibrationTarget where
  vadd g x := ⟨g + x.val⟩
  zero_vadd x := by
    obtain ⟨n⟩ := x
    exact congrArg FibrationTarget.mk (zero_add n)
  add_vadd g k x := by
    obtain ⟨n⟩ := x
    exact congrArg FibrationTarget.mk (add_assoc g k n)

local instance : ContinuousVAdd ℤ FibrationTarget := ⟨continuous_top⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211770.main) := by
  classical
  intro h
  -- The acting group is discrete and the target copy of ℤ is indiscrete.
  let x₀ : FibrationTarget := ⟨0⟩
  let a : C(Unit, ℤ) := ContinuousMap.const _ 0
  let H : C(Unit × I, FibrationTarget) :=
    ⟨fun y => ⟨if y.2 = 0 then 0 else 1⟩, continuous_top⟩
  have htrans (x y : FibrationTarget) : ∃ g : ℤ, g +ᵥ x = y := by
    obtain ⟨x⟩ := x
    obtain ⟨y⟩ := y
    exact ⟨y - x, congrArg FibrationTarget.mk (sub_add_cancel y x)⟩
  have heff (g k : ℤ) (hk : ∀ x : FibrationTarget, g +ᵥ x = k +ᵥ x) : g = k := by
    have he := congrArg FibrationTarget.val (hk x₀)
    change g + 0 = k + 0 at he
    simpa only [add_zero] using he
  have h0 (y : Unit) : a y +ᵥ x₀ = H (y, 0) := by
    change FibrationTarget.mk (0 + 0) = ⟨if (0 : I) = 0 then 0 else 1⟩
    simp
  obtain ⟨L, _, hL⟩ := h ℤ FibrationTarget htrans heff x₀ Unit a H h0
  have hpath : Continuous (fun t : I => L ((), t)) :=
    L.continuous.comp (continuous_const.prodMk continuous_id)
  -- A continuous path in discrete ℤ has equal endpoints.
  have hc : L ((), (0 : I)) = L ((), (1 : I)) :=
    PreconnectedSpace.constant (inferInstance : PreconnectedSpace I) hpath
  have he := (hL () 0).symm.trans ((congrArg (fun z : ℤ => z +ᵥ x₀) hc).trans (hL () 1))
  have hv := congrArg FibrationTarget.val he
  change (if (0 : I) = 0 then (0 : ℤ) else 1) = (if (1 : I) = 0 then 0 else 1) at hv
  simp at hv
