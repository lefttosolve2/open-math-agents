import OMAStatements.S_mo_211770

open scoped unitInterval

private structure DiscR where
  val : ℝ

private instance : AddGroup DiscR where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  add_assoc a b c := congrArg DiscR.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg DiscR.mk (zero_add a.val)
  add_zero a := congrArg DiscR.mk (add_zero a.val)
  neg_add_cancel a := congrArg DiscR.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg DiscR.mk (sub_eq_add_neg a.val b.val)
  nsmul n a := ⟨(n : ℝ) * a.val⟩
  nsmul_zero a := congrArg DiscR.mk (by simp)
  nsmul_succ n a := congrArg DiscR.mk (show ((n + 1 : ℕ) : ℝ) * a.val = (n : ℝ) * a.val + a.val by
    push_cast; ring)
  zsmul n a := ⟨(n : ℝ) * a.val⟩
  zsmul_zero' a := congrArg DiscR.mk (by simp)
  zsmul_succ' n a := congrArg DiscR.mk
    (show ((Int.ofNat n.succ : ℤ) : ℝ) * a.val = ((Int.ofNat n : ℤ) : ℝ) * a.val + a.val by
      simp; ring)
  zsmul_neg' n a := congrArg DiscR.mk
    (show ((Int.negSucc n : ℤ) : ℝ) * a.val = -(((Int.ofNat n.succ : ℤ) : ℝ) * a.val) by
      simp; ring)

private instance : TopologicalSpace DiscR := ⊥

private instance : DiscreteTopology DiscR := ⟨rfl⟩

private instance : ContinuousAdd DiscR := ⟨continuous_of_discreteTopology⟩

private instance : ContinuousNeg DiscR := ⟨continuous_of_discreteTopology⟩

private instance : IsTopologicalAddGroup DiscR := {}

private instance : AddAction DiscR ℝ where
  vadd g x := g.val + x
  zero_vadd := zero_add
  add_vadd g h x := add_assoc g.val h.val x

private instance : ContinuousVAdd DiscR ℝ :=
  ⟨continuous_prod_of_discrete_left.mpr fun g =>
    show Continuous (fun x : ℝ => g.val + x) from continuous_const.add continuous_id⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211770.main) := by
  intro hmain
  have htrans : ∀ x y : ℝ, ∃ g : DiscR, g +ᵥ x = y := fun x y => ⟨⟨y - x⟩, sub_add_cancel y x⟩
  have hfaith : ∀ g h : DiscR, (∀ x : ℝ, g +ᵥ x = h +ᵥ x) → g = h := by
    intro ⟨a⟩ ⟨b⟩ hab
    have h0 := hab 0
    change a + 0 = b + 0 at h0
    exact congrArg DiscR.mk (by linarith)
  let a : C(Unit, DiscR) := ContinuousMap.const Unit (0 : DiscR)
  let H : C(Unit × I, ℝ) := ⟨fun p => (p.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  obtain ⟨L, _, hL⟩ := hmain DiscR ℝ htrans hfaith 0 Unit a H (fun _ => by
    change (0 : ℝ) + 0 = (0 : ℝ)
    ring)
  have hconst : L ((), (0 : I)) = L ((), (1 : I)) :=
    PreconnectedSpace.constant inferInstance (L.continuous.comp (Continuous.prodMk_right ()))
  have h0 := hL () 0
  have h1 := hL () 1
  change (L ((), (0 : I))).val + 0 = (0 : ℝ) at h0
  change (L ((), (1 : I))).val + 0 = (1 : ℝ) at h1
  rw [hconst] at h0
  linarith
