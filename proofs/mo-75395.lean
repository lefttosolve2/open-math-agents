import OMAStatements.S_mo_75395

-- Problem: Upper bound on the number of shortest vectors in a lattice
-- Upstream: formal-conjectures statements/mo-75395.lean:0 (declaration OMA.S_mo_75395.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

-- Two minimal vectors that agree modulo 2L are equal up to sign.
theorem OMA.aux_key {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (b : Module.Basis (Fin n) ℤ L) (x y : L)
    (hx0 : x ≠ 0) (hx : ∀ z : L, z ≠ 0 → ‖(x : E)‖ ≤ ‖(z : E)‖)
    (hy0 : y ≠ 0) (hy : ∀ z : L, z ≠ 0 → ‖(y : E)‖ ≤ ‖(z : E)‖)
    (h : ∀ i, ((b.equivFun x i : ℤ) : ZMod 2) = ((b.equivFun y i : ℤ) : ZMod 2)) :
    x = y ∨ x = -y := by
  have hc : ∀ i, ∃ c : ℤ, b.equivFun x i - b.equivFun y i = 2 * c := by
    intro i
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (h i)
    obtain ⟨d, hd⟩ := h2
    refine ⟨-d, ?_⟩
    push_cast at hd
    linarith
  choose c hc using hc
  obtain ⟨z, hzc⟩ : ∃ z : L, b.equivFun z = c := ⟨b.equivFun.symm c, b.equivFun.apply_symm_apply c⟩
  have hz : x - y = z + z := by
    apply b.equivFun.injective
    ext i
    have := hc i
    simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, hzc]
    linarith
  have hx' : x = z + (z + y) := by
    rw [← add_assoc, ← hz]; abel
  by_cases hz0 : z = 0
  · left
    rw [hx', hz0]; simp
  by_cases hw0 : z + y = 0
  · right
    rw [hx', hw0, add_zero]
    exact eq_neg_of_add_eq_zero_left hw0
  exfalso
  have h1 := hx z hz0
  have h2 := hx (z + y) hw0
  have hxy : ‖(x : E)‖ = ‖(y : E)‖ := le_antisymm (hx y hy0) (hy x hx0)
  have hxpos : 0 < ‖(x : E)‖ := by
    rw [norm_pos_iff]
    simpa using hx0
  have par := parallelogram_law_with_norm ℝ ((z + y : L) : E) (z : E)
  have e1 : ((z + y : L) : E) + (z : E) = (x : E) := by
    have := congrArg (fun t : L => (t : E)) hx'
    simp only [Submodule.coe_add] at this ⊢
    rw [this]; abel
  have e2 : ((z + y : L) : E) - (z : E) = (y : E) := by
    simp only [Submodule.coe_add]; abel
  rw [e1, e2] at par
  nlinarith [mul_self_le_mul_self hxpos.le h1, mul_self_le_mul_self hxpos.le h2,
    mul_pos hxpos hxpos]

-- A minimal vector is not in 2L.
theorem OMA.aux_ne {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (b : Module.Basis (Fin n) ℤ L) (x : L)
    (hx0 : x ≠ 0) (hx : ∀ z : L, z ≠ 0 → ‖(x : E)‖ ≤ ‖(z : E)‖)
    (h : ∀ i, ((b.equivFun x i : ℤ) : ZMod 2) = 0) : False := by
  have hc : ∀ i, ∃ c : ℤ, b.equivFun x i = 2 * c := by
    intro i
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (h i)
    obtain ⟨d, hd⟩ := h2
    exact ⟨d, by push_cast at hd; linarith⟩
  choose c hc using hc
  obtain ⟨z, hzc⟩ : ∃ z : L, b.equivFun z = c := ⟨b.equivFun.symm c, b.equivFun.apply_symm_apply c⟩
  have hz : x = z + z := by
    apply b.equivFun.injective
    ext i
    have := hc i
    simp only [map_add, Pi.add_apply, hzc]
    linarith
  have hz0 : z ≠ 0 := by
    intro h0
    apply hx0
    rw [hz, h0]; simp
  have h1 := hx z hz0
  have hzpos : 0 < ‖(z : E)‖ := by
    rw [norm_pos_iff]
    simpa using hz0
  have e : ‖(x : E)‖ = 2 * ‖(z : E)‖ := by
    rw [hz, Submodule.coe_add, ← two_smul ℝ (z : E), norm_smul]
    simp
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  intro n E _ _ L b S
  classical
  let f : S → (Fin n → ZMod 2) := fun x i => ((b.equivFun x.1 i : ℤ) : ZMod 2)
  have hf0 : ∀ x : S, f x ≠ 0 := by
    intro x hfx
    exact OMA.aux_ne L b x.1 x.2.1 x.2.2 (fun i => congrFun hfx i)
  have hf : ∀ x y : S, f x = f y → x.1 = y.1 ∨ x.1 = -y.1 := by
    intro x y hxy
    exact OMA.aux_key L b x.1 y.1 x.2.1 x.2.2 y.2.1 y.2.2 (fun i => congrFun hxy i)
  let rep : S → S := fun x => Set.rangeSplitting f ⟨f x, Set.mem_range_self x⟩
  have hrep : ∀ x, f (rep x) = f x := fun x =>
    Set.apply_rangeSplitting f ⟨f x, Set.mem_range_self x⟩
  have hrep2 : ∀ x y, f x = f y → rep x = rep y := by
    intro x y hxy
    exact congrArg (Set.rangeSplitting f) (Subtype.ext hxy)
  let g : S → {v : Fin n → ZMod 2 // v ≠ 0} × Bool :=
    fun x => (⟨f x, hf0 x⟩, decide (x = rep x))
  have hg : Function.Injective g := by
    intro x y hxy
    have h1 : f x = f y := congrArg (fun p => (p.1 : Fin n → ZMod 2)) hxy
    have h2 : decide (x = rep x) = decide (y = rep y) := congrArg (fun p => p.2) hxy
    have h3 : (x = rep x) ↔ (y = rep y) := by simpa using h2
    have hr := hrep2 x y h1
    by_cases hxr : x = rep x
    · have hyr := h3.1 hxr
      rw [hxr, hyr, hr]
    · have hyr : ¬ y = rep y := fun hh => hxr (h3.2 hh)
      have hxc := (hf x (rep x) (hrep x).symm).resolve_left (fun hh => hxr (Subtype.ext hh))
      have hyc := (hf y (rep y) (hrep y).symm).resolve_left (fun hh => hyr (Subtype.ext hh))
      apply Subtype.ext
      rw [hxc, hyc, hr]
  have hcard : Nat.card ({v : Fin n → ZMod 2 // v ≠ 0} × Bool) = 2 * (2 ^ n - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [mul_comm]
  refine ⟨Finite.of_injective g hg, ?_⟩
  rw [← hcard]
  exact Nat.card_le_card_of_injective g hg
