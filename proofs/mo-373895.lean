import OMAStatements.S_mo_373895

namespace OMA.X_mo_373895

open OMA.S_mo_373895 Set Function

theorem vertex_antitone : Antitone vertex := by
  intro a b hab
  change 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)

theorem p_le (x : X) : p ≤ x := x.property.1

theorem vertex_pos (n : ℕ) : p < vertex n := by
  change 0 < (1 : ℝ) / ((n : ℝ) + 1)
  positivity

theorem exists_vertex_lt {x : X} (hx : p < x) : ∃ n, vertex n < x := by
  have hx' : 0 < x.val := hx
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / x.val)
  refine ⟨n, ?_⟩
  change (1 : ℝ) / ((n : ℝ) + 1) < x.val
  apply (div_lt_iff₀ (by positivity)).mpr
  have h := (div_lt_iff₀ hx').mp hn
  nlinarith

theorem q_fixed {n : ℕ} {x : X} (hx : vertex n ≤ x) : q n x = x :=
  max_eq_right hx

theorem q_collapse {n : ℕ} {x : X} (hx : x ≤ vertex n) : q n x = vertex n :=
  max_eq_left hx

theorem q_absorb {n m : ℕ} (h : n ≤ m) (x : X) : q n (q m x) = q n x := by
  unfold q
  rw [← max_assoc, max_eq_left (vertex_antitone h)]

theorem q_eq (n : ℕ) (x y : X) :
    q n x = q n y ↔ x = y ∨ (x ∈ K n ∧ y ∈ K n) := by
  constructor
  · intro h
    by_cases hx : x ≤ vertex n
    · right
      refine ⟨hx, ?_⟩
      rw [q_collapse hx] at h
      exact (le_max_right (vertex n) y).trans h.ge
    · left
      rw [q_fixed (le_of_not_ge hx)] at h
      have hy : vertex n ≤ y := by
        by_contra! hy
        rw [q_collapse hy.le] at h
        exact hx h.le
      rw [q_fixed hy] at h
      exact h
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact (q_collapse hx).trans (q_collapse hy).symm

noncomputable def toLimit (x : X) : Limit :=
  ⟨fun n => ⟨q n x, ⟨x, rfl⟩⟩, fun n => q_absorb (Nat.le_succ n) x⟩

theorem stage_bound {n : ℕ} (z : Stage n) : vertex n ≤ z.val := by
  obtain ⟨x, hx⟩ := z.property
  rw [← hx]
  exact le_max_left (vertex n) x

theorem compatible (z : Limit) {n m : ℕ} (hnm : n ≤ m) :
    q n (z.val m).val = (z.val n).val := by
  induction m, hnm using Nat.le_induction with
  | base => exact q_fixed (stage_bound (z.val n))
  | succ m hm ih =>
    rw [← q_absorb hm, z.property m]
    exact ih

theorem toLimit_injective : Injective toLimit := by
  intro x y h
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨n, hn⟩ := exists_vertex_lt ((p_le x).trans_lt hxy)
    have hq : q n x = q n y := congrArg (fun z : Limit => (z.val n).val) h
    rw [q_fixed hn.le] at hq
    exact ((max_lt_iff.mpr ⟨hn, hxy⟩).ne hq).elim
  · rfl
  · obtain ⟨n, hn⟩ := exists_vertex_lt ((p_le y).trans_lt hyx)
    have hq : q n x = q n y := congrArg (fun z : Limit => (z.val n).val) h
    rw [q_fixed hn.le] at hq
    exact ((max_lt_iff.mpr ⟨hn, hyx⟩).ne hq.symm).elim

/-- A compatible family is determined by any coordinate strictly above its collapsed endpoint. -/
theorem toLimit_surjective : Surjective toLimit := by
  intro z
  by_cases h : ∃ n, vertex n < (z.val n).val
  · obtain ⟨n, hn⟩ := h
    refine ⟨(z.val n).val, ?_⟩
    apply Subtype.ext
    funext m
    apply Subtype.ext
    change q m (z.val n).val = (z.val m).val
    rcases le_total m n with hmn | hnm
    · exact compatible z hmn
    · have hm : q n (z.val m).val = (z.val n).val := compatible z hnm
      have hml : vertex n ≤ (z.val m).val := by
        by_contra! hlt
        rw [q_collapse hlt.le] at hm
        exact hn.ne hm
      rw [q_fixed hml] at hm
      rw [q_fixed ((vertex_antitone hnm).trans hn.le), hm]
  · refine ⟨p, ?_⟩
    apply Subtype.ext
    funext m
    apply Subtype.ext
    change q m p = (z.val m).val
    rw [q_collapse (p_le _)]
    exact (stage_bound _).antisymm (le_of_not_gt fun ht => h ⟨m, ht⟩)

theorem toLimit_continuous : Continuous toLimit := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  apply Continuous.subtype_mk
  exact continuous_const.max continuous_id

theorem limit_homeo : ∃ h : X ≃ₜ Limit, ∀ x n, ((h x).val n).val = q n x := by
  let e : X ≃ Limit := Equiv.ofBijective toLimit ⟨toLimit_injective, toLimit_surjective⟩
  have hc : Continuous e := toLimit_continuous
  exact ⟨hc.homeoOfEquivCompactToT2, fun _ _ => rfl⟩

theorem intersection : (⋂ n, K n) = {p} := by
  ext x
  constructor
  · intro hx
    apply mem_singleton_iff.mpr
    by_contra! hne
    obtain ⟨n, hn⟩ := exists_vertex_lt (lt_of_le_of_ne (p_le x) (Ne.symm hne))
    exact hn.not_ge (mem_iInter.mp hx n)
  · rintro rfl
    exact mem_iInter.mpr fun _ => p_le _

theorem vertex_coordinate_zero (n : ℕ) :
    (⟨vertex n, Or.inr ⟨n, rfl⟩⟩ : V) ≠ ⟨p, Or.inl rfl⟩ := by
  intro h
  exact (vertex_pos n).ne (congrArg Subtype.val h).symm

/-- The limiting vertex has zero coefficient in each finite edge boundary. -/
theorem boundary_obstruction : cycle ∉ Submodule.span ℤ (Set.range boundary) := by
  let pt : V := ⟨p, Or.inl rfl⟩
  let ev : (V →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lapply pt
  have hspan : Submodule.span ℤ (Set.range boundary) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change boundary n ∈ LinearMap.ker ev
    apply LinearMap.mem_ker.mpr
    change boundary n pt = 0
    simp [boundary, pt, vertex_coordinate_zero]
  intro h
  have hzero := LinearMap.mem_ker.mp (hspan h)
  change cycle pt = 0 at hzero
  simp [cycle, pt, vertex_coordinate_zero] at hzero

theorem cycle_zero : cycle.sum (fun _ a => a) = 0 := by
  simp [cycle, Finsupp.sum_sub_index]

theorem results :
    (∀ n, IsCompact (K n) ∧ IsConnected (K n) ∧ K (n+1) ⊆ K n) ∧
    (⋂ n, K n) = {p} ∧
    (∀ n x y, q n x = q n y ↔ x = y ∨ (x ∈ K n ∧ y ∈ K n)) ∧
    (∃ h : X ≃ₜ Limit, ∀ x n, ((h x).val n).val = q n x) ∧
    Joined p (vertex 0) ∧
    cycle.sum (fun _ a => a) = 0 ∧
    cycle ∉ Submodule.span ℤ (Set.range boundary) := by
  refine ⟨?_, intersection, q_eq, limit_homeo, ?_, cycle_zero, boundary_obstruction⟩
  · intro n
    refine ⟨isClosed_Iic.isCompact, isConnected_Iic, ?_⟩
    exact fun x hx => hx.trans (vertex_antitone (Nat.le_succ n))
  · refine ⟨⟨⟨id, continuous_id⟩, rfl, ?_⟩⟩
    apply Subtype.ext
    norm_num [vertex]

end OMA.X_mo_373895

theorem OMA.solution : type_of% @OMA.S_mo_373895.main := by
  exact OMA.X_mo_373895.results
