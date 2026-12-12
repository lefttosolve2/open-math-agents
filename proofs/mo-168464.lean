import OMAStatements.S_mo_168464

namespace OMA.Mo168464

noncomputable section

private abbrev V := ℕ →₀ ℚ
private abbrev End := Module.End ℚ V

private def basis : Module.Basis ℕ ℚ V := Finsupp.basisSingleOne

private theorem q0 : ¬ Module.Finite ℚ V := by
  intro h
  have : Finite ℕ := Module.Finite.finite_basis basis
  exact not_finite ℕ

private def q1 : TwoSidedIdeal End := by
  refine TwoSidedIdeal.mk' {f | Module.Finite ℚ (LinearMap.range f)} ?_ ?_ ?_ ?_ ?_
  · change Module.Finite ℚ (LinearMap.range (0 : End))
    rw [LinearMap.range_zero]
    infer_instance
  · intro f g hf hg
    have : Module.Finite ℚ (LinearMap.range f) := hf
    have : Module.Finite ℚ (LinearMap.range g) := hg
    exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le f g)
  · intro f hf
    change Module.Finite ℚ (LinearMap.range (-f))
    rwa [LinearMap.range_neg]
  · intro f g hg
    have : Module.Finite ℚ (LinearMap.range g) := hg
    change Module.Finite ℚ (LinearMap.range (f.comp g))
    rw [LinearMap.range_comp]
    infer_instance
  · intro f g hf
    have : Module.Finite ℚ (LinearMap.range f) := hf
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range g f)

private abbrev q2 := q1.ringCon.Quotient

private def q3 : End →+* q2 := q1.ringCon.mk'

private theorem q4 : Function.Surjective q3 :=
  q1.ringCon.mk'_surjective

private theorem q5 {f : End} :
    q3 f = 0 ↔ Module.Finite ℚ (LinearMap.range f) := by
  rw [← TwoSidedIdeal.mem_ker, q3, TwoSidedIdeal.ker_ringCon_mk', q1,
    TwoSidedIdeal.mem_mk']
  rfl

private instance : Nontrivial q2 := by
  apply nontrivial_of_ne (1 : q2) 0
  intro h
  have hf : Module.Finite ℚ (LinearMap.range (1 : End)) :=
    q5.mp (by simpa only [map_one] using h)
  rw [show (1 : End) = LinearMap.id from rfl, LinearMap.range_id] at hf
  exact q0 (.of_fg_top (Module.Finite.iff_fg.mp hf))

private theorem q6 (f : End)
    (hf : ¬ Module.Finite ℚ (LinearMap.range f)) : ∃ a b : End, a * f * b = 1 := by
  have hdim : Module.rank ℚ V ≤ Module.rank ℚ (LinearMap.range f) := by
    simpa only [V, rank_finsupp_self', Cardinal.mk_nat] using
      (le_of_not_gt (mt Module.rank_lt_aleph0_iff.mp hf) :
        Cardinal.aleph0 ≤ Module.rank ℚ (LinearMap.range f))
  obtain ⟨u, hu⟩ := rank_le_iff_exists_linearMap.mp hdim
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have hfg : f.comp g = (LinearMap.range f).subtype :=
    LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hg x)
  obtain ⟨a, ha⟩ := ((LinearMap.range f).subtype.comp u).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp hu))
  refine ⟨a, g.comp u, ?_⟩
  rw [mul_assoc]
  change a.comp (f.comp (g.comp u)) = LinearMap.id
  rwa [← LinearMap.comp_assoc u g f, hfg]

private instance : IsSimpleRing q2 := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨x, hx, hx0 : x ≠ 0⟩ :=
    SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  obtain ⟨f, rfl⟩ := q4 x
  obtain ⟨a, b, hab⟩ := q6 f (mt q5.mpr hx0)
  have h := I.mul_mem_right (q3 a * q3 f) (q3 b)
    (I.mul_mem_left (q3 a) (q3 f) hx)
  rwa [← map_mul, ← map_mul, hab, map_one] at h

private def q7 (i : ℕ) : End := basis.constr ℚ fun n => basis (Nat.pair i n)

private def q8 (i : ℕ) : End :=
  basis.constr ℚ fun n => if (Nat.unpair n).1 = i then basis (Nat.unpair n).2 else 0

private theorem q9 (i j : ℕ) (v : V) :
    q8 i (q7 j v) = if j = i then v else 0 := by
  have h : q8 i * q7 j = if j = i then 1 else 0 := by
    apply basis.ext
    intro n
    change q8 i (q7 j (basis n)) = _
    by_cases hji : j = i <;>
      simp [q8, q7, Nat.unpair_pair, hji]
  rw [← Module.End.mul_apply, h]
  by_cases hji : j = i <;> simp [hji]

private theorem qa (x : ℕ → q2) :
    ∃ r : q2, ∀ i, r * q3 (q7 i) = x i := by
  choose f hf using fun i => q4 (x i)
  let a : End := basis.constr ℚ fun n => f (Nat.unpair n).1 (basis (Nat.unpair n).2)
  refine ⟨q3 a, fun i => ?_⟩
  have h : a * q7 i = f i := by
    apply basis.ext
    intro n
    change a (q7 i (basis n)) = _
    simp [a, q7, Nat.unpair_pair]
  rw [← map_mul, h, hf]

private theorem qb (x : ℕ → q2) :
    ∃ r : q2, ∀ i, q3 (q8 i) * r = x i := by
  classical
  choose f hf using fun i => q4 (x i)

  let a : End := basis.constr ℚ fun n =>
    ∑ j ∈ Finset.range (n + 1), q7 j (f j (basis n))
  refine ⟨q3 a, fun i => ?_⟩
  rw [← map_mul, ← hf i, ← sub_eq_zero, ← map_sub, q5]
  let d : End := q8 i * a - f i
  have hd (n : ℕ) : d (basis n) = if n < i then -(f i (basis n)) else 0 := by
    change q8 i (a (basis n)) - f i (basis n) = _
    simp only [a, Module.Basis.constr_basis, map_sum, q9,
      Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
    by_cases hn : i ≤ n
    · simp [hn, Nat.not_lt_of_ge hn]
    · simp [hn, Nat.lt_of_not_ge hn]
  let s : Finset V := (Finset.range i).image fun n => -(f i (basis n))
  change Module.Finite ℚ (LinearMap.range d)
  rw [← basis.constr_self ℚ d, basis.constr_range]
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℚ (s : Set V))
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  change d (basis n) ∈ Submodule.span ℚ (s : Set V)
  rw [hd]
  split_ifs with hn
  · exact Submodule.subset_span (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
  · exact Submodule.zero_mem _

private theorem qc : Module.Finite q2 (ℕ → q2) := by
  apply Module.Finite.of_surjective
    (LinearMap.toSpanSingleton q2 _ (fun i : ℕ => q3 (q7 i)))
  intro x
  obtain ⟨r, hr⟩ := qa x
  exact ⟨r, funext hr⟩

private theorem qd : Module.Finite q2ᵐᵒᵖ (ℕ → q2) := by
  apply Module.Finite.of_surjective
    (LinearMap.toSpanSingleton q2ᵐᵒᵖ _ (fun i : ℕ => q3 (q8 i)))
  intro x
  obtain ⟨r, hr⟩ := qb x
  exact ⟨MulOpposite.op r, funext hr⟩

private def qe : Submodule q2 (ℕ → q2) where
  carrier := {x | (Function.support x).Finite}
  zero_mem' := by simp
  add_mem' {x y} hx hy :=
    (hx.union hy).subset (Function.support_add x y)
  smul_mem' r x hx := hx.subset (Function.support_const_smul_subset r x)

private theorem qf (T : Finset (ℕ → q2)) :
    S_mo_168464.bimodSpan (S := q2) T ≠ qe := by
  intro h
  have hT (x) (hx : x ∈ T) : x ∈ qe := by
    rw [← h]
    exact Submodule.mem_sInf.mpr fun _ hP => hP.1 hx
  obtain ⟨i, hi⟩ := (T.finite_toSet.biUnion fun x hx =>
    show (Function.support x).Finite from hT x hx).exists_notMem
  let P : Submodule q2 (ℕ → q2) := LinearMap.ker (LinearMap.proj i)
  have hle : S_mo_168464.bimodSpan (S := q2) T ≤ P := by
    refine sInf_le ⟨?_, ?_⟩
    · intro x hx
      change x i = 0
      by_contra hxi
      exact hi (Set.mem_iUnion₂.mpr ⟨x, hx, hxi⟩)
    · intro s x hx
      change x i = 0 at hx
      change x i * MulOpposite.unop s = 0
      rw [hx, zero_mul]
  have hz : (Pi.single i (1 : q2) : ℕ → q2) ∈ P := hle (by
    rw [h]
    exact (Set.finite_singleton i).subset Pi.support_single_subset)
  change (Pi.single i (1 : q2) : ℕ → q2) i = 0 at hz
  simp at hz

end
end OMA.Mo168464

open OMA.Mo168464 in
theorem OMA.solution : type_of% @OMA.S_mo_168464.main := by
  refine ⟨q2, q2, ℕ → q2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    qc, qd, qe, ?_, qf⟩
  intro s x hx
  exact (show (Function.support x).Finite from hx).subset (Function.support_const_smul_subset s x)
