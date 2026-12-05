import OMAStatements.S_mo_119910
open scoped BigOperators
open OMA.S_mo_119910
namespace OMAAux_S_mo_119910

theorem main_aux :
    ∃ Γ Λ : AddSubgroup (AddCircle (1 : ℝ)),
      Dense (Γ : Set (AddCircle (1 : ℝ))) ∧ Dense (Λ : Set (AddCircle (1 : ℝ))) ∧
        Countable Γ ∧ Infinite Γ ∧ Countable Λ ∧ Infinite Λ ∧
        (∃ a, a ∈ Γ ∧ addOrderOf a = 0 ∧ Γ = AddSubgroup.zmultiples a) ∧
        (∀ a ∈ Λ, IsOfFinAddOrder a)  := by
  let φ : ℚ →+ AddCircle (1 : ℝ) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp (Rat.castHom ℝ).toAddMonoidHom
  set a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) with ha
  have hdense : Dense (AddSubgroup.zmultiples a : Set (AddCircle (1 : ℝ))) := by
    have h := (AddCircle.denseRange_zsmul_coe_iff (a := Real.sqrt 2) (p := 1)).mpr
      (by rw [div_one]; exact irrational_sqrt_two)
    exact h
  have hord : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro n hn h
    rw [ha, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨m, hm⟩ := h
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hm
    exact (irrational_sqrt_two.natCast_mul hn.ne').ne_int m hm.symm
  have hinf : Infinite (AddSubgroup.zmultiples a) := by
    have : Function.Injective (fun n : ℤ => (⟨n • a, AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples a) n⟩ : AddSubgroup.zmultiples a)) := by
      intro m n h
      have h' : m • a = n • a := congrArg Subtype.val h
      exact (injective_zsmul_iff_not_isOfFinAddOrder.mpr (addOrderOf_eq_zero_iff.mp hord)) h'
    exact Infinite.of_injective _ this
  have hq : Dense (φ.range : Set (AddCircle (1 : ℝ))) := by
    have h1 : DenseRange (fun q : ℚ => ((q : ℝ) : AddCircle (1 : ℝ))) :=
      (QuotientAddGroup.mk_surjective.denseRange).comp Rat.denseRange_cast (AddCircle.continuous_mk' 1)
    exact h1
  have hfin : ∀ b ∈ φ.range, IsOfFinAddOrder b := by
    rintro b ⟨q, rfl⟩
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [← map_nsmul]
    have : q.den • q = (q.num : ℚ) := by
      rw [nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
    rw [this]
    show (((q.num : ℚ) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨q.num, by simp⟩
  have hqinf : Infinite φ.range := by
    have key : ∀ n : ℕ, ((1 : ℝ) / (n + 2)) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
      intro n
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_one (by positivity)]
      linarith
    have : Function.Injective (fun n : ℕ => (⟨φ (1 / (n + 2)), ⟨_, rfl⟩⟩ : φ.range)) := by
      intro m n h
      have h' : φ (1 / (m + 2)) = φ (1 / (n + 2)) := congrArg Subtype.val h
      have h'' : ((((1 : ℝ) / (m + 2)) : ℝ) : AddCircle (1 : ℝ)) = ((((1 : ℝ) / (n + 2)) : ℝ) : AddCircle (1 : ℝ)) := by
        simpa [φ] using h'
      rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (key m) (key n)] at h''
      rw [one_div, one_div, inv_inj] at h''
      exact_mod_cast add_right_cancel h''
    exact Infinite.of_injective _ this
  refine ⟨AddSubgroup.zmultiples a, φ.range, hdense, hq, inferInstance, hinf, ?_, hqinf,
    ⟨a, AddSubgroup.mem_zmultiples a, hord, rfl⟩, hfin⟩
  exact (Set.countable_range φ).to_subtype
end OMAAux_S_mo_119910

theorem OMA.solution : type_of% @OMA.S_mo_119910.main := by exact @OMAAux_S_mo_119910.main_aux
