import OMAStatements.S_mo_244369

open Filter Finset
open scoped Topology

namespace OMA.S_mo_244369

lemma asymp (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ x : ℝ in atTop, x ≤ (2 : ℝ) ^ (x ^ β) := by
  have h := (isLittleO_log_rpow_atTop hβ).bound (c := Real.log 2) (Real.log_pos (by norm_num))
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx h1
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg h1),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  calc x = Real.exp (Real.log x) := (Real.exp_log hx0).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

lemma weight_single {n : ℕ} (i : Fin n) :
    weight (Pi.single i (1 : ZMod 2) : Word (ZMod 2) n) = 1 := by
  classical
  unfold weight support
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h, Pi.single_apply]

lemma weight_pos {n : ℕ} (w : Word (ZMod 2) n) (hw : w ≠ 0) : 1 ≤ weight w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  have hm : j ∈ support w := by unfold support; simpa using hj
  exact Finset.card_pos.mpr ⟨j, hm⟩

lemma weight_one {n : ℕ} (w : Word (ZMod 2) n) (hw : weight w = 1) :
    ∃ i, w = Pi.single i 1 := by
  classical
  unfold weight support at hw
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw
  refine ⟨i, ?_⟩
  funext j
  have hj := congrArg (j ∈ ·) hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
  by_cases h : j = i
  · subst h
    have : w j ≠ 0 := hj.mpr rfl
    simp only [Pi.single_eq_same]
    revert this
    generalize w j = a
    decide +revert
  · have : w j = 0 := by
      by_contra hc; exact h (hj.mp hc)
    simp [this, h]

lemma mult_le (n : ℕ) : multiplicity (⊤ : Code (ZMod 2) n) 1 ≤ n := by
  unfold multiplicity
  have hsub : {w : Word (ZMod 2) n | w ∈ (⊤ : Code (ZMod 2) n) ∧ weight w = 1} ⊆
      Set.range (fun i : Fin n => (Pi.single i (1 : ZMod 2) : Word (ZMod 2) n)) := by
    rintro w ⟨-, hw⟩
    obtain ⟨i, rfl⟩ := weight_one w hw
    exact ⟨i, rfl⟩
  calc _ ≤ (Set.range (fun i : Fin n => (Pi.single i (1 : ZMod 2) : Word (ZMod 2) n))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Set.univ : Set (Fin n)).ncard := by
        rw [← Set.image_univ]; exact Set.ncard_image_le (Set.toFinite _)
    _ = Nat.card (Fin n) := Set.ncard_univ _
    _ = n := Nat.card_fin n

lemma symm_eq (n : ℕ) : symmetries (⊤ : Code (ZMod 2) n) = n.factorial := by
  unfold symmetries
  have : {σ : Equiv.Perm (Fin n) | ∀ w : Word (ZMod 2) n,
      w ∈ (⊤ : Code (ZMod 2) n) ↔ w ∘ σ ∈ (⊤ : Code (ZMod 2) n)} = Set.univ := by
    ext σ; simp
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

end OMA.S_mo_244369

open OMA.S_mo_244369 in
theorem OMA.solution : type_of% @OMA.S_mo_244369.main := by
  intro α β hβ hβα hα1
  refine ⟨ZMod 2, inferInstance, inferInstance, fun t => t + 1, fun t => ⊤, fun _ => 1, ?_, ?_⟩
  · exact tendsto_add_atTop_nat 1
  refine ⟨1, 1, 1, 1, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  have hnat : Tendsto (fun t : ℕ => ((t + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hnat.eventually (asymp β hβ)] with t ht
  refine ⟨?_, ⟨⟨Pi.single 0 1, Submodule.mem_top, ?_, weight_single _⟩,
    fun w _ hw => weight_pos w hw⟩, ?_, ?_, ?_⟩
  · simp
  · exact fun h => by simpa using congrFun h 0
  · simp only [Nat.cast_one, one_mul]
    exact Real.one_le_rpow (by norm_cast; omega) (by linarith)
  · rw [one_mul]
    exact le_trans (by exact_mod_cast mult_le (t + 1)) ht
  · rw [symm_eq, one_mul]
    exact_mod_cast Nat.factorial_le (Nat.sub_le _ _)
