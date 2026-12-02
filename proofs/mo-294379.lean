import OMAStatements.S_mo_294379
import Mathlib

open OMA.S_mo_294379

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294379.main) := by
  intro hmain
  let I := Set.Icc (0 : ℝ) 1
  have husc : ∀ y : I, UpperSemicontinuous (fun _ : Unit => y) :=
    fun _ _ _ h => Filter.Eventually.of_forall fun _ => h
  let f0 : Space Unit := ⟨fun _ => ⟨0, by norm_num, by norm_num⟩, husc _⟩
  let g0 : Space Unit := ⟨fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, husc _⟩
  obtain ⟨h, hh⟩ := hmain Unit f0 g0
  let ev : Space Unit ≃ₜ I :=
    { toFun := fun p => p.1 ()
      invFun := fun y => ⟨fun _ => y, husc y⟩
      left_inv := fun p => Subtype.ext (funext fun u => by cases u; rfl)
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_apply ()).comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ => continuous_id) _ }
  let H : I ≃ₜ I := (ev.symm.trans h).trans ev
  let z0 : I := ⟨0, by norm_num, by norm_num⟩
  let z1 : I := ⟨1, by norm_num, by norm_num⟩
  let zh : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hH0 : H z0 = zh := by
    have hev : ev.symm z0 = f0 := Subtype.ext (funext fun u => by cases u; rfl)
    change ev (h (ev.symm z0)) = zh
    rw [hev, hh]
    rfl
  let S1 : Set I := ({z0} : Set I)ᶜ
  let S2 : Set I := ({zh} : Set I)ᶜ
  have hS1_conn : IsConnected S1 := by
    let φ : ℝ → I := fun x =>
      ⟨max 0 (min 1 x), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hφ_cont : Continuous φ :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    have himg : φ '' Set.Ioc (0 : ℝ) 1 = S1 := by
      ext y
      simp only [Set.mem_image, Set.mem_Ioc, S1, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩ heq
        have hval : max 0 (min 1 x) = 0 := congrArg Subtype.val heq
        have hmin : min 1 x = x := min_eq_right hx1
        have hmax : max 0 x = x := max_eq_right hx0.le
        rw [hmin, hmax] at hval
        linarith
      · intro hne
        refine ⟨y.1, ⟨?_, y.2.2⟩, ?_⟩
        · have hy0 : 0 ≤ y.1 := y.2.1
          rcases eq_or_lt_of_le hy0 with h0 | hpos
          · exfalso; exact hne (Subtype.ext h0.symm)
          · exact hpos
        · apply Subtype.ext
          change max 0 (min 1 y.1) = y.1
          rw [min_eq_right y.2.2, max_eq_right y.2.1]
    rw [← himg]
    exact (isConnected_Ioc (by norm_num : (0 : ℝ) < 1)).image φ hφ_cont.continuousOn
  have himgH : H '' S1 = S2 := by
    ext y
    simp only [Set.mem_image, S1, S2, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ heq
      rw [← hH0] at heq
      exact hx (H.injective heq)
    · intro hy
      refine ⟨H.symm y, fun h0 => hy ?_, H.apply_symm_apply y⟩
      calc y = H (H.symm y) := (H.apply_symm_apply y).symm
        _ = H z0 := by rw [h0]
        _ = zh := hH0
  have hS2_conn : IsConnected S2 := himgH ▸ hS1_conn.image H H.continuous.continuousOn
  let U : Set I := {y | (y : ℝ) < 1 / 2}
  let V : Set I := {y | (1 / 2 : ℝ) < (y : ℝ)}
  have hU_open : IsOpen U := isOpen_lt continuous_subtype_val continuous_const
  have hV_open : IsOpen V := isOpen_lt continuous_const continuous_subtype_val
  have hsub : S2 ⊆ U ∪ V := by
    intro y hy
    have hne : (y : ℝ) ≠ 1 / 2 := fun h => hy (Subtype.ext h)
    exact lt_or_gt_of_ne hne
  have hU_ne : (S2 ∩ U).Nonempty := ⟨z0, fun h => by
    have : (0 : ℝ) = 1 / 2 := congrArg Subtype.val h; norm_num at this, by norm_num [U, z0]⟩
  have hV_ne : (S2 ∩ V).Nonempty := ⟨z1, fun h => by
    have : (1 : ℝ) = 1 / 2 := congrArg Subtype.val h; norm_num at this, by norm_num [V, z1]⟩
  obtain ⟨y, _, hyU, hyV⟩ := hS2_conn.isPreconnected U V hU_open hV_open hsub hU_ne hV_ne
  exact not_lt_of_gt (show (y : ℝ) < 1 / 2 from hyU) (show (1 / 2 : ℝ) < (y : ℝ) from hyV)
