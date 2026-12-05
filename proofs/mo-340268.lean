import OMAStatements.S_mo_340268
open OMA.S_mo_340268
namespace OMAAux_S_mo_340268

theorem main_aux : ∀ m : ℕ, ∃ f g : B m → C m,
    Continuous f ∧ Function.Injective f ∧ Continuous g ∧ Function.Injective g ∧
    (∀ x, q m x.val = 1 → f x = g x) ∧
    ¬ ∃ H : ℝ → B m → C m, Continuous (Function.uncurry H) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (H t)) ∧
      (∀ x, H 0 x = f x) ∧ Set.range (H 1) = Set.range g ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, q m x.val = 1 → H t x = f x)  := by
  intro m
  have hq : Continuous (q m) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  have hs : Continuous (fun x : B m => Real.sqrt (1 - q m x.val)) :=
    (continuous_const.sub (hq.comp continuous_subtype_val)).sqrt
  have mem : ∀ (x : B m) (e : ℝ), e ^ 2 = 1 →
      q m x.val + (e * Real.sqrt (1 - q m x.val)) ^ 2 = 1 := by
    intro x e he
    rw [mul_pow, he, one_mul, Real.sq_sqrt (sub_nonneg.mpr x.2)]
    ring
  let f : B m → C m := fun x => ⟨(x.val, 1 * Real.sqrt (1 - q m x.val)), mem x 1 (one_pow _)⟩
  let g : B m → C m := fun x => ⟨(x.val, (-1) * Real.sqrt (1 - q m x.val)), mem x (-1) (by norm_num)⟩
  have fc : Continuous f :=
    (continuous_subtype_val.prodMk (continuous_const.mul hs)).subtype_mk _
  have gc : Continuous g :=
    (continuous_subtype_val.prodMk (continuous_const.mul hs)).subtype_mk _
  have fi : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun z : C m => z.val.1) h)
  have gi : Function.Injective g := fun a b h =>
    Subtype.ext (congrArg (fun z : C m => z.val.1) h)
  have bd : ∀ x : B m, q m x.val = 1 → f x = g x := by
    intro x hx
    apply Subtype.ext
    show (x.val, 1 * Real.sqrt (1 - q m x.val)) = (x.val, (-1) * Real.sqrt (1 - q m x.val))
    rw [hx]
    simp
  refine ⟨f, g, fc, fi, gc, gi, bd, ?_⟩
  rintro ⟨H, Hc, Hi, H0, H1, Hb⟩
  have q0 : q m 0 = 0 := by simp [q]
  let o : B m := ⟨0, by rw [q0]; exact zero_le_one⟩
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (H t o).val.2 ≠ 0 := by
    intro t ht h0
    have hy : q m (H t o).val.1 = 1 := by
      have := (H t o).2
      rw [h0] at this
      simpa using this
    let x' : B m := ⟨(H t o).val.1, hy.le⟩
    have e1 : H t x' = H t o := by
      rw [Hb t ht x' hy]
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · show 1 * Real.sqrt (1 - q m (H t o).val.1) = (H t o).val.2
        rw [hy, h0]; simp
    have e2 := congrArg (fun z : B m => z.val) (Hi t ht e1)
    have e3 : (H t o).val.1 = 0 := e2
    rw [e3, q0] at hy
    exact zero_ne_one hy
  have hc : Continuous (fun t => (H t o).val.2) := by
    have : Continuous (fun t => H t o) := Hc.comp (continuous_id.prodMk continuous_const)
    exact continuous_snd.comp (continuous_subtype_val.comp this)
  have v0 : (H 0 o).val.2 = 1 := by
    rw [H0]
    show 1 * Real.sqrt (1 - q m 0) = 1
    rw [q0]; simp
  have v1 : (H 1 o).val.2 ≤ 0 := by
    have : H 1 o ∈ Set.range g := H1 ▸ Set.mem_range_self o
    obtain ⟨z, hz⟩ := this
    rw [← hz]
    show (-1) * Real.sqrt (1 - q m z.val) ≤ 0
    have := Real.sqrt_nonneg (1 - q m z.val)
    linarith
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc ((H 1 o).val.2) ((H 0 o).val.2) from ⟨v1, by rw [v0]; exact zero_le_one⟩)
  exact hne t ht h
end OMAAux_S_mo_340268

theorem OMA.solution : type_of% @OMA.S_mo_340268.main := by exact @OMAAux_S_mo_340268.main_aux
