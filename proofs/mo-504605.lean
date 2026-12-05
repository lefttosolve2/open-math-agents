import OMAStatements.S_mo_504605
import Mathlib

open OMA.S_mo_504605

private def line (a b t : I) : I :=
  ⟨(1 - t.val) * a.val + t.val * b.val, by
    simp only [Set.mem_Icc]
    constructor <;> nlinarith [a.2.1, a.2.2, b.2.1, b.2.2, t.2.1, t.2.2]⟩

private theorem line_cont (a b : I) : Continuous (line a b) := by
  unfold line
  apply Continuous.subtype_mk
  fun_prop

private theorem line_mono {a b : I} (h : a ≤ b) : Monotone (line a b) := by
  intro s t hst
  change (1 - s.val) * a.val + s.val * b.val ≤ (1 - t.val) * a.val + t.val * b.val
  change a.val ≤ b.val at h
  change s.val ≤ t.val at hst
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h)]

private theorem line_zero (a b : I) : line a b endpoint0 = a := Subtype.ext (by simp [line, endpoint0])

private theorem line_one (a b : I) : line a b endpoint1 = b := Subtype.ext (by simp [line, endpoint1])

private theorem reaches_iff (a b : Square) : Reaches a b ↔ a ≤ b := by
  constructor
  · rintro ⟨γ, ⟨_, hm⟩, rfl, rfl⟩
    exact hm (show (0 : ℝ) ≤ 1 by norm_num)
  · intro h
    refine ⟨fun t => (line a.1 b.1 t, line a.2 b.2 t), ⟨(line_cont _ _).prodMk (line_cont _ _), ?_⟩, ?_, ?_⟩
    · intro s t hst
      exact ⟨line_mono h.1 hst, line_mono h.2 hst⟩
    · simp [line_zero]
    · simp [line_one]

private theorem pres_mono {g : Square → Square}
    (hg : ∀ γ : I → Square, Directed γ → Directed (g ∘ γ)) : Monotone g := by
  intro a b hab
  obtain ⟨γ, hd, h0, h1⟩ := (reaches_iff a b).mpr hab
  exact (reaches_iff (g a) (g b)).mp ⟨g ∘ γ, hg γ hd, congrArg g h0, congrArg g h1⟩

theorem OMA.solution : type_of% @OMA.S_mo_504605.main := by
  refine ⟨reaches_iff, ?_⟩
  let p : Square := (⟨1 / 4, by norm_num⟩, OMA.S_mo_504605.midpoint)
  have hp : p ≠ OMA.S_mo_504605.center := by
    intro h
    have h' := congrArg (fun z : Square => z.1.val) h
    change (1 / 4 : ℝ) = 1 / 2 at h'
    norm_num at h'
  refine ⟨p, ?_, hp, ?_⟩
  · norm_num [OMA.S_mo_504605.interior, OMA.S_mo_504605.midpoint, p]
  · rintro ⟨f, hf, hg, hfix, hfp⟩
    let e : Square ≃o Square :=
      { toEquiv := f.toEquiv
        map_rel_iff' := by
          intro a b
          change f a ≤ f b ↔ a ≤ b
          constructor
          · intro h
            simpa using (pres_mono hg h)
          · intro h
            exact pres_mono hf h }
    let q : Square := (p.1, endpoint0)
    let r : Square := (endpoint0, p.2)
    have hq : e q = q := hfix q (Or.inr (Or.inr (Or.inl rfl)))
    have hr : e r = r := hfix r (Or.inl rfl)
    have hpjoin : q ⊔ r = p :=
      Prod.ext (sup_eq_left.mpr p.1.property.1) (sup_eq_right.mpr p.2.property.1)
    have he : e p = p := by
      calc
        e p = e (q ⊔ r) := congrArg e hpjoin.symm
        _ = e q ⊔ e r := e.map_sup q r
        _ = p := by rw [hq, hr, hpjoin]
    exact hp (he.symm.trans hfp)
