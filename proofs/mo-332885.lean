import OMAStatements.S_mo_332885

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  constructor
  · refine ⟨⟨1, 1⟩, rfl, ?_⟩
    norm_num [Zsqrtd.norm_def]
  · intro z hz
    have hn : z.re * z.re - 3 * z.im * z.im = -1 := by
      simpa [Zsqrtd.norm_def] using hz
    have hcast := congrArg (fun n : ℤ => (n : ZMod 3)) hn
    have hmod : (z.re : ZMod 3) * (z.re : ZMod 3) = -1 := by
      have h3 : (3 : ZMod 3) = 0 := by decide +kernel
      simpa [h3] using hcast
    let r : ZMod 3 := z.re
    have hr : r * r = -1 := hmod
    have hrv : (r.val : ZMod 3) = r := ZMod.natCast_zmod_val r
    rw [← hrv] at hr
    have hvlt : r.val < 3 := ZMod.val_lt r
    interval_cases r.val <;> revert hr <;> decide +kernel
