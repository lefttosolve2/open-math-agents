import OMAStatements.S_arxiv_2603_18808
import Mathlib

open OMA.S_arxiv_2603_18808

noncomputable def snA : Base → Form ℝ := fun _ => ![1, 0, 0, 0, 0, 1]
noncomputable def snB : Base → Form ℝ := fun x => ![Real.sin (x 0), 1, 0, 0, -1, 0]

lemma sn_root (x : Base) : root (snA x) (snB x) =
    ((-(Real.sin (x 0) : ℂ)) + Complex.I * Real.sqrt (4 - Real.sin (x 0) ^ 2)) / 2 := by
  simp [root, pf, snA, snB]

lemma sn_hasDeriv : HasDerivAt (fun t : ℝ =>
    ((-(Real.sin t : ℂ)) + Complex.I * Real.sqrt (4 - Real.sin t ^ 2)) / 2) (-1/2) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 4 - Real.sin t ^ 2) 0 0 := by
    have := ((Real.hasDerivAt_sin 0).pow 2).const_sub 4
    exact this.congr_deriv (by simp)
  have h2 := h1.sqrt (by simp)
  have h3 := (h2.ofReal_comp)
  have h4 := ((Real.hasDerivAt_sin 0).ofReal_comp).neg.add (h3.const_mul Complex.I)
  have h5 := h4.div_const 2
  exact h5.congr_deriv (by norm_num)

lemma sn_fat (x : Base) : fatAt (snA x) (snB x) := by
  intro h k hk
  simp only [pf, snA, snB]
  simp
  have hs := Real.neg_one_le_sin (x 0)
  have hs' := Real.sin_le_one (x 0)
  have hpos : 0 < h ^ 2 + k ^ 2 := by
    rcases hk with hk | hk
    · have := pow_pos (abs_pos.2 hk) 2; nlinarith [sq_abs h, sq_nonneg k]
    · have := pow_pos (abs_pos.2 hk) 2; nlinarith [sq_abs k, sq_nonneg h]
  intro heq
  nlinarith [sq_nonneg (h + k), sq_nonneg (h - k), mul_nonneg (sub_nonneg.2 hs') (sq_nonneg (h - k)),
    mul_nonneg (neg_le_iff_add_nonneg.1 hs) (sq_nonneg (h + k))]

lemma sn_closedA (x : Base) : closedAt snA x := by
  simp [closedAt, partialD, snA]

lemma sn_closedB (x : Base) : closedAt snB x := by
  simp [closedAt, partialD, snB]

lemma sn_notContact : ¬ contactAt snA snB 0 := by
  intro hc
  have e : (fun t : ℝ => root (snA (0 + t • Pi.single (0:Fin 4) 1)) (snB (0 + t • Pi.single (0:Fin 4) 1)))
      = fun t : ℝ => ((-(Real.sin t : ℂ)) + Complex.I * Real.sqrt (4 - Real.sin t ^ 2)) / 2 := by
    funext t; rw [sn_root]; simp
  have hd : deriv (fun t : ℝ => root (snA (0 + t • Pi.single (0:Fin 4) 1))
      (snB (0 + t • Pi.single (0:Fin 4) 1))) 0 = -1/2 := by
    rw [e]; exact sn_hasDeriv.deriv
  have h2 := hc.2.1
  simp only [partialD, hd] at h2
  simp [snA, snB] at h2
  have r := sn_root 0
  simp [snA, snB] at r
  rw [r] at h2
  have : Real.sqrt 4 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  simp [this] at h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2603_18808.main) := by
  intro h
  obtain ⟨V, -, hpV, -, hc⟩ := h Set.univ 0 snA snB isOpen_univ trivial
    (by unfold snA; fun_prop) (by unfold snB; exact ContDiff.contDiffOn (contDiff_pi.2 fun j => by fin_cases j <;> simp <;> fun_prop))
    (fun x _ => ⟨sn_closedA x, sn_closedB x, sn_fat x⟩)
  exact sn_notContact (hc 0 hpV)

