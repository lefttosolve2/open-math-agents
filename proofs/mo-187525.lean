import OMAStatements.S_mo_187525

namespace OMA.S_mo_187525

private lemma mono_one {n : ℕ} {A : Matrix (Fin n) (Fin n) Bool}
    (h : HasMonochromaticPartition A 1) : ∃ v, ∀ i j, A i j = v := by
  obtain ⟨rows, cols, color, hne, hpart, hcol⟩ := h
  refine ⟨color 0, fun i j => ?_⟩
  obtain ⟨r, hr, -⟩ := hpart i j
  have hr0 : r = 0 := Subsingleton.elim r 0
  rw [hr0] at hr
  exact hcol 0 i j hr.1 hr.2

private lemma occurs_const {m n : ℕ} {B : Matrix (Fin m) (Fin m) Bool}
    {A : Matrix (Fin n) (Fin n) Bool} {v : Bool}
    (hA : ∀ i j, A i j = v) (h : Occurs B A) : ∀ i j, B i j = v := by
  obtain ⟨rows, cols, -, -, hB⟩ := h
  intro i j
  rw [← hB i j]
  exact hA _ _

private lemma const_part (v : Bool) :
    HasMonochromaticPartition (fun (_ _ : Fin 2) => v) 1 := by
  refine ⟨fun _ => Finset.univ, fun _ => Finset.univ, fun _ => v, ?_, ?_, ?_⟩
  · intro r
    exact ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
  · intro i j
    refine ⟨0, ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    intro r _
    exact Subsingleton.elim r 0
  · intro r i j _ _
    rfl

end OMA.S_mo_187525

theorem OMA.solution : type_of% @OMA.S_mo_187525.main := by
  intro h
  obtain ⟨c, d, -, -, hhost⟩ := h 1 (by norm_num)
  have h2 : 0 < 2 := by norm_num
  obtain ⟨A, k, hk, hpart, hocc⟩ := hhost 2 h2
  have hk1 : k = 1 := by
    have hk' : (k : ℝ) = 1 := by
      rw [hk]
      simp
    exact_mod_cast hk'
  rw [hk1] at hpart
  obtain ⟨v, hv⟩ := OMA.S_mo_187525.mono_one hpart
  have hv_true : true = v :=
    OMA.S_mo_187525.occurs_const hv
      (hocc (fun _ _ => true) (OMA.S_mo_187525.const_part true)) 0 0
  have hv_false : false = v :=
    OMA.S_mo_187525.occurs_const hv
      (hocc (fun _ _ => false) (OMA.S_mo_187525.const_part false)) 0 0
  exact absurd (hv_true.trans hv_false.symm) (by decide)
