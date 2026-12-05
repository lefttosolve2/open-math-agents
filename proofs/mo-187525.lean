import OMAStatements.S_mo_187525

open OMA.S_mo_187525

namespace OMA.P_mo_187525

theorem const_part (b : Bool) :
    HasMonochromaticPartition (fun (_ _ : Fin 1) => b) 1 :=
  ⟨fun _ => Finset.univ, fun _ => Finset.univ, fun _ => b,
    fun _ => ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩,
    fun _ _ => ⟨0, ⟨Finset.mem_univ _, Finset.mem_univ _⟩, fun r _ => Subsingleton.elim _ _⟩,
    fun _ _ _ _ _ => rfl⟩

theorem mono_const {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (h : HasMonochromaticPartition A 1) : ∀ i j i' j', A i j = A i' j' := by
  obtain ⟨rows, cols, color, -, hcov, hcol⟩ := h
  intro i j i' j'
  obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := hcov i j
  obtain ⟨r', ⟨hr1', hr2'⟩, -⟩ := hcov i' j'
  rw [hcol r i j hr1 hr2, hcol r' i' j' hr1' hr2', Subsingleton.elim r r']

end OMA.P_mo_187525

theorem OMA.solution : type_of% @OMA.S_mo_187525.main := by
  intro h
  obtain ⟨c, d, hc, hd, hm⟩ := h 1 Nat.one_pos
  obtain ⟨A, k, hk, hpart, huniv⟩ := hm 1 Nat.one_pos
  have hk1 : k = 1 := by
    have h1 : (k : ℝ) = 1 := by
      rw [hk]
      show ((1 : ℕ) : ℝ) ^ d = 1
      simp
    exact_mod_cast h1
  subst hk1
  obtain ⟨r1, c1, -, -, e1⟩ := huniv _ (OMA.P_mo_187525.const_part true)
  obtain ⟨r2, c2, -, -, e2⟩ := huniv _ (OMA.P_mo_187525.const_part false)
  have key := OMA.P_mo_187525.mono_const A hpart (r1 0) (c1 0) (r2 0) (c2 0)
  rw [e1 0 0, e2 0 0] at key
  exact absurd key (by simp)
