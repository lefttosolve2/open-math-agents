import OMAStatements.S_mo_116789
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_116789.main := by
  intro n hn
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro s hs
    let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
    obtain ⟨t', ht', hc, hd⟩ :=
      Int.erdos_ginzburg_ziv_multiset (n := n) (s.map e) (by simp [hs])
    refine ⟨t'.map e.symm, ?_, by simp [hc], ?_⟩
    · have := Multiset.map_le_map (f := e.symm) ht'
      simpa [Multiset.map_map] using this
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have key : ∀ u : Multiset ℤ, (u.map e.symm).sum 0 = u.sum := by
        intro u
        induction u using Multiset.induction_on with
        | empty => simp
        | cons a u ih => rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.sum_cons]; rfl
      rw [key]; exact hd
  · rintro m ⟨hm, hF⟩
    by_contra hlt
    push Not at hlt
    set a := min m (n - 1) with ha
    set b := m - a with hb
    let z : Fin 1 → ℤ := fun _ => 0
    let o : Fin 1 → ℤ := fun _ => 1
    obtain ⟨t, hts, htc, hdiv⟩ :=
      hF (Multiset.replicate a z + Multiset.replicate b o) (by simp; omega)
    have hzo : z ≠ o := by
      intro h; have := congrFun h 0; simp [z, o] at this
    have hoz : o ≠ z := Ne.symm hzo
    have hmem : ∀ x ∈ t, x = z ∨ x = o := by
      intro x hx
      have := Multiset.mem_of_le hts hx
      simp only [Multiset.mem_add, Multiset.mem_replicate] at this
      tauto
    have hdecomp : t = Multiset.replicate (t.count z) z + Multiset.replicate (t.count o) o := by
      ext x
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases hx : x ∈ t
      · rcases hmem x hx with rfl | rfl
        · simp [hoz]
        · simp [hzo]
      · rw [Multiset.count_eq_zero.mpr hx]
        split_ifs with h1 h2 <;> subst_vars <;> simp_all
    have hcz : t.count z ≤ a := by
      have := Multiset.count_le_of_le z hts
      simpa [Multiset.count_replicate, hzo, hoz] using this
    have hco : t.count o ≤ b := by
      have := Multiset.count_le_of_le o hts
      simpa [Multiset.count_replicate, hzo, hoz] using this
    have hcard : t.count z + t.count o = n := by
      have := congrArg Multiset.card hdecomp
      simp at this; omega
    have hsum : t.sum 0 = (t.count o : ℤ) := by
      have e1 : t.sum 0 = (Multiset.replicate (t.count z) z +
          Multiset.replicate (t.count o) o).sum 0 := by rw [← hdecomp]
      rw [e1, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate]
      simp [z, o]
    have := hdiv 0
    rw [hsum] at this
    have h1 : 1 ≤ t.count o := by omega
    have h2 : t.count o < n := by omega
    have := Int.le_of_dvd (by omega) this
    omega
