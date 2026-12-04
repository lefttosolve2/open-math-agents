import OMAStatements.S_mo_116789
import Mathlib

namespace OMA.P116789

def e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ

theorem sum_eval (t : Multiset (Fin 1 → ℤ)) (i : Fin 1) : t.sum i = (t.map e).sum := by
  have h := map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Fin 1 => ℤ) i) t
  simp only [Pi.evalAddMonoidHom_apply] at h
  rw [h]
  congr 1
  apply Multiset.map_congr rfl
  intro v _
  simp only [Pi.evalAddMonoidHom_apply, e, Equiv.funUnique_apply]
  rw [Subsingleton.elim i default]

end OMA.P116789

theorem OMA.solution : type_of% @OMA.S_mo_116789.main := by
  intro n hn
  constructor
  · refine ⟨by omega, ?_⟩
    intro s hs
    obtain ⟨t', ht's, ht'c, ht'd⟩ :=
      Int.erdos_ginzburg_ziv_multiset (n := n) (s.map OMA.P116789.e) (by rw [Multiset.card_map, hs])
    refine ⟨t'.map OMA.P116789.e.symm, ?_, by rw [Multiset.card_map, ht'c], ?_⟩
    · have := Multiset.map_le_map (f := OMA.P116789.e.symm) ht's
      rwa [Multiset.map_map, Equiv.symm_comp_self, Multiset.map_id] at this
    · intro i
      rw [OMA.P116789.sum_eval, Multiset.map_map, Equiv.self_comp_symm, Multiset.map_id]
      exact ht'd
  · rintro m ⟨hm0, hF⟩
    by_contra hlt
    push Not at hlt
    rcases Nat.lt_or_ge m n with hmn | hmn
    · obtain ⟨t, hts, htc, -⟩ := hF (Multiset.replicate m (fun _ => 0)) (Multiset.card_replicate _ _)
      have := Multiset.card_le_card hts
      rw [htc, Multiset.card_replicate] at this
      omega
    · set s' : Multiset ℤ := Multiset.replicate (n - 1) 0 + Multiset.replicate (m - (n - 1)) 1
        with hs'
      have hcard : Multiset.card (s'.map OMA.P116789.e.symm) = m := by
        rw [Multiset.card_map, hs', Multiset.card_add, Multiset.card_replicate,
          Multiset.card_replicate]
        omega
      obtain ⟨t, hts, htc, htd⟩ := hF _ hcard
      have hd := htd 0
      rw [OMA.P116789.sum_eval] at hd
      set t' := t.map OMA.P116789.e with ht'
      have ht'le : t' ≤ s' := by
        have := Multiset.map_le_map (f := OMA.P116789.e) hts
        rwa [Multiset.map_map, Equiv.self_comp_symm, Multiset.map_id] at this
      have ht'c : Multiset.card t' = n := by rw [ht', Multiset.card_map, htc]
      have h1 : t' ∩ Multiset.replicate (n - 1) 0 ≤ Multiset.replicate (n - 1) 0 :=
        Multiset.inter_le_right
      have h2 : t' - Multiset.replicate (n - 1) 0 ≤ Multiset.replicate (m - (n - 1)) 1 := by
        rw [Multiset.sub_le_iff_le_add, add_comm]
        exact ht'le
      obtain ⟨c, hc, hc'⟩ := Multiset.le_replicate_iff.1 h1
      obtain ⟨d, hd', hd''⟩ := Multiset.le_replicate_iff.1 h2
      have hdec := Multiset.sub_add_inter t' (Multiset.replicate (n - 1) 0)
      rw [hc', hd''] at hdec
      rw [← hdec] at ht'c hd
      rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate] at ht'c
      rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at hd
      replace hd : (n : ℤ) ∣ (d : ℤ) := by simpa using hd
      have hd1 : 1 ≤ d := by omega
      have hd2 : d ≤ n - 1 := by omega
      have := Int.le_of_dvd (by exact_mod_cast (show 0 < d by omega)) hd
      have : (n : ℤ) ≤ (n : ℤ) - 1 := by
        have h3 : (d : ℤ) ≤ (n : ℤ) - 1 := by omega
        linarith
      omega
