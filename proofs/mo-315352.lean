import OMAStatements.S_mo_315352

namespace OMA.P_mo_315352

open OMA.S_mo_315352

theorem solution : type_of% @OMA.S_mo_315352.main := by
  have hmain : ∀ xs : List ℤ,
      ((bySum xs).map Prod.snd).Perm xs.sublists ∧
      (∀ p ∈ bySum xs, p.1 = p.2.sum) ∧
      (bySum xs).Pairwise (fun u v => u.1 ≤ v.1) := by
    intro xs
    induction xs with
    | nil =>
      simp [bySum]
    | cons a xs ih =>
      rcases ih with ⟨hperm, hcache, hpw⟩
      let tail := bySum xs
      let shifted := tail.map fun (s, ys) => (a + s, a :: ys)
      have hmerge_perm : (bySum (a :: xs)).Perm (tail ++ shifted) :=
        List.merge_perm_append (xs := tail) (ys := shifted) (fun (u v : ℤ × List ℤ) => decide (u.1 ≤ v.1))
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ((bySum (a :: xs)).map Prod.snd).Perm ((tail ++ shifted).map Prod.snd) :=
          hmerge_perm.map Prod.snd
        rw [List.map_append] at h1
        have h2 : shifted.map Prod.snd = (tail.map Prod.snd).map (List.cons a) := by
          simp [shifted, List.map_map, Function.comp_def]
        rw [h2] at h1
        have hflat : ∀ L : List (List ℤ),
            (L.flatMap fun x => [x, a :: x]).Perm (L ++ L.map (List.cons a)) := by
          intro L
          induction L with
          | nil => simp
          | cons hd tl ihL =>
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
            refine List.Perm.cons hd ?_
            exact (List.Perm.cons (a :: hd) ihL).trans
              ((List.perm_middle (l₁ := tl) (a := a :: hd) (l₂ := tl.map (List.cons a))).symm)
        have hsub : (a :: xs).sublists.Perm (xs.sublists ++ xs.sublists.map (List.cons a)) := by
          rw [List.sublists_cons]
          exact hflat xs.sublists
        exact h1.trans ((hperm.append (hperm.map (List.cons a))).trans hsub.symm)
      · intro p hp
        have hp' : p ∈ tail ++ shifted := hmerge_perm.subset hp
        rw [List.mem_append] at hp'
        rcases hp' with h1 | h2
        · exact hcache p h1
        · rcases List.mem_map.mp h2 with ⟨⟨s, ys⟩, hmem, rfl⟩
          simp only [List.sum_cons]
          have hc : s = ys.sum := hcache (s, ys) hmem
          rw [hc]
      · have hpw_sh : shifted.Pairwise (fun u v => u.1 ≤ v.1) := by
          rw [List.pairwise_map]
          exact hpw.imp fun h => by dsimp only; omega
        exact List.Pairwise.merge hpw hpw_sh
  intro xs
  rcases hmain xs with ⟨hperm, hcache, hpw⟩
  unfold selections
  refine ⟨hperm.filter (· ≠ []), ?_⟩
  have hpw_snd : ((bySum xs).map Prod.snd).Pairwise (fun a b => a.sum ≤ b.sum) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hpw
    intro u v hu hv huv
    rw [← hcache u hu, ← hcache v hv]
    exact huv
  exact hpw_snd.filter _

end OMA.P_mo_315352

theorem OMA.solution : type_of% @OMA.S_mo_315352.main :=
  OMA.P_mo_315352.solution
