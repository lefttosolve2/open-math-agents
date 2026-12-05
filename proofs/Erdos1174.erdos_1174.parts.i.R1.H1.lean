import OMAReductions.R_Erdos1174_erdos_1174_parts_i_R1

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_i_R1.H1 := by
  classical
  rintro ⟨V, E, hsymm, hirr, hK, hcol⟩
  refine ⟨V, SimpleGraph.mk E ⟨fun u v h => hsymm u v h⟩ ⟨fun u h => hirr u h⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hs.card_eq
    have hcl := hs.isClique
    have h1 : E a b := hcl (by simp) (by simp) hab
    have h2 : E a c := hcl (by simp) (by simp) hac
    have h3 : E a d := hcl (by simp) (by simp) had
    have h4 : E b c := hcl (by simp) (by simp) hbc
    have h5 : E b d := hcl (by simp) (by simp) hbd
    have h6 : E c d := hcl (by simp) (by simp) hcd
    exact hK a b c d h1 h2 h3 h4 h5 h6
  · intro c
    obtain ⟨x, y, z, hxy, hyz, hxz, h1, h2⟩ :=
      hcol (fun u v => c s(u, v)) (fun u v => by rw [Sym2.eq_swap])
    exact ⟨x, y, z, hxy, hyz, hxz, h1, h2⟩
