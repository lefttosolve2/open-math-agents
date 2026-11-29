import OMAStatements.S_oeis_a350455

open OMA.S_oeis_a350455

theorem OMA.solution : type_of% @OMA.S_oeis_a350455.main := by
  intro hg n hn hempty
  obtain ⟨p,q,hp,hq,he⟩ := hg (2*n) (by omega) ⟨n, by omega⟩
  obtain ⟨u,v,hu,hv,hle,huv⟩ :
      ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≤ v ∧ u+v = 2*n := by
    by_cases h : p ≤ q
    · exact ⟨p,q,hp,hq,h,he⟩
    · exact ⟨q,p,hq,hp,by omega,by omega⟩
  have hm : u ∈ List.range' 2 (n-1) := List.mem_range'_1.2 ⟨hu.two_le, by omega⟩
  have hv' : (2*n-u).Prime := by rwa [show 2*n-u = v by omega]
  have hrow : u*(2*n-u) ∈ row n := by
    unfold row
    exact List.mem_filterMap.mpr ⟨u,hm,by simp [hu,hv']⟩
  simpa [hempty] using hrow