import OMAReductions.R_oeis_a074981_R1

theorem OMA.solution : OMA.R_oeis_a074981_R1.H1 := by
  intro n hn
  by_cases h0 : n = 0
  · subst n; exact ⟨1,1,2,2,by decide,by decide,by decide,by decide,by decide⟩
  by_cases h1 : n = 1
  · subst n; exact ⟨3,2,2,3,by decide,by decide,by decide,by decide,by decide⟩
  by_cases h4 : n = 4
  · subst n; exact ⟨6,2,2,5,by decide,by decide,by decide,by decide,by decide⟩
  by_cases ho : n % 2 = 1
  · let t := n / 2
    have ht : n = 2*t+1 := by dsimp [t]; omega
    have hpos : 0 < t := by omega
    refine ⟨t+1,t,2,2,by omega,hpos,by decide,by decide,?_⟩
    rw [ht]
    ring
  · let t := n / 4
    have ht : n = 4*t := by dsimp [t]; omega
    have hpos : 1 < t := by omega
    refine ⟨t+1,t-1,2,2,by omega,by omega,by decide,by decide,?_⟩
    have he : t = (t-1)+1 := by omega
    have hi : (t+1)^2 = (t-1)^2+4*t := by
      calc
        (t+1)^2 = ((t-1)+1+1)^2 := congrArg (fun z : ℕ => (z+1)^2) he
        _ = (t-1)^2+4*((t-1)+1) := by ring
        _ = _ := congrArg (fun z : ℕ => (t-1)^2+4*z) he.symm
    simpa only [ht] using hi
