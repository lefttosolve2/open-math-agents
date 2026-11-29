import OMAStatements.S_mo_498138

theorem OMA.solution : type_of% @OMA.S_mo_498138.main := by
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := h (x+1)
    let n := x+1+y
    refine ⟨n, by dsimp [n]; omega, ?_⟩
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hN : 2 ≤ n*n+1 := by nlinarith
    by_contra hp
    obtain ⟨a,b,ha,hb,e⟩ := (Nat.not_prime_iff_exists_mul_eq hN).mp hp
    have ha' : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp at e <;> omega
    have hb' : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp at e <;> omega
    apply hy (a-2) (b-2)
    rw [Nat.sub_add_cancel ha', Nat.sub_add_cancel hb']
    exact e.symm
  · intro h x
    obtain ⟨n,hn,hp⟩ := h x
    refine ⟨n-x, ?_⟩
    have hxn : x+(n-x) = n := by omega
    rw [hxn]
    intro u v e
    have hd : u+2 ∣ n*n+1 := ⟨v+2,e⟩
    rcases (Nat.dvd_prime hp).mp hd with h1 | h2
    · omega
    · rw [← h2] at e
      nlinarith