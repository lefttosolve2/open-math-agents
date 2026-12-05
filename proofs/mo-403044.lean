import OMAStatements.S_mo_403044

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by
  dsimp only
  constructor
  · rintro ⟨a,b,c⟩ h
    change a + b + c = 0 at h
    refine ⟨(a,b), Prod.ext rfl (Prod.ext rfl (by dsimp; linarith)), ?_⟩
    rintro ⟨s,t⟩ he
    exact Prod.ext (congrArg Prod.fst he).symm (congrArg (fun p => p.2.1) he).symm
  · rintro ⟨a,b,c⟩ hs hn l h
    change a + b + c = 0 at hs
    have ha : c = l * a := congrArg Prod.fst h
    have hb : a = l * b := congrArg (fun p => p.2.1) h
    have hc : b = l * c := congrArg (fun p => p.2.2) h
    have hna : a ≠ 0 := by
      intro ha0
      have hc0 : c = 0 := by rw [ha,ha0,mul_zero]
      have hb0 : b = 0 := by rw [hc,hc0,mul_zero]
      exact hn (by simp [ha0,hb0,hc0])
    have hpow : (l ^ 3 - 1) * a = 0 := by
      calc
        _ = l * (l * (l * a)) - a := by ring
        _ = 0 := by rw [← ha, ← hc, ← hb, sub_self]
    have he : l ^ 3 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hpow).resolve_right hna)
    have hl : l = 1 := by
      have hp : (l - 1) * ((l + 1 / 2) ^ 2 + 3 / 4) = 0 := by
        calc
          _ = l ^ 3 - 1 := by ring
          _ = 0 := by rw [he, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (by positivity))
    simp only [hl, one_mul] at ha hb hc
    exact hna (by linarith)
