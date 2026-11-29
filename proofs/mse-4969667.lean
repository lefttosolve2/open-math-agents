import OMAStatements.S_mse_4969667

open OMA.S_mse_4969667

theorem OMA.solution : type_of% @OMA.S_mse_4969667.main := by
  constructor
  · intro h offsets ho B
    let shifted := offsets.image (fun a => a+(B+1))
    have hs : admissible shifted := by
      intro p hp
      obtain ⟨t, ht⟩ := ho p hp
      have hb : B+1 ≤ p*(B+1) := by
        simpa using Nat.mul_le_mul_right (B+1) (Nat.succ_le_of_lt hp.pos)
      refine ⟨p*(B+1)+t-(B+1), ?_⟩
      intro c hc hd
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hc
      have he : a+(B+1)+(p*(B+1)+t-(B+1)) = a+t+p*(B+1) := by omega
      rw [he, Nat.dvd_iff_mod_eq_zero, Nat.add_mul_mod_self_left] at hd
      exact ht a ha (Nat.dvd_of_mod_eq_zero hd)
    obtain ⟨n, hn⟩ := h shifted hs
    refine ⟨n+B+1, by omega, fun a ha => ?_⟩
    have ho' := hn (a+(B+1)) (Finset.mem_image_of_mem _ ha)
    rwa [show a+(B+1)+n = a+(n+B+1) by omega] at ho'
  · intro h offsets ho
    obtain ⟨n,_,hn⟩ := h offsets ho 0
    exact ⟨n,hn⟩