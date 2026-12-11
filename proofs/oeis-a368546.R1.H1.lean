import OMAReductions.R_oeis_a368546_R1

open OMA.S_oeis_a368546

theorem OMA.solution : OMA.R_oeis_a368546_R1.H1 := by
  have table : ∀ a b c : Fin 14, a ≤ b → b ≤ c → 0 < a.val →
      a.val^2 + b.val^2 + c.val^2 = 3*a.val*b.val*c.val →
      a.val = 1 ∧ b.val = (c.val+2)/3 := by decide
  intro a b c x y hc hab hbc hxy hyc h h'
  have fixed {u v : ℕ} (hu : u ≤ v) (hv : v ≤ c) (hm : IsMarkov u v c) :
      u = 1 ∧ v = (c+2)/3 :=
    table ⟨u, by omega⟩ ⟨v, by omega⟩ ⟨c, by omega⟩ hu hv hm.1 hm.2.2.2
  obtain ⟨ha,hb⟩ := fixed hab hbc h
  obtain ⟨hx,hy⟩ := fixed hxy hyc h'
  exact ⟨ha.trans hx.symm, hb.trans hy.symm⟩
