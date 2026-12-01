import OMAStatements.S_mo_464332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_464332.main := by
  intro G _ _ hN ht
  classical
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (Fintype.one_lt_card : 1 < Fintype.card G))
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := G) p hd
  have hn : x ≠ 1 := by rintro rfl; simp at hx; exact hp.ne_one hx.symm
  have he : ∀ g : G, g ^ p = 1 := by
    intro g
    by_cases hg : g = 1
    · simp [hg]
    obtain ⟨f,rfl⟩ := ht x g hn hg
    rw [← map_pow f, ← hx, pow_orderOf_eq_one, map_one]
  have hP : IsPGroup p G := fun g => ⟨1, by simpa using he g⟩
  letI := hP.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : Subgroup.center G)
  have hz' : (z : G) ≠ 1 := fun h => hz (Subtype.ext h)
  refine ⟨p,hp,he,?_⟩
  intro a b
  by_cases hb : b = 1
  · simp [hb]
  obtain ⟨f,rfl⟩ := ht z b hz' hb
  simpa using congrArg f (Subgroup.mem_center_iff.mp z.property (f.symm a))