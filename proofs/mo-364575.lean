import OMAStatements.S_mo_364575

open OMA.S_mo_364575

namespace OMA.S_mo_364575

private def testG : Fam := fun n : ℤ => ({n} : Set ℤ)
private def testH : Fam := fun m : ℤ => if m = 0 then (Set.univ : Set ℤ) else ∅

end OMA.S_mo_364575

open OMA.S_mo_364575

theorem OMA.solution : type_of% @OMA.S_mo_364575.main := by
  let f : ℤ →+ ℤ := 0
  refine ⟨f, testG, testH, ?_⟩
  have hGstrong : Strong testG := by
    refine ⟨?_, ?_⟩
    · simp [testG]
    · intro a b
      ext x
      rw [Set.mem_add]
      simp only [testG, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, hy, z, hz, hxyz⟩
        rw [hy, hz] at hxyz
        omega
      · intro hx
        exact ⟨a, rfl, b, rfl, by omega⟩
  have hHlax : Lax testH := by
    refine ⟨?_, ?_⟩
    · simp [testH]
    · intro a b x hx
      by_cases ha : a = 0
      · subst a
        by_cases hb : b = 0
        · subst b
          simp [testH]
        · simp [testH, hb, Set.mem_add] at hx
      · simp [testH, ha, Set.mem_add] at hx
  have hLanLax : Lan Lax f testG testH := by
    refine ⟨hHlax, ?_, ?_⟩
    · intro n x hx
      simp [f, testH]
    · intro K hKlax hGK m x hx
      by_cases hm : m = 0
      · subst m
        have hxG : x ∈ testG x := by simp [testG]
        simpa [f] using hGK x hxG
      · simp [testH, hm] at hx
  have hHnot : ¬ Strong testH := by
    intro hstrong
    have hmem : (1 : ℤ) ∈ testH 0 := by simp [testH]
    rw [hstrong.1] at hmem
    simp only [Set.mem_singleton_iff] at hmem
    norm_num at hmem
  have hNoStrong : ¬ ∃ K, Lan Strong f testG K := by
    rintro ⟨K, hK⟩
    have hinc : ∀ n, testG n ⊆ K (f n) := hK.2.1
    have h1G : (1 : ℤ) ∈ testG 1 := by simp [testG]
    have h1 : (1 : ℤ) ∈ K (f 1) := hinc 1 h1G
    have h1' : (1 : ℤ) ∈ K 0 := by simpa [f] using h1
    have hK0 : K 0 = {0} := hK.1.1
    rw [hK0] at h1'
    simp only [Set.mem_singleton_iff] at h1'
    norm_num at h1'
  exact ⟨hGstrong, hLanLax, hHnot, hNoStrong⟩
