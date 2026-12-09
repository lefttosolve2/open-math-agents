import OMAStatements.S_mo_291080

open OMA.S_mo_291080


namespace OMA.S_mo_291080

lemma r_eq (n : ℕ) (hn : 1 ≤ n) : r n = n - 1 := by
  classical
  unfold r
  have hset : ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1+p.2=n))
      = (Finset.Icc 1 (n-1)).image (fun a => (a, n-a)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hp11, hp12⟩, ⟨hp21, hp22⟩⟩, hsum⟩
      refine ⟨p.1, ⟨hp11, ?_⟩, ?_⟩
      · omega
      · ext <;> omega
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  rw [hset]
  rw [Finset.card_image_of_injective _ (by
    intro a b h
    exact (Prod.ext_iff.mp h).1)]
  simp

end OMA.S_mo_291080

theorem OMA.solution : type_of% @OMA.S_mo_291080.main := by
  have h2 : r 2 = 1 := by rw [r_eq 2 (by norm_num)]
  have h3 : r 3 = 2 := by rw [r_eq 3 (by norm_num)]
  have h6 : r 6 = 5 := by rw [r_eq 6 (by norm_num)]
  refine ⟨h2, h3, h6, ?_, ?_⟩
  · norm_num [Nat.Coprime]
  · rw [h2, h3, h6]
    norm_num
