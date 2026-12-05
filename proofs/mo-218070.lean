import OMAStatements.S_mo_218070
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_218070.main := by
  intro s k m ell hl hls p hdist hblocks hint
  constructor
  · have hinj : Function.Injective p := by
      intro i j h
      by_contra hne
      exact hdist i j hne (by rw [h])
    have := Fintype.card_le_of_injective p hinj
    simpa [Fintype.card_fun] using this
  · classical
    let B : Fin m × Fin k → Finset (Fin (s * k)) := fun ia =>
      univ.filter fun x => p ia.1 x = ia.2
    let F := (univ : Finset (Fin m × Fin k)).biUnion fun ia => (B ia).powersetCard (ell + 1)
    have hsub : F ⊆ (univ : Finset (Fin (s * k))).powersetCard (ell + 1) := by
      intro T hT
      simp only [F, mem_biUnion, mem_powersetCard] at hT ⊢
      obtain ⟨ia, _, _, hT2⟩ := hT
      exact ⟨subset_univ _, hT2⟩
    have hcard : F.card = m * k * s.choose (ell + 1) := by
      rw [card_biUnion]
      · have : ∀ ia ∈ (univ : Finset (Fin m × Fin k)),
            ((B ia).powersetCard (ell + 1)).card = s.choose (ell + 1) := by
          intro ia _
          rw [card_powersetCard]
          simp only [B]
          rw [hblocks ia.1 ia.2]
        rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]
      · intro ia _ jb _ hne
        rw [Function.onFun, disjoint_left]
        intro T hT1 hT2
        rw [mem_powersetCard] at hT1 hT2
        by_cases hij : ia.1 = jb.1
        · have hab : ia.2 ≠ jb.2 := fun h => hne (Prod.ext hij h)
          have hTne : T.Nonempty := by rw [← card_pos, hT1.2]; omega
          obtain ⟨x, hx⟩ := hTne
          have h1 := hT1.1 hx
          have h2 := hT2.1 hx
          simp only [B, mem_filter] at h1 h2
          exact hab (h1.2.symm.trans ((congrArg (fun t => p t x) hij).trans h2.2))
        · have hsubT : T ⊆ univ.filter fun x => p ia.1 x = ia.2 ∧ p jb.1 x = jb.2 := by
            intro x hx
            have h1 := hT1.1 hx
            have h2 := hT2.1 hx
            simp only [B, mem_filter] at h1 h2 ⊢
            exact ⟨mem_univ _, h1.2, h2.2⟩
          have h3 := card_le_card hsubT
          have h4 := hint ia.1 jb.1 hij ia.2 jb.2
          omega
    calc m * k * s.choose (ell + 1) = F.card := hcard.symm
      _ ≤ ((univ : Finset (Fin (s * k))).powersetCard (ell + 1)).card := card_le_card hsub
      _ = (s * k).choose (ell + 1) := by rw [card_powersetCard, card_univ, Fintype.card_fin]
