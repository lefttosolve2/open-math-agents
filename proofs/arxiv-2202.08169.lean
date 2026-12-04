import OMAStatements.S_arxiv_2202_08169

namespace OMA.P_arxiv_2202_08169

open OMA.S_arxiv_2202_08169

theorem solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  have hfin_per : ∀ (H : Type) [Group H] [Finite H] (l : List H),
      ∃ m : ℤ, 0 < m ∧ ∀ n : ℤ, powerWord l (n + m) = powerWord l n := by
    intro H _ _ l
    let _ : Fintype H := Fintype.ofFinite H
    refine ⟨(Fintype.card H : ℤ), by exact_mod_cast Fintype.card_pos (α := H), ?_⟩
    intro n
    unfold powerWord
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [zpow_add, zpow_natCast, pow_card_eq_one, mul_one]
  constructor
  · intro hfin
    obtain ⟨m, hm, hper⟩ := hfin_per G g
    exact ⟨m, hm, fun n => by rw [hper n]⟩
  · intro hrf n hne
    obtain ⟨H, hnotmem⟩ :=
      Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mp hrf (powerWord g n) hne
    let N : Subgroup G := H.toSubgroup
    let φ : G →* G ⧸ N := QuotientGroup.mk' N
    have hmap_pw : ∀ k : ℤ, φ (powerWord g k) = powerWord (g.map φ) k := by
      intro k
      simp only [powerWord, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun x _ => map_zpow φ x k)
    obtain ⟨m, hm, hper⟩ := hfin_per (G ⧸ N) (g.map φ)
    have hper_mul : ∀ j : ℤ, powerWord (g.map φ) (n + m * j) = powerWord (g.map φ) n := by
      intro j
      induction j using Int.induction_on with
      | zero => simp
      | succ k ih =>
        have hstep : n + m * ((k : ℤ) + 1) = (n + m * (k : ℤ)) + m := by ring
        rw [hstep, hper, ih]
      | pred k ih =>
        have hstep : n + m * (-(k : ℤ)) = (n + m * (-(k : ℤ) - 1)) + m := by ring
        rw [← ih, hstep, hper]
    refine ⟨m, hm, fun j hj => ?_⟩
    have h1 : φ (powerWord g n) = 1 := by
      rw [hmap_pw, ← hper_mul j, ← hmap_pw, hj, map_one]
    have hmem : powerWord g n ∈ N := (QuotientGroup.eq_one_iff _).mp h1
    exact hnotmem hmem

end OMA.P_arxiv_2202_08169

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main :=
  OMA.P_arxiv_2202_08169.solution
