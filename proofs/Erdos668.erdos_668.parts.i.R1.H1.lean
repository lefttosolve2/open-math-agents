import OMAReductions.R_Erdos668_erdos_668_parts_i_R1

-- Credit: @Oceanswave
/-! `Sym2` 2-to-1 fiber identity and `maxUnitDistances` `sSup`-elimination bridge
(`Erdos668.erdos_668.parts.i.R1.H1`). -/

open Filter Erdos90
open scoped EuclideanGeometry Classical

private lemma dist_out_eq_of_mk {x y : ℝ²} :
    dist (s(x, y) : Sym2 ℝ²).out.1 (s(x, y) : Sym2 ℝ²).out.2 = dist x y := by
  have hout : s((s(x, y) : Sym2 ℝ²).out.1, (s(x, y) : Sym2 ℝ²).out.2) = s(x, y) := Quot.out_eq _
  rw [Sym2.eq_iff] at hout
  rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

private lemma card_offDiag_unit_eq_two_mul_unitDistNum (s : Finset ℝ²) :
    (s.offDiag.filter (fun p => dist p.1 p.2 = 1)).card = 2 * unitDistNum s := by
  let S : Finset (ℝ² × ℝ²) := s.offDiag.filter (fun p => dist p.1 p.2 = 1)
  let T : Finset (Sym2 ℝ²) := s.sym2.filter (fun q => dist q.out.1 q.out.2 = 1)
  let f : ℝ² × ℝ² → Sym2 ℝ² := fun p => s(p.1, p.2)
  have hmaps : ∀ p ∈ S, f p ∈ T := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_offDiag] at hp
    rw [Finset.mem_filter, Finset.mem_sym2_iff]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact hp.1.1
      · exact hp.1.2.1
    · dsimp only [f]
      rw [dist_out_eq_of_mk]
      exact hp.2
  have hfib : ∀ q ∈ T, (S.filter (fun p => f p = q)).card = 2 := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_sym2_iff] at hq
    obtain ⟨hq_mem, hq_dist⟩ := hq
    have hout_eq : s(q.out.1, q.out.2) = q := Quot.out_eq q
    have hne : q.out.1 ≠ q.out.2 := by
      intro heq
      rw [heq, dist_self] at hq_dist
      norm_num at hq_dist
    have h1_mem : q.out.1 ∈ s := hq_mem q.out.1 (by
      have h : q.out.1 ∈ s(q.out.1, q.out.2) := Sym2.mem_mk_left _ _
      rwa [hout_eq] at h)
    have h2_mem : q.out.2 ∈ s := hq_mem q.out.2 (by
      have h : q.out.2 ∈ s(q.out.1, q.out.2) := Sym2.mem_mk_right _ _
      rwa [hout_eq] at h)
    have hset : S.filter (fun p => f p = q) = {(q.out.1, q.out.2), (q.out.2, q.out.1)} := by
      ext p
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hfp⟩
        dsimp only [f] at hfp
        rw [← hout_eq, Sym2.eq_iff] at hfp
        rcases hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
      · rintro (rfl | rfl)
        · refine ⟨⟨⟨h1_mem, h2_mem, hne⟩, hq_dist⟩, hout_eq⟩
        · refine ⟨⟨⟨h2_mem, h1_mem, hne.symm⟩, ?_⟩, ?_⟩
          · rw [dist_comm]; exact hq_dist
          · dsimp only [f]; rw [Sym2.eq_swap]; exact hout_eq
    rw [hset, Finset.card_pair]
    intro heq
    exact hne (congrArg Prod.fst heq)
  calc S.card
      = ∑ q ∈ T, (S.filter (fun p => f p = q)).card := Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _q ∈ T, 2 := Finset.sum_congr rfl hfib
    _ = T.card * 2 := by simp
    _ = 2 * unitDistNum s := by
          have hT : T.card = unitDistNum s := by
            unfold unitDistNum T
            congr 1
          rw [hT, Nat.mul_comm]

theorem OMA.solution : OMA.R_Erdos668_erdos_668_parts_i_R1.H1 := by
  intro h2 m
  filter_upwards [h2 m] with n hn
  obtain ⟨A, hA, hincong⟩ := hn
  refine ⟨A, ?_, hincong⟩
  intro i
  obtain ⟨hcard, _, hmax⟩ := hA i
  refine ⟨hcard, ?_⟩
  have hgreatest : IsGreatest (unitDistanceCounts n) (unitDistNum (A i)) := by
    refine ⟨⟨A i, hcard, rfl⟩, ?_⟩
    rintro _ ⟨B, hBcard, rfl⟩
    have hle := hmax B hBcard
    rw [card_offDiag_unit_eq_two_mul_unitDistNum B,
      card_offDiag_unit_eq_two_mul_unitDistNum (A i)] at hle
    omega
  exact hgreatest.csSup_eq.symm
