import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1

namespace Erdos813MoserSpindle

open Finset

private def bit (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

private def pairAdj (m1 m2 m3 : ℕ) (i j : Fin 7) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  if a == b then false
  else if a == 0 then (b == 1 || b == 2 || b == 4 || b == 5)
  else if a == 3 && b == 6 then true
  else if a == 1 && b == 2 then bit m1 0
  else if a == 1 && b == 4 then bit m1 1
  else if a == 1 && b == 5 then bit m1 2
  else if a == 2 && b == 4 then bit m1 3
  else if a == 2 && b == 5 then bit m1 4
  else if a == 4 && b == 5 then bit m1 5
  else if a == 1 && b == 3 then bit m2 0
  else if a == 2 && b == 3 then bit m2 1
  else if a == 3 && b == 4 then bit m2 2
  else if a == 3 && b == 5 then bit m2 3
  else if a == 1 && b == 6 then bit m3 0
  else if a == 2 && b == 6 then bit m3 1
  else if a == 4 && b == 6 then bit m3 2
  else if a == 5 && b == 6 then bit m3 3
  else false

private def okM1 (m1 : ℕ) : Bool :=
  let e12 := bit m1 0; let e14 := bit m1 1; let e15 := bit m1 2
  let e24 := bit m1 3; let e25 := bit m1 4; let e45 := bit m1 5
  !(e12 && e14 && e24) && !(e12 && e15 && e25) &&
  !(e14 && e15 && e45) && !(e24 && e25 && e45) &&
  (e12 || e14 || e24) && (e12 || e15 || e25) &&
  (e14 || e15 || e45) && (e24 || e25 || e45)

private def okSide (m1 m : ℕ) : Bool :=
  let n0 := !(bit m 0); let n1 := !(bit m 1); let n2 := !(bit m 2); let n3 := !(bit m 3)
  let cnt := (if n0 then 1 else 0) + (if n1 then 1 else 0) +
             (if n2 then 1 else 0) + (if n3 then 1 else 0)
  decide (cnt ≤ 2) &&
  (!(n0 && n1) || bit m1 0) && (!(n0 && n2) || bit m1 1) && (!(n0 && n3) || bit m1 2) &&
  (!(n1 && n2) || bit m1 3) && (!(n1 && n3) || bit m1 4) && (!(n2 && n3) || bit m1 5)

private def isCliqueFree4 (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  (List.finRange 7).all fun a =>
    (List.finRange 7).all fun b =>
      if !(decide (a.val < b.val) && adj a b) then true else
      (List.finRange 7).all fun c =>
        if !(decide (b.val < c.val) && adj a c && adj b c) then true else
        (List.finRange 7).all fun d =>
          !(decide (c.val < d.val) && adj a d && adj b d && adj c d)

private def isComplCliqueFree3 (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  (List.finRange 7).all fun a =>
    (List.finRange 7).all fun b =>
      if !(decide (a.val < b.val) && !adj a b) then true else
      (List.finRange 7).all fun c =>
        !(decide (b.val < c.val) && !adj a c && !adj b c)

private def hasSpindle (adj : Fin 7 → Fin 7 → Bool) : Bool :=
  (List.finRange 7).any fun p0 =>
    (List.finRange 7).any fun p1 =>
      adj p0 p1 &&
      (List.finRange 7).any fun p2 =>
        decide (p1.val < p2.val) && adj p0 p2 && adj p1 p2 &&
        (List.finRange 7).any fun p4 =>
          p4 != p1 && p4 != p2 && adj p0 p4 &&
          (List.finRange 7).any fun p5 =>
            decide (p4.val < p5.val) && p5 != p1 && p5 != p2 && adj p0 p5 && adj p4 p5 &&
            (List.finRange 7).any fun p3 =>
              p3 != p0 && p3 != p4 && p3 != p5 && adj p1 p3 && adj p2 p3 &&
              (List.finRange 7).any fun p6 =>
                p6 != p0 && p6 != p1 && p6 != p2 && p6 != p3 &&
                adj p4 p6 && adj p5 p6 && adj p3 p6

private def checkAllCanonical : Bool :=
  (List.range 64).all fun m1 =>
    if !okM1 m1 then true else
    (List.range 16).all fun m2 =>
      if !okSide m1 m2 then true else
      (List.range 16).all fun m3 =>
        if !okSide m1 m3 then true else
        let adj := pairAdj m1 m2 m3
        !(isCliqueFree4 adj && isComplCliqueFree3 adj) || hasSpindle adj

private lemma checkAllCanonical_true : checkAllCanonical = true := by
  decide +kernel

private lemma hasSpindle_spec {adj : Fin 7 → Fin 7 → Bool}
    (hirr : ∀ x, adj x x = false) (h : hasSpindle adj = true) :
    ∃ p : Equiv.Perm (Fin 7),
      adj (p 0) (p 1) = true ∧ adj (p 0) (p 2) = true ∧ adj (p 1) (p 2) = true ∧
      adj (p 1) (p 3) = true ∧ adj (p 2) (p 3) = true ∧
      adj (p 0) (p 4) = true ∧ adj (p 0) (p 5) = true ∧ adj (p 4) (p 5) = true ∧
      adj (p 4) (p 6) = true ∧ adj (p 5) (p 6) = true ∧ adj (p 3) (p 6) = true := by
  have ne_of_adj : ∀ {x y : Fin 7}, adj x y = true → x ≠ y := by
    intro x y hxy heq
    subst heq
    rw [hirr x] at hxy
    cases hxy
  simp only [hasSpindle, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨p0, p1, h01, p2, ⟨⟨h12lt, h02⟩, h12⟩, p4, ⟨⟨h41, h42⟩, h04⟩, p5,
    ⟨⟨⟨⟨h45lt, h51⟩, h52⟩, h05⟩, h45⟩, p3, ⟨⟨⟨⟨h30, h34⟩, h35⟩, h13⟩, h23⟩, p6,
    ⟨⟨⟨⟨⟨⟨h60, h61⟩, h62⟩, h63⟩, h46⟩, h56⟩, h36⟩⟩ := h
  have h01ne := ne_of_adj h01
  have h02ne := ne_of_adj h02
  have h12ne := ne_of_adj h12
  have h13ne := ne_of_adj h13
  have h23ne := ne_of_adj h23
  have h04ne := ne_of_adj h04
  have h05ne := ne_of_adj h05
  have h45ne := ne_of_adj h45
  have h46ne := ne_of_adj h46
  have h56ne := ne_of_adj h56
  let f : Fin 7 → Fin 7 := ![p0, p1, p2, p3, p4, p5, p6]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab ⊢ <;>
      first | rfl | exact absurd hab h01ne | exact absurd hab h02ne | exact absurd hab h30.symm
            | exact absurd hab h04ne | exact absurd hab h05ne | exact absurd hab h60.symm
            | exact absurd hab h01ne.symm | exact absurd hab h12ne | exact absurd hab h13ne
            | exact absurd hab h41.symm | exact absurd hab h51.symm | exact absurd hab h61.symm
            | exact absurd hab h02ne.symm | exact absurd hab h12ne.symm | exact absurd hab h23ne
            | exact absurd hab h42.symm | exact absurd hab h52.symm | exact absurd hab h62.symm
            | exact absurd hab h30 | exact absurd hab h13ne.symm | exact absurd hab h23ne.symm
            | exact absurd hab h34 | exact absurd hab h35 | exact absurd hab h63.symm
            | exact absurd hab h04ne.symm | exact absurd hab h41 | exact absurd hab h42
            | exact absurd hab h34.symm | exact absurd hab h45ne | exact absurd hab h46ne
            | exact absurd hab h05ne.symm | exact absurd hab h51 | exact absurd hab h52
            | exact absurd hab h35.symm | exact absurd hab h45ne.symm | exact absurd hab h56ne
            | exact absurd hab h60 | exact absurd hab h61 | exact absurd hab h62
            | exact absurd hab h63 | exact absurd hab h46ne.symm | exact absurd hab h56ne.symm
  let p : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  exact ⟨p, h01, h02, h12, h13, h23, h04, h05, h45, h46, h56, h36⟩

private lemma nonNeigh_isClique {H : SimpleGraph (Fin 7)} [DecidableRel H.Adj]
    (h3 : Hᶜ.CliqueFree 3) (v : Fin 7) :
    H.IsClique ((Finset.univ.filter (fun u => u ≠ v ∧ ¬ H.Adj v u) : Finset (Fin 7)) : Set (Fin 7)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  by_contra hnot
  apply h3 {v, x, y}
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact ⟨hx.1.symm, hx.2⟩
    · exact ⟨hy.1.symm, hy.2⟩
    · exact ⟨hx.1, fun h => hx.2 h.symm⟩
    · exact absurd rfl hab
    · exact ⟨hxy, hnot⟩
    · exact ⟨hy.1, fun h => hy.2 h.symm⟩
    · exact ⟨hxy.symm, fun h => hnot h.symm⟩
    · exact absurd rfl hab
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hxy
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hx.1.symm, hy.1.symm⟩

private lemma card_clique_le_three {H : SimpleGraph (Fin 7)} (h4 : H.CliqueFree 4)
    {S : Finset (Fin 7)} (hS : H.IsClique (S : Set (Fin 7))) : S.card ≤ 3 := by
  by_contra hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
  exact h4 T ⟨hS.subset hTS, hTcard⟩

private lemma card_indep_le_two {H : SimpleGraph (Fin 7)} (h3 : Hᶜ.CliqueFree 3)
    {S : Finset (Fin 7)} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ H.Adj x y) : S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  refine h3 T ⟨?_, hTcard⟩
  intro x hx y hy hxy
  exact ⟨hxy, hS x (hTS hx) y (hTS hy) hxy⟩

private lemma deg_bounds {H : SimpleGraph (Fin 7)} [DecidableRel H.Adj]
    (h4 : H.CliqueFree 4) (h3 : Hᶜ.CliqueFree 3) (v : Fin 7) :
    3 ≤ (H.neighborFinset v).card ∧ (H.neighborFinset v).card ≤ 5 := by
  let M := Finset.univ.filter (fun u : Fin 7 => u ≠ v ∧ ¬ H.Adj v u)
  have hM : M.card ≤ 3 := card_clique_le_three h4 (nonNeigh_isClique h3 v)
  have hpart : (H.neighborFinset v).card + M.card = 6 := by
    have hunion : (H.neighborFinset v) ∪ M = Finset.univ.erase v := by
      ext u
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, M, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact h.ne'
        · exact hne
      · intro hne
        by_cases h : H.Adj v u
        · exact Or.inl h
        · exact Or.inr ⟨hne, h⟩
    have hdisj : Disjoint (H.neighborFinset v) M := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [SimpleGraph.mem_neighborFinset] at hu1
      simp only [M, Finset.mem_filter] at hu2
      exact hu2.2.2 hu1
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v)] at hcard
    simpa using hcard.symm
  refine ⟨by omega, ?_⟩
  by_contra hgt
  have hdeg6 : (H.neighborFinset v).card = 6 := by omega
  have hne : (H.neighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hne
  let N := (H.neighborFinset v).erase u
  have hNcard : N.card = 5 := by
    rw [Finset.card_erase_of_mem hu, hdeg6]
  let A := N.filter (fun w => H.Adj u w)
  let B := N.filter (fun w => ¬ H.Adj u w)
  have hAB : A.card + B.card = 5 := by
    rw [← hNcard]
    exact Finset.card_filter_add_card_filter_not _
  have hA : A.card ≤ 2 := by
    refine card_indep_le_two h3 fun x hx y hy hxy hadj => ?_
    simp only [A, N, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx hy
    have hvu : H.Adj v u := (H.mem_neighborFinset v u).mp hu
    have hclq : H.IsClique (({v, u, x, y} : Finset (Fin 7)) : Set (Fin 7)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hvu
      · exact hx.1.2
      · exact hy.1.2
      · exact hvu.symm
      · exact absurd rfl hab
      · exact hx.2
      · exact hy.2
      · exact hx.1.2.symm
      · exact hx.2.symm
      · exact absurd rfl hab
      · exact hadj
      · exact hy.1.2.symm
      · exact hy.2.symm
      · exact hadj.symm
      · exact absurd rfl hab
    have hcard4 : ({v, u, x, y} : Finset (Fin 7)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hxy
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hx.1.1.symm, hy.1.1.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hvu.ne, hx.1.2.ne, hy.1.2.ne⟩
    exact h4 {v, u, x, y} ⟨hclq, hcard4⟩
  have hB : B.card ≤ 2 := by
    have hBclq : H.IsClique (B : Set (Fin 7)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, B, N, Finset.mem_filter, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset] at hx hy
      exact nonNeigh_isClique h3 u (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1.1, hx.2⟩))
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1.1, hy.2⟩)) hxy
    by_contra hBgt
    have hBv : H.IsClique ((insert v B : Finset (Fin 7)) : Set (Fin 7)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · simp only [B, N, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
        exact hy.1.2
      · simp only [B, N, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
        exact hx.1.2.symm
      · exact hBclq hx hy hxy
    have hvnot : v ∉ B := by
      intro hvB
      simp only [B, N, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hvB
      exact H.loopless.irrefl v hvB.1.2
    have hcard_le := card_clique_le_three h4 hBv
    rw [Finset.card_insert_of_notMem hvnot] at hcard_le
    omega
  omega

private lemma exists_deg_four {H : SimpleGraph (Fin 7)} [DecidableRel H.Adj]
    (h4 : H.CliqueFree 4) (h3 : Hᶜ.CliqueFree 3) :
    ∃ v : Fin 7, (H.neighborFinset v).card = 4 := by
  by_cases h4ex : ∃ v : Fin 7, (H.neighborFinset v).card = 4
  · exact h4ex
  by_cases h5ex : ∃ v : Fin 7, (H.neighborFinset v).card = 5
  · obtain ⟨v, hv5⟩ := h5ex
    let M := Finset.univ.filter (fun u : Fin 7 => u ≠ v ∧ ¬ H.Adj v u)
    have hM1 : M.card = 1 := by
      have hunion : (H.neighborFinset v) ∪ M = Finset.univ.erase v := by
        ext u
        simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, M, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · rintro (h | ⟨hne, _⟩)
          · exact h.ne'
          · exact hne
        · intro hne
          by_cases h : H.Adj v u
          · exact Or.inl h
          · exact Or.inr ⟨hne, h⟩
      have hdisj : Disjoint (H.neighborFinset v) M := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [SimpleGraph.mem_neighborFinset] at hu1
        simp only [M, Finset.mem_filter] at hu2
        exact hu2.2.2 hu1
      have hcard := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), hv5] at hcard
      simp at hcard
      omega
    obtain ⟨u, huM⟩ := Finset.card_eq_one.mp hM1
    have hu_mem : u ∈ M := by rw [huM]; simp
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
    have hdeg_u := (deg_bounds h4 h3 u).1
    have hu_adj_N : ∃ w ∈ H.neighborFinset v, H.Adj u w := by
      by_contra hnone
      push Not at hnone
      have hsub : H.neighborFinset u ⊆ ∅ := by
        intro w hw
        have huw : H.Adj u w := (H.mem_neighborFinset u w).mp hw
        have hwnv : w ≠ v := fun heq => by subst heq; exact hu_mem.2 huw.symm
        by_cases hvw : H.Adj v w
        · exact absurd huw (hnone w ((H.mem_neighborFinset v w).mpr hvw))
        · have hwM : w ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnv, hvw⟩
          rw [huM, Finset.mem_singleton] at hwM
          subst hwM
          exact (H.loopless.irrefl _ huw).elim
      have h0 : (H.neighborFinset u).card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
      omega
    obtain ⟨w, hwN, huw⟩ := hu_adj_N
    have hvw : H.Adj v w := (H.mem_neighborFinset v w).mp hwN
    let N := (H.neighborFinset v).erase w
    have hNcard : N.card = 4 := by rw [Finset.card_erase_of_mem hwN, hv5]
    let A := N.filter (fun z => H.Adj w z)
    let B := N.filter (fun z => ¬ H.Adj w z)
    have hAB : A.card + B.card = 4 := by
      rw [← hNcard]
      exact Finset.card_filter_add_card_filter_not _
    have hA : A.card ≤ 2 := by
      refine card_indep_le_two h3 fun x hx y hy hxy hadj => ?_
      simp only [A, N, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx hy
      have hclq : H.IsClique (({v, w, x, y} : Finset (Fin 7)) : Set (Fin 7)) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hvw
        · exact hx.1.2
        · exact hy.1.2
        · exact hvw.symm
        · exact absurd rfl hab
        · exact hx.2
        · exact hy.2
        · exact hx.1.2.symm
        · exact hx.2.symm
        · exact absurd rfl hab
        · exact hadj
        · exact hy.1.2.symm
        · exact hy.2.symm
        · exact hadj.symm
        · exact absurd rfl hab
      have hcard4 : ({v, w, x, y} : Finset (Fin 7)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hxy
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hx.1.1.symm, hy.1.1.symm⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hvw.ne, hx.1.2.ne, hy.1.2.ne⟩
      exact h4 {v, w, x, y} ⟨hclq, hcard4⟩
    have hB : B.card ≤ 2 := by
      have hBclq : H.IsClique (B : Set (Fin 7)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, B, N, Finset.mem_filter, Finset.mem_erase,
          SimpleGraph.mem_neighborFinset] at hx hy
        exact nonNeigh_isClique h3 w
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1.1, hx.2⟩))
          (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1.1, hy.2⟩)) hxy
      have hBv : H.IsClique ((insert v B : Finset (Fin 7)) : Set (Fin 7)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · simp only [B, N, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
          exact hy.1.2
        · simp only [B, N, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
          exact hx.1.2.symm
        · exact hBclq hx hy hxy
      have hvnot : v ∉ B := by
        intro hvB
        simp only [B, N, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hvB
        exact H.loopless.irrefl v hvB.1.2
      have hcard_le := card_clique_le_three h4 hBv
      rw [Finset.card_insert_of_notMem hvnot] at hcard_le
      omega
    have hA2 : A.card = 2 := by omega
    have hNw : H.neighborFinset w = insert v (insert u A) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, A, N, Finset.mem_filter,
        Finset.mem_erase]
      constructor
      · intro hwz
        by_cases hzv : z = v
        · exact Or.inl hzv
        by_cases hzu : z = u
        · exact Or.inr (Or.inl hzu)
        right; right
        have hzv_adj : H.Adj v z := by
          by_contra hnot
          have hzM : z ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv, hnot⟩
          rw [huM, Finset.mem_singleton] at hzM
          exact hzu hzM
        exact ⟨⟨hwz.ne', hzv_adj⟩, hwz⟩
      · rintro (rfl | rfl | ⟨_, hwz⟩)
        · exact hvw.symm
        · exact huw.symm
        · exact hwz
    have hvnotA : v ∉ insert u A := by
      simp only [Finset.mem_insert, A, N, Finset.mem_filter, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset, not_or]
      exact ⟨hu_mem.1.symm, fun h => H.loopless.irrefl v h.1.2⟩
    have hunotA : u ∉ A := by
      simp only [A, N, Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      intro h
      exact hu_mem.2 h.1.2
    refine ⟨w, ?_⟩
    rw [hNw, Finset.card_insert_of_notMem hvnotA, Finset.card_insert_of_notMem hunotA, hA2]
  · exfalso
    have hall3 : ∀ v : Fin 7, H.degree v = 3 := by
      intro v
      have hb := deg_bounds h4 h3 v
      have h4v : (H.neighborFinset v).card ≠ 4 := fun h => h4ex ⟨v, h⟩
      have h5v : (H.neighborFinset v).card ≠ 5 := fun h => h5ex ⟨v, h⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hb h4v h5v
      omega
    have hsum := H.sum_degrees_eq_twice_card_edges
    simp only [hall3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega

private lemma bool_bit_pack6 (b0 b1 b2 b3 b4 b5 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
             (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
    m < 64 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧
    bit m 3 = b3 ∧ bit m 4 = b4 ∧ bit m 5 = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

private lemma bool_bit_pack4 (b0 b1 b2 b3 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
             (if b3 then 8 else 0)
    m < 16 ∧ bit m 0 = b0 ∧ bit m 1 = b1 ∧ bit m 2 = b2 ∧ bit m 3 = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma okM1_of_props (e12 e14 e15 e24 e25 e45 : Bool)
    (ht1 : ¬(e12 = true ∧ e14 = true ∧ e24 = true))
    (ht2 : ¬(e12 = true ∧ e15 = true ∧ e25 = true))
    (ht3 : ¬(e14 = true ∧ e15 = true ∧ e45 = true))
    (ht4 : ¬(e24 = true ∧ e25 = true ∧ e45 = true))
    (hi1 : e12 = true ∨ e14 = true ∨ e24 = true)
    (hi2 : e12 = true ∨ e15 = true ∨ e25 = true)
    (hi3 : e14 = true ∨ e15 = true ∨ e45 = true)
    (hi4 : e24 = true ∨ e25 = true ∨ e45 = true) :
    (!(e12 && e14 && e24) && !(e12 && e15 && e25) &&
    !(e14 && e15 && e45) && !(e24 && e25 && e45) &&
    (e12 || e14 || e24) && (e12 || e15 || e25) &&
    (e14 || e15 || e45) && (e24 || e25 || e45)) = true := by
  cases e12 <;> cases e14 <;> cases e15 <;> cases e24 <;> cases e25 <;> cases e45 <;> simp_all

private lemma canonical_has_spindle (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj]
    (h4 : H.CliqueFree 4) (h3 : Hᶜ.CliqueFree 3)
    (h01 : H.Adj 0 1) (h02 : H.Adj 0 2) (h04 : H.Adj 0 4) (h05 : H.Adj 0 5)
    (hn03 : ¬ H.Adj 0 3) (hn06 : ¬ H.Adj 0 6) :
    ∃ p : Equiv.Perm (Fin 7),
      H.Adj (p 0) (p 1) ∧ H.Adj (p 0) (p 2) ∧ H.Adj (p 1) (p 2) ∧
      H.Adj (p 1) (p 3) ∧ H.Adj (p 2) (p 3) ∧
      H.Adj (p 0) (p 4) ∧ H.Adj (p 0) (p 5) ∧ H.Adj (p 4) (p 5) ∧
      H.Adj (p 4) (p 6) ∧ H.Adj (p 5) (p 6) ∧ H.Adj (p 3) (p 6) := by
  have h36 : H.Adj 3 6 :=
    nonNeigh_isClique h3 0
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hn03⟩))
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, hn06⟩))
      (by decide)
  let b12 := decide (H.Adj 1 2); let b14 := decide (H.Adj 1 4); let b15 := decide (H.Adj 1 5)
  let b24 := decide (H.Adj 2 4); let b25 := decide (H.Adj 2 5); let b45 := decide (H.Adj 4 5)
  let b13 := decide (H.Adj 1 3); let b23 := decide (H.Adj 2 3)
  let b34 := decide (H.Adj 3 4); let b35 := decide (H.Adj 3 5)
  let b16 := decide (H.Adj 1 6); let b26 := decide (H.Adj 2 6)
  let b46 := decide (H.Adj 4 6); let b56 := decide (H.Adj 5 6)
  let m1 := (if b12 then 1 else 0) + (if b14 then 2 else 0) + (if b15 then 4 else 0) +
            (if b24 then 8 else 0) + (if b25 then 16 else 0) + (if b45 then 32 else 0)
  let m2 := (if b13 then 1 else 0) + (if b23 then 2 else 0) + (if b34 then 4 else 0) +
            (if b35 then 8 else 0)
  let m3 := (if b16 then 1 else 0) + (if b26 then 2 else 0) + (if b46 then 4 else 0) +
            (if b56 then 8 else 0)
  have hpack1 : m1 < 64 ∧ bit m1 0 = b12 ∧ bit m1 1 = b14 ∧ bit m1 2 = b15 ∧
      bit m1 3 = b24 ∧ bit m1 4 = b25 ∧ bit m1 5 = b45 :=
    bool_bit_pack6 b12 b14 b15 b24 b25 b45
  have hpack2 : m2 < 16 ∧ bit m2 0 = b13 ∧ bit m2 1 = b23 ∧ bit m2 2 = b34 ∧ bit m2 3 = b35 :=
    bool_bit_pack4 b13 b23 b34 b35
  have hpack3 : m3 < 16 ∧ bit m3 0 = b16 ∧ bit m3 1 = b26 ∧ bit m3 2 = b46 ∧ bit m3 3 = b56 :=
    bool_bit_pack4 b16 b26 b46 b56
  obtain ⟨hm1, hb12, hb14, hb15, hb24, hb25, hb45⟩ := hpack1
  obtain ⟨hm2, hb13, hb23, hb34, hb35⟩ := hpack2
  obtain ⟨hm3, hb16, hb26, hb46, hb56⟩ := hpack3
  have hn30 : ¬ H.Adj 3 0 := fun h => hn03 h.symm
  have hn60 : ¬ H.Adj 6 0 := fun h => hn06 h.symm
  have hadj_eq : ∀ i j : Fin 7, pairAdj m1 m2 m3 i j = decide (H.Adj i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (simp [pairAdj, H.loopless.irrefl, h01, h02, h04, h05, hn03, hn06, h36,
               h01.symm, h02.symm, h04.symm, h05.symm, h36.symm, hn30, hn60]; done)
      | (simp [pairAdj, hb12, hb14, hb15, hb24, hb25, hb45,
               hb13, hb23, hb34, hb35, hb16, hb26, hb46, hb56,
               b12, b14, b15, b24, b25, b45, b13, b23, b34, b35, b16, b26, b46, b56,
               SimpleGraph.adj_comm]; done)
  have hcf4 : isCliqueFree4 (pairAdj m1 m2 m3) = true := by
    simp only [isCliqueFree4, List.all_eq_true, List.mem_finRange, true_implies]
    intro a b
    by_cases hab : (decide (a.val < b.val) && pairAdj m1 m2 m3 a b) = true
    · simp only [hab, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.all_eq_true, List.mem_finRange, true_implies]
      intro c
      by_cases hac : (decide (b.val < c.val) && pairAdj m1 m2 m3 a c && pairAdj m1 m2 m3 b c) = true
      · simp only [hac, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          List.all_eq_true, List.mem_finRange, true_implies]
        intro d
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt]
        by_contra hnot
        push Not at hnot
        simp only [Bool.and_eq_true, decide_eq_true_eq, hadj_eq] at hab hac
        have hlt_ab := hab.1; have hlt_bc := hac.1.1; have hlt_cd : c.val < d.val := by omega
        have had := of_decide_eq_true (by rw [← hadj_eq]; exact Bool.eq_true_of_not_eq_false hnot.1.1.2)
        have hbd := of_decide_eq_true (by rw [← hadj_eq]; exact Bool.eq_true_of_not_eq_false hnot.1.2)
        have hcd := of_decide_eq_true (by rw [← hadj_eq]; exact Bool.eq_true_of_not_eq_false hnot.2)
        have hab' := hab.2; have hac' := hac.1.2; have hbc' := hac.2
        have hne_ab : a ≠ b := fun h => by subst h; omega
        have hne_ac : a ≠ c := fun h => by subst h; omega
        have hne_ad : a ≠ d := fun h => by subst h; omega
        have hne_bc : b ≠ c := fun h => by subst h; omega
        have hne_bd : b ≠ d := fun h => by subst h; omega
        have hne_cd : c ≠ d := fun h => by subst h; omega
        apply h4 {a, b, c, d}
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hab'
          · exact hac'
          · exact had
          · exact hab'.symm
          · exact absurd rfl hxy
          · exact hbc'
          · exact hbd
          · exact hac'.symm
          · exact hbc'.symm
          · exact absurd rfl hxy
          · exact hcd
          · exact had.symm
          · exact hbd.symm
          · exact hcd.symm
          · exact absurd rfl hxy
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using hne_cd
          · simp [hne_bc, hne_bd]
          · simp [hne_ab, hne_ac, hne_ad]
      · simp only [Bool.eq_false_iff.mpr hac, Bool.not_false, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hab, Bool.not_false, ↓reduceIte]
  have hccf3 : isComplCliqueFree3 (pairAdj m1 m2 m3) = true := by
    simp only [isComplCliqueFree3, List.all_eq_true, List.mem_finRange, true_implies]
    intro a b
    by_cases hab : (decide (a.val < b.val) && !pairAdj m1 m2 m3 a b) = true
    · simp only [hab, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.all_eq_true, List.mem_finRange, true_implies]
      intro c
      by_contra hnot
      simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true,
        decide_eq_true_eq, hadj_eq, decide_eq_false_iff_not] at hnot
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hadj_eq,
        decide_eq_false_iff_not] at hab
      have hlt_ab := hab.1; have hlt_bc := hnot.1.1
      have hne_ab : a ≠ b := fun h => by subst h; omega
      have hne_ac : a ≠ c := fun h => by subst h; omega
      have hne_bc : b ≠ c := fun h => by subst h; omega
      apply h3 {a, b, c}
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact ⟨hne_ab, hab.2⟩
        · exact ⟨hne_ac, hnot.1.2⟩
        · exact ⟨hne_ab.symm, fun h => hab.2 h.symm⟩
        · exact absurd rfl hxy
        · exact ⟨hne_bc, hnot.2⟩
        · exact ⟨hne_ac.symm, fun h => hnot.1.2 h.symm⟩
        · exact ⟨hne_bc.symm, fun h => hnot.2 h.symm⟩
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hne_bc
        · simp [hne_ab, hne_ac]
    · simp only [Bool.eq_false_iff.mpr hab, Bool.not_false, ↓reduceIte]
  have hok1 : okM1 m1 = true := by
    have htri : ∀ x y z : Fin 7, x ≠ y → x ≠ z → y ≠ z → H.Adj 0 x → H.Adj 0 y → H.Adj 0 z →
        ¬ (H.Adj x y ∧ H.Adj x z ∧ H.Adj y z) := by
      intro x y z hxy hxz hyz h0x h0y h0z ⟨h1, h2, h3'⟩
      apply h4 {0, x, y, z}
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact absurd rfl hab
        · exact h0x
        · exact h0y
        · exact h0z
        · exact h0x.symm
        · exact absurd rfl hab
        · exact h1
        · exact h2
        · exact h0y.symm
        · exact h1.symm
        · exact absurd rfl hab
        · exact h3'
        · exact h0z.symm
        · exact h2.symm
        · exact h3'.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hyz
        · simp [hxy, hxz]
        · simp [h0x.ne, h0y.ne, h0z.ne]
    have hind : ∀ x y z : Fin 7, x ≠ y → x ≠ z → y ≠ z →
        H.Adj x y ∨ H.Adj x z ∨ H.Adj y z := by
      intro x y z hxy hxz hyz
      by_contra hnot
      push Not at hnot
      apply h3 {x, y, z}
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact ⟨hxy, hnot.1⟩
        · exact ⟨hxz, hnot.2.1⟩
        · exact ⟨hxy.symm, fun h => hnot.1 h.symm⟩
        · exact absurd rfl hab
        · exact ⟨hyz, hnot.2.2⟩
        · exact ⟨hxz.symm, fun h => hnot.2.1 h.symm⟩
        · exact ⟨hyz.symm, fun h => hnot.2.2 h.symm⟩
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hyz
        · simp [hxy, hxz]
    simp only [okM1, hb12, hb14, hb15, hb24, hb25, hb45]
    have t1 := htri 1 2 4 (by decide) (by decide) (by decide) h01 h02 h04
    have t2 := htri 1 2 5 (by decide) (by decide) (by decide) h01 h02 h05
    have t3 := htri 1 4 5 (by decide) (by decide) (by decide) h01 h04 h05
    have t4 := htri 2 4 5 (by decide) (by decide) (by decide) h02 h04 h05
    have i1 := hind 1 2 4 (by decide) (by decide) (by decide)
    have i2 := hind 1 2 5 (by decide) (by decide) (by decide)
    have i3 := hind 1 4 5 (by decide) (by decide) (by decide)
    have i4 := hind 2 4 5 (by decide) (by decide) (by decide)
    exact okM1_of_props b12 b14 b15 b24 b25 b45
      (by simpa [b12, b14, b24] using t1)
      (by simpa [b12, b15, b25] using t2)
      (by simpa [b14, b15, b45] using t3)
      (by simpa [b24, b25, b45] using t4)
      (by simpa [b12, b14, b24] using i1)
      (by simpa [b12, b15, b25] using i2)
      (by simpa [b14, b15, b45] using i3)
      (by simpa [b24, b25, b45] using i4)
  have hside_gen : ∀ (v : Fin 7) (mv : ℕ), ¬ H.Adj 0 v → v ≠ 0 →
      bit mv 0 = decide (H.Adj 1 v) → bit mv 1 = decide (H.Adj 2 v) →
      bit mv 2 = decide (H.Adj 4 v) → bit mv 3 = decide (H.Adj 5 v) →
      v ≠ 1 → v ≠ 2 → v ≠ 4 → v ≠ 5 →
      okSide m1 mv = true := by
    intro v mv hn0v hv0 hv1 hv2 hv4 hv5 hne1 hne2 hne4 hne5
    have hclq := nonNeigh_isClique h3 v
    have hcnt3 : (Finset.univ.filter (fun u : Fin 7 => u ≠ v ∧ ¬ H.Adj v u)).card ≤ 3 :=
      card_clique_le_three h4 hclq
    have h0mem : (0 : Fin 7) ∈ Finset.univ.filter (fun u : Fin 7 => u ≠ v ∧ ¬ H.Adj v u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0.symm, fun h => hn0v h.symm⟩
    have hsub : (({1, 2, 4, 5} : Finset (Fin 7)).filter (fun u => ¬ H.Adj u v)).card ≤ 2 := by
      have hs : insert 0 (({1, 2, 4, 5} : Finset (Fin 7)).filter (fun u => ¬ H.Adj u v)) ⊆
          Finset.univ.filter (fun u : Fin 7 => u ≠ v ∧ ¬ H.Adj v u) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact h0mem
        · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu'
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun h => hu'.2 h.symm⟩
          rcases hu'.1 with rfl | rfl | rfl | rfl
          · exact hne1.symm
          · exact hne2.symm
          · exact hne4.symm
          · exact hne5.symm
      have h0not : (0 : Fin 7) ∉ ({1, 2, 4, 5} : Finset (Fin 7)).filter (fun u => ¬ H.Adj u v) := by
        simp
      have hc := Finset.card_le_card hs
      rw [Finset.card_insert_of_notMem h0not] at hc
      omega
    have hpair : ∀ x y : Fin 7, x ≠ y → x ≠ v → y ≠ v → ¬ H.Adj x v → ¬ H.Adj y v → H.Adj x y := by
      intro x y hxy hxv hyv hnx hny
      exact hclq
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, fun h => hnx h.symm⟩))
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv, fun h => hny h.symm⟩))
        hxy
    have hcard_eq :
        (if ¬ H.Adj 1 v then 1 else 0) + (if ¬ H.Adj 2 v then 1 else 0) +
        (if ¬ H.Adj 4 v then 1 else 0) + (if ¬ H.Adj 5 v then 1 else 0) =
        (({1, 2, 4, 5} : Finset (Fin 7)).filter (fun u => ¬ H.Adj u v)).card := by
      rw [Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      by_cases c1 : H.Adj 1 v <;> by_cases c2 : H.Adj 2 v <;>
        by_cases c4 : H.Adj 4 v <;> by_cases c5 : H.Adj 5 v <;> simp [c1, c2, c4, c5]
    simp only [okSide, hv1, hv2, hv4, hv5, hb12, hb14, hb15, hb24, hb25, hb45,
      b12, b14, b15, b24, b25, b45, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · omega
    · by_cases h1 : H.Adj 1 v <;> by_cases h2 : H.Adj 2 v <;> simp [h1, h2]
      exact hpair 1 2 (by decide) hne1.symm hne2.symm h1 h2
    · by_cases h1 : H.Adj 1 v <;> by_cases h4' : H.Adj 4 v <;> simp [h1, h4']
      exact hpair 1 4 (by decide) hne1.symm hne4.symm h1 h4'
    · by_cases h1 : H.Adj 1 v <;> by_cases h5' : H.Adj 5 v <;> simp [h1, h5']
      exact hpair 1 5 (by decide) hne1.symm hne5.symm h1 h5'
    · by_cases h2 : H.Adj 2 v <;> by_cases h4' : H.Adj 4 v <;> simp [h2, h4']
      exact hpair 2 4 (by decide) hne2.symm hne4.symm h2 h4'
    · by_cases h2 : H.Adj 2 v <;> by_cases h5' : H.Adj 5 v <;> simp [h2, h5']
      exact hpair 2 5 (by decide) hne2.symm hne5.symm h2 h5'
    · by_cases h4' : H.Adj 4 v <;> by_cases h5' : H.Adj 5 v <;> simp [h4', h5']
      exact hpair 4 5 (by decide) hne4.symm hne5.symm h4' h5'
  have hok2 : okSide m1 m2 = true :=
    hside_gen 3 m2 hn03 (by decide) hb13 hb23
      (by rw [hb34]; simp [b34, SimpleGraph.adj_comm])
      (by rw [hb35]; simp [b35, SimpleGraph.adj_comm])
      (by decide) (by decide) (by decide) (by decide)
  have hok3 : okSide m1 m3 = true :=
    hside_gen 6 m3 hn06 (by decide) hb16 hb26 hb46 hb56
      (by decide) (by decide) (by decide) (by decide)
  have hcheck := checkAllCanonical_true
  simp only [checkAllCanonical, List.all_eq_true, List.mem_range] at hcheck
  have hstep := hcheck m1 hm1
  simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
    List.mem_range] at hstep
  have hstep2 := hstep m2 hm2
  simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
    List.mem_range] at hstep2
  have hstep3 := hstep2 m3 hm3
  simp only [hok3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcf4, hccf3,
    Bool.and_self, Bool.not_true, Bool.false_or] at hstep3
  have hirr : ∀ x, pairAdj m1 m2 m3 x x = false := by
    intro x
    rw [hadj_eq]
    simp [H.loopless]
  obtain ⟨p, hp⟩ := hasSpindle_spec hirr hstep3
  simp only [hadj_eq, decide_eq_true_eq] at hp
  exact ⟨p, hp⟩

end Erdos813MoserSpindle

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R1_H1_R1.H1 := by
  classical
  intro H h4 h3
  obtain ⟨v0, hv0⟩ := Erdos813MoserSpindle.exists_deg_four h4 h3
  let N := H.neighborFinset v0
  let M := Finset.univ.filter (fun u : Fin 7 => u ≠ v0 ∧ ¬ H.Adj v0 u)
  have hMcard : M.card = 2 := by
    have hunion : N ∪ M = Finset.univ.erase v0 := by
      ext u
      simp only [Finset.mem_union, N, SimpleGraph.mem_neighborFinset, M, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact h.ne'
        · exact hne
      · intro hne
        by_cases h : H.Adj v0 u
        · exact Or.inl h
        · exact Or.inr ⟨hne, h⟩
    have hdisj : Disjoint N M := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [N, SimpleGraph.mem_neighborFinset] at hu1
      simp only [M, Finset.mem_filter] at hu2
      exact hu2.2.2 hu1
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v0), hv0] at hcard
    simp at hcard
    omega
  let eN : Fin 4 ≃ N := (finCongr hv0.symm).trans N.equivFin.symm
  let eM : Fin 2 ≃ M := (finCongr hMcard.symm).trans M.equivFin.symm
  let g : Fin 7 → Fin 7 := ![v0, (eN 0).1, (eN 1).1, (eM 0).1, (eN 2).1, (eN 3).1, (eM 1).1]
  have hN_ne_v0 : ∀ k : Fin 4, (eN k).1 ≠ v0 := fun k =>
    ((H.mem_neighborFinset v0 _).mp (eN k).2).ne'
  have hM_ne_v0 : ∀ k : Fin 2, (eM k).1 ≠ v0 := fun k =>
    (Finset.mem_filter.mp (eM k).2).2.1
  have hM_not_N : ∀ k : Fin 2, (eM k).1 ∉ N := fun k h =>
    (Finset.mem_filter.mp (eM k).2).2.2 ((H.mem_neighborFinset v0 _).mp h)
  let idxN : Fin 4 → Fin 7 := ![1, 2, 4, 5]
  let idxM : Fin 2 → Fin 7 := ![3, 6]
  let gInv : Fin 7 → Fin 7 := fun u =>
    if u = v0 then 0
    else if hN : u ∈ N then idxN (eN.symm ⟨u, hN⟩)
    else if hM : u ∈ M then idxM (eM.symm ⟨u, hM⟩)
    else 0
  have hg_left : Function.LeftInverse gInv g := by
    intro i
    fin_cases i
    · simp [g, gInv]
    · have h1 : (eN 0).1 ≠ v0 := hN_ne_v0 0
      have h2 : (eN 0).1 ∈ N := (eN 0).2
      simp [g, gInv, h1, h2, idxN]
    · have h1 : (eN 1).1 ≠ v0 := hN_ne_v0 1
      have h2 : (eN 1).1 ∈ N := (eN 1).2
      simp [g, gInv, h1, h2, idxN]
    · have h1 : (eM 0).1 ≠ v0 := hM_ne_v0 0
      have h2 : (eM 0).1 ∉ N := hM_not_N 0
      have h3' : (eM 0).1 ∈ M := (eM 0).2
      simp [g, gInv, h1, h2, h3', idxM]
    · have h1 : (eN 2).1 ≠ v0 := hN_ne_v0 2
      have h2 : (eN 2).1 ∈ N := (eN 2).2
      simp [g, gInv, h1, h2, idxN]
    · have h1 : (eN 3).1 ≠ v0 := hN_ne_v0 3
      have h2 : (eN 3).1 ∈ N := (eN 3).2
      simp [g, gInv, h1, h2, idxN]
    · have h1 : (eM 1).1 ≠ v0 := hM_ne_v0 1
      have h2 : (eM 1).1 ∉ N := hM_not_N 1
      have h3' : (eM 1).1 ∈ M := (eM 1).2
      simp [g, gInv, h1, h2, h3', idxM]
  have hg_inj : Function.Injective g := hg_left.injective
  let q : Equiv.Perm (Fin 7) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  let H' : SimpleGraph (Fin 7) := H.comap q.toEmbedding
  have h4' : H'.CliqueFree 4 := by
    intro s hs
    apply h4 (s.map q.toEmbedding)
    refine ⟨?_, by rw [Finset.card_map]; exact hs.card_eq⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hs.isClique ha hb (fun h => hxy (congrArg q h))
  have h3' : H'ᶜ.CliqueFree 3 := by
    intro s hs
    apply h3 (s.map q.toEmbedding)
    refine ⟨?_, by rw [Finset.card_map]; exact hs.card_eq⟩
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg q h)
    have hc := hs.isClique ha hb hab
    exact ⟨hxy, hc.2⟩
  have h01 : H'.Adj 0 1 := (H.mem_neighborFinset v0 _).mp (eN 0).2
  have h02 : H'.Adj 0 2 := (H.mem_neighborFinset v0 _).mp (eN 1).2
  have h04 : H'.Adj 0 4 := (H.mem_neighborFinset v0 _).mp (eN 2).2
  have h05 : H'.Adj 0 5 := (H.mem_neighborFinset v0 _).mp (eN 3).2
  have hn03 : ¬ H'.Adj 0 3 := (Finset.mem_filter.mp (eM 0).2).2.2
  have hn06 : ¬ H'.Adj 0 6 := (Finset.mem_filter.mp (eM 1).2).2.2
  obtain ⟨p, hp⟩ := Erdos813MoserSpindle.canonical_has_spindle H' h4' h3' h01 h02 h04 h05 hn03 hn06
  exact ⟨p.trans q, hp⟩
