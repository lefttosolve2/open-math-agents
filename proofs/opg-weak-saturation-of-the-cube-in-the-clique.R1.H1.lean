import OMAReductions.R_opg_weak_saturation_of_the_cube_in_the_clique_R1
import Mathlib

/-!
# opg-weak-saturation-of-the-cube-in-the-clique.R1.H1: Upper bound `wsat(K_n, Q_3) ≤ proposedValue n`

Constructs, for every `n ≥ 8`, a weakly `Q_3`-saturated graph on `Fin n` with exactly
`proposedValue n` edges:
1. For `n ∈ {8, 9, 10, 11, 12}` (`15, 16, 18, 19, 21` edges), explicit seed graphs and
   step-by-step `Q_3`-completion certificates verified by a sound computable checker (`decide`).
2. For `n ≥ 13`, the face-gadget induction `n - 4 → n` (`n - 4 ≥ 9`), adding 4 vertices
   `{a, b, c, d}` with 7 edges (4-cycle `a-b-c-d-a` plus matching `a-0, b-1, c-2`) and proving
   weak `Q_3`-saturation to `K_n` with `proposedValue (m + 4) = proposedValue m + 7`.
-/

namespace OMA.Proof_opg_wsat_Q3_R1_H1

open OMA.S_opg_weak_saturation_of_the_cube_in_the_clique

/-- Reflexive-transitive closure of `IsCubeCompletingStep`. -/
private def CubeReach {n : ℕ} (G H : SimpleGraph (Fin n)) : Prop :=
  ∃ (steps : ℕ) (stage : Fin (steps + 1) → SimpleGraph (Fin n)),
    stage 0 = G ∧ stage (Fin.last steps) = H ∧
      ∀ i : Fin steps, IsCubeCompletingStep (stage i.castSucc) (stage i.succ)

private lemma cubeReach_refl {n : ℕ} (G : SimpleGraph (Fin n)) : CubeReach G G :=
  ⟨0, fun _ => G, rfl, rfl, fun i => i.elim0⟩

private lemma cubeReach_single {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : IsCubeCompletingStep G H) : CubeReach G H :=
  ⟨1, ![G, H], rfl, rfl, fun i => by fin_cases i; exact h⟩

private lemma cubeReach_trans {n : ℕ} {G H K : SimpleGraph (Fin n)}
    (h1 : CubeReach G H) (h2 : CubeReach H K) : CubeReach G K := by
  obtain ⟨s1, st1, h10, h1l, hs1⟩ := h1
  obtain ⟨s2, st2, h20, h2l, hs2⟩ := h2
  refine ⟨s1 + s2, fun i =>
    if hi : i.1 ≤ s1 then st1 ⟨i.1, by omega⟩ else st2 ⟨i.1 - s1, by omega⟩, ?_, ?_, ?_⟩
  · simp [h10]
  · dsimp only [Fin.last]
    split_ifs with h
    · have hs20 : s2 = 0 := by omega
      subst hs20
      have : (⟨s1 + 0, by omega⟩ : Fin (s1 + 1)) = Fin.last s1 := Fin.ext (by simp)
      rw [this, h1l, ← h20]
      exact h2l
    · have : (⟨s1 + s2 - s1, by omega⟩ : Fin (s2 + 1)) = Fin.last s2 := Fin.ext (by simp)
      rw [this, h2l]
  · intro i
    by_cases hi : i.1 < s1
    · have hlt1 : i.castSucc.1 ≤ s1 := by simp; omega
      have hlt2 : i.succ.1 ≤ s1 := by simp; omega
      dsimp only
      rw [dif_pos hlt1, dif_pos hlt2]
      exact hs1 ⟨i.1, hi⟩
    · by_cases heq : i.1 = s1
      · have hlt1 : i.castSucc.1 ≤ s1 := by simp; omega
        have hlt2 : ¬ i.succ.1 ≤ s1 := by simp; omega
        dsimp only
        rw [dif_pos hlt1, dif_neg hlt2]
        have he1 : (⟨i.castSucc.1, by omega⟩ : Fin (s1 + 1)) = Fin.last s1 := Fin.ext (by simp [heq])
        have he2 : (⟨i.succ.1 - s1, by omega⟩ : Fin (s2 + 1)) = (⟨0, by omega⟩ : Fin s2).succ :=
          Fin.ext (by simp [heq])
        rw [he1, h1l, ← h20, he2]
        exact hs2 ⟨0, by omega⟩
      · have hlt1 : ¬ i.castSucc.1 ≤ s1 := by simp; omega
        have hlt2 : ¬ i.succ.1 ≤ s1 := by simp; omega
        dsimp only
        rw [dif_neg hlt1, dif_neg hlt2]
        have hstep := hs2 ⟨i.1 - s1, by omega⟩
        have he1 : (⟨i.castSucc.1 - s1, by omega⟩ : Fin (s2 + 1)) = (⟨i.1 - s1, by omega⟩ : Fin s2).castSucc :=
          Fin.ext (by simp)
        have he2 : (⟨i.succ.1 - s1, by omega⟩ : Fin (s2 + 1)) = (⟨i.1 - s1, by omega⟩ : Fin s2).succ :=
          Fin.ext (by simp; omega)
        rw [he1, he2]
        exact hstep

/-- Add a single undirected edge `(a, b)` to a graph `G`. -/
private def addEdge {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)
  symm := ⟨fun u v h => by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact h.ne rfl
    · exact hab h
    · exact hab h.symm⟩

/-- Bijection between `CubeVertex` (`Fin 3 → Bool`) and `Fin 8`. -/
private def cubeToFin8 : CubeVertex ≃ Fin 8 where
  toFun x := ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0), by
    split_ifs <;> omega⟩
  invFun k i := Nat.testBit k.1 i.1
  left_inv := by decide
  right_inv := by decide

/-- Adjacency predicate on `Fin 8` corresponding to `cube`. -/
private def cubeIdxAdj (i j : Fin 8) : Bool :=
  (i.1 ^^^ j.1 == 1) || (i.1 ^^^ j.1 == 2) || (i.1 ^^^ j.1 == 4)

private lemma cube_adj_iff (x y : CubeVertex) :
    cube.Adj x y ↔ cubeIdxAdj (cubeToFin8 x) (cubeToFin8 y) = true := by
  have h : ∀ x y : CubeVertex,
      (x ≠ y ∧ ((∃ i : Fin 3, x i ≠ y i ∧ ∀ j : Fin 3, x j ≠ y j → j = i) ∨
                (∃ i : Fin 3, y i ≠ x i ∧ ∀ j : Fin 3, y j ≠ x j → j = i))) ↔
      cubeIdxAdj (cubeToFin8 x) (cubeToFin8 y) = true := by decide
  simpa [cube, SimpleGraph.fromRel_adj, ExistsUnique] using h x y

private lemma cubeIdxAdj_01 : cubeIdxAdj 0 1 = true := by decide

/-- If `G` contains all 11 edges of a `Q_3` embedding `v : Fin 8 → Fin n` other than `(v 0, v 1)`,
then `CubeReach G (addEdge G (v 0) (v 1) _)`. -/
private lemma cubeReach_addEdge_of_cube {n : ℕ} (G : SimpleGraph (Fin n))
    (a b : Fin n) (hab : a ≠ b)
    (v : Fin 8 → Fin n) (hv_inj : Function.Injective v)
    (hv0 : v 0 = a) (hv1 : v 1 = b)
    (hother : ∀ (x y : Fin 8), cubeIdxAdj x y = true →
      ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) → G.Adj (v x) (v y)) :
    CubeReach G (addEdge G a b hab) := by
  by_cases hadj : G.Adj a b
  · have heq : addEdge G a b hab = G := by
      ext u w
      simp only [addEdge]
      constructor
      · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h
        · exact hadj
        · exact hadj.symm
      · exact Or.inl
    rw [heq]
    exact cubeReach_refl G
  · refine cubeReach_single ⟨a, b, hab, hadj, fun u w => Iff.rfl, ?_⟩
    let f : CubeVertex ↪ Fin n :=
      ⟨fun x => v (cubeToFin8 x), fun x y h => cubeToFin8.injective (hv_inj h)⟩
    refine ⟨f, ?_, cubeToFin8.symm 0, cubeToFin8.symm 1, ?_, ?_, ?_⟩
    · intro x y hxy
      have hidx : cubeIdxAdj (cubeToFin8 x) (cubeToFin8 y) = true := (cube_adj_iff x y).mp hxy
      by_cases h01 : (cubeToFin8 x = 0 ∧ cubeToFin8 y = 1) ∨ (cubeToFin8 x = 1 ∧ cubeToFin8 y = 0)
      · rcases h01 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inr (Or.inl ⟨by change v (cubeToFin8 x) = a; rw [hx, hv0],
            by change v (cubeToFin8 y) = b; rw [hy, hv1]⟩)
        · exact Or.inr (Or.inr ⟨by change v (cubeToFin8 x) = b; rw [hx, hv1],
            by change v (cubeToFin8 y) = a; rw [hy, hv0]⟩)
      · exact Or.inl (hother (cubeToFin8 x) (cubeToFin8 y) hidx h01)
    · rw [cube_adj_iff]
      simp [cubeIdxAdj_01]
    · change v (cubeToFin8 (cubeToFin8.symm 0)) = a; simp [hv0]
    · change v (cubeToFin8 (cubeToFin8.symm 1)) = b; simp [hv1]

/-! ### Part 1: Sound computable certificate checker for seed orders `n = 8..12` -/

private def hasEdge (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private lemma hasEdge_symm (E : List (ℕ × ℕ)) (u v : ℕ) : hasEdge E u v = hasEdge E v u := by
  unfold hasEdge
  induction E with
  | nil => rfl
  | cons e es ih => simp only [List.any_cons, ih]; cases e.1 == u <;> cases e.2 == v <;> cases e.1 == v <;> cases e.2 == u <;> rfl

private lemma hasEdge_cons (a b : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) :
    hasEdge ((a, b) :: E) u v = true ↔
      hasEdge E u v = true ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  simp only [hasEdge, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  tauto

private def graphOf (n : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ hasEdge E u.1 v.1 = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hasEdge_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def cubeOtherEdges : List (ℕ × ℕ) :=
  [(0, 2), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]

private def checkStep (n : ℕ) (E : List (ℕ × ℕ)) (st : ℕ × ℕ × List ℕ) : Bool :=
  let a := st.1
  let b := st.2.1
  let f := st.2.2
  decide (a < b ∧ b < n) &&
  !hasEdge E a b &&
  decide (f.length = 8) &&
  f.all (fun x => decide (x < n)) &&
  (List.finRange 8).all (fun i => (List.finRange 8).all (fun j => decide (i = j) || decide (f[i.1]! ≠ f[j.1]!))) &&
  decide (f[0]! = a ∧ f[1]! = b) &&
  cubeOtherEdges.all (fun p => hasEdge E (f[p.1]!) (f[p.2]!))

private def checkSteps (n : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × List ℕ) → Bool
  | E, [] =>
      (List.finRange n).all fun u =>
        (List.finRange n).all fun v =>
          decide (u = v) || hasEdge E u.1 v.1
  | E, st :: rest =>
      checkStep n E st && checkSteps n ((st.1, st.2.1) :: E) rest

private def checkInit (n : ℕ) (init : List (ℕ × ℕ)) : Bool :=
  init.all (fun e => decide (e.1 < e.2 ∧ e.2 < n)) &&
  (List.finRange init.length).all (fun i =>
    (List.finRange init.length).all (fun j => decide (i = j) || decide (init[i.1]! ≠ init[j.1]!)))

private lemma cubeIdxAdj_mem_other (x y : Fin 8) (hxy : cubeIdxAdj x y = true)
    (hne : ¬ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))) :
    (x.1, y.1) ∈ cubeOtherEdges ∨ (y.1, x.1) ∈ cubeOtherEdges := by
  revert x y hxy hne
  decide

private lemma checkSteps_sound (n : ℕ) (steps : List (ℕ × ℕ × List ℕ)) :
    ∀ E : List (ℕ × ℕ), checkSteps n E steps = true → CubeReach (graphOf n E) ⊤ := by
  induction steps with
  | nil =>
    intro E hE
    have htop : graphOf n E = ⊤ := by
      ext u v
      simp only [graphOf, SimpleGraph.top_adj]
      constructor
      · exact fun h => h.1
      · intro huv
        refine ⟨huv, ?_⟩
        simp only [checkSteps, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
          decide_eq_true_eq] at hE
        exact (hE u trivial v trivial).resolve_left huv
    rw [htop]
    exact cubeReach_refl ⊤
  | cons st rest ih =>
    intro E hE
    simp only [checkSteps, Bool.and_eq_true] at hE
    obtain ⟨hst, hrest⟩ := hE
    rcases st with ⟨a, b, f⟩
    simp only [checkStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      List.all_eq_true, List.mem_finRange, Bool.or_eq_true] at hst
    obtain ⟨⟨⟨⟨⟨⟨⟨hab_lt, hb_lt⟩, hno⟩, hflen⟩, hflt⟩, hfinj⟩, ⟨hf0, hf1⟩⟩, hother⟩ := hst
    let a' : Fin n := ⟨a, by omega⟩
    let b' : Fin n := ⟨b, hb_lt⟩
    have ha'b' : a' ≠ b' := fun h => by have := congrArg Fin.val h; dsimp [a', b'] at this; omega
    let v : Fin 8 → Fin n := fun i => ⟨f[i.1]!, by
      have hi : i.1 < f.length := by omega
      have hmem : f[i.1]! ∈ f := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact List.getElem_mem hi
      exact hflt _ hmem⟩
    have hv_inj : Function.Injective v := by
      intro i j h
      by_contra hne
      have hval : f[i.1]! = f[j.1]! := congrArg Fin.val h
      exact (hfinj i trivial j trivial).resolve_left hne hval
    have hv0 : v 0 = a' := Fin.ext hf0
    have hv1 : v 1 = b' := Fin.ext hf1
    have hstep_reach : CubeReach (graphOf n E) (addEdge (graphOf n E) a' b' ha'b') := by
      refine cubeReach_addEdge_of_cube (graphOf n E) a' b' ha'b' v hv_inj hv0 hv1 ?_
      intro x y hxy hnot01
      have hxy_ne : x ≠ y := by
        intro heq; subst heq; revert x hxy; decide
      refine ⟨hv_inj.ne hxy_ne, ?_⟩
      rcases cubeIdxAdj_mem_other x y hxy hnot01 with hmem | hmem
      · exact hother _ hmem
      · rw [hasEdge_symm]; exact hother _ hmem
    have hgraph_eq : addEdge (graphOf n E) a' b' ha'b' = graphOf n ((a, b) :: E) := by
      ext u w
      simp only [addEdge, graphOf, hasEdge_cons]
      constructor
      · rintro (⟨hne, he⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hne, Or.inl he⟩
        · exact ⟨ha'b', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · exact ⟨ha'b'.symm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · rintro ⟨hne, he | ⟨hu, hw⟩ | ⟨hu, hw⟩⟩
        · exact Or.inl ⟨hne, he⟩
        · exact Or.inr (Or.inl ⟨Fin.ext hu, Fin.ext hw⟩)
        · exact Or.inr (Or.inr ⟨Fin.ext hu, Fin.ext hw⟩)
    rw [hgraph_eq] at hstep_reach
    exact cubeReach_trans hstep_reach (ih ((a, b) :: E) hrest)

private lemma checkInit_card (n : ℕ) (init : List (ℕ × ℕ)) (hinit : checkInit n init = true) :
    (graphOf n init).edgeSet.ncard = init.length := by
  classical
  simp only [checkInit, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    Bool.or_eq_true, decide_eq_true_eq] at hinit
  obtain ⟨hbounds, hnodup_idx⟩ := hinit
  have hnodup : init.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    by_contra hne
    have h1 : init[i.1]! = init.get i := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem i.2]; rfl
    have h2 : init[j.1]! = init.get j := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem j.2]; rfl
    exact (hnodup_idx i trivial j trivial).resolve_left hne (h1.trans (hij.trans h2.symm))
  rw [Set.ncard_eq_toFinset_card']
  have hto : (graphOf n init).edgeSet.toFinset = (graphOf n init).edgeFinset := by
    ext e; simp [SimpleGraph.mem_edgeFinset]
  rw [hto]
  have hcard_list : init.toFinset.card = init.length := List.toFinset_card_of_nodup hnodup
  rw [← hcard_list]
  refine (Finset.card_bij (fun e he =>
      let h := hbounds e (List.mem_toFinset.mp he)
      s((⟨e.1, by omega⟩ : Fin n), (⟨e.2, h.2⟩ : Fin n))) ?_ ?_ ?_).symm
  · intro e he
    have h := hbounds e (List.mem_toFinset.mp he)
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨fun hEq => by have := congrArg Fin.val hEq; dsimp at this; omega, ?_⟩
    simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨e, List.mem_toFinset.mp he, Or.inl ⟨rfl, rfl⟩⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := hbounds e₁ (List.mem_toFinset.mp he₁)
    have h2 := hbounds e₂ (List.mem_toFinset.mp he₂)
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
    · have ha' := congrArg Fin.val ha
      have hb' := congrArg Fin.val hb
      dsimp at ha' hb'
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      obtain ⟨hne, hmem⟩ := he
      simp only [hasEdge, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem
      obtain ⟨p, hp, ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩⟩ := hmem
      · refine ⟨p, List.mem_toFinset.mpr hp, ?_⟩
        simp only [Sym2.eq_iff]
        exact Or.inl ⟨Fin.ext hp1, Fin.ext hp2⟩
      · refine ⟨p, List.mem_toFinset.mpr hp, ?_⟩
        simp only [Sym2.eq_iff]
        exact Or.inr ⟨Fin.ext hp1, Fin.ext hp2⟩

private lemma seed_cert_sound (n : ℕ) (init : List (ℕ × ℕ)) (steps : List (ℕ × ℕ × List ℕ))
    (h1 : checkInit n init = true) (h2 : checkSteps n init steps = true) :
    ∃ G : SimpleGraph (Fin n), IsWeaklyCubeSaturated G ∧ G.edgeSet.ncard = init.length :=
  ⟨graphOf n init, checkSteps_sound n steps init h2, checkInit_card n init h1⟩

private def seedInit8 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 7), (3, 6), (4, 5), (4, 6), (5, 7)]

private def seedSteps8 : List (ℕ × ℕ × List ℕ) := [
  (6, 7, [6, 7, 3, 1, 4, 5, 0, 2]),
  (1, 4, [1, 4, 0, 5, 3, 6, 2, 7]),
  (1, 5, [1, 5, 0, 4, 2, 7, 3, 6]),
  (2, 4, [2, 4, 0, 5, 3, 6, 1, 7]),
  (2, 6, [2, 6, 0, 3, 5, 7, 4, 1]),
  (3, 4, [3, 4, 0, 5, 2, 6, 1, 7]),
  (3, 5, [3, 5, 0, 4, 1, 7, 2, 6]),
  (3, 7, [3, 7, 0, 5, 2, 6, 1, 4]),
  (4, 7, [4, 7, 0, 5, 2, 6, 1, 3]),
  (5, 6, [5, 6, 0, 3, 1, 4, 2, 7]),
  (0, 6, [0, 6, 1, 4, 2, 5, 3, 7]),
  (0, 7, [0, 7, 1, 4, 2, 5, 3, 6]),
  (1, 6, [1, 6, 0, 4, 2, 5, 3, 7])
]

private def seedInit9 : List (ℕ × ℕ) := [(0, 1), (0, 3), (0, 4), (0, 5), (0, 7), (1, 2), (1, 4), (1, 6), (1, 8), (2, 5), (3, 4), (3, 7), (3, 8), (4, 6), (5, 7), (6, 7)]

private def seedSteps9 : List (ℕ × ℕ × List ℕ) := [
  (2, 6, [2, 6, 1, 4, 5, 7, 0, 3]),
  (5, 8, [5, 8, 2, 1, 7, 3, 6, 4]),
  (6, 8, [6, 8, 2, 5, 4, 3, 1, 0]),
  (0, 2, [0, 2, 4, 1, 7, 5, 3, 8]),
  (0, 6, [0, 6, 1, 2, 3, 7, 8, 5]),
  (0, 8, [0, 8, 2, 5, 4, 3, 6, 7]),
  (1, 3, [1, 3, 0, 7, 6, 8, 2, 5]),
  (1, 5, [1, 5, 0, 2, 3, 7, 4, 6]),
  (1, 7, [1, 7, 0, 3, 2, 6, 5, 8]),
  (2, 3, [2, 3, 0, 7, 1, 8, 4, 6]),
  (2, 4, [2, 4, 0, 3, 1, 6, 5, 7]),
  (2, 7, [2, 7, 0, 5, 1, 6, 3, 8]),
  (2, 8, [2, 8, 0, 5, 1, 6, 3, 7]),
  (3, 5, [3, 5, 0, 7, 1, 8, 2, 6]),
  (3, 6, [3, 6, 0, 7, 1, 8, 2, 5]),
  (4, 5, [4, 5, 0, 3, 1, 7, 2, 6]),
  (4, 7, [4, 7, 0, 3, 1, 5, 2, 8]),
  (4, 8, [4, 8, 0, 3, 1, 5, 2, 7]),
  (5, 6, [5, 6, 0, 3, 1, 4, 2, 7]),
  (7, 8, [7, 8, 0, 3, 1, 4, 2, 5])
]

private def seedInit10 : List (ℕ × ℕ) := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 3), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 8), (2, 9), (3, 4), (3, 9), (4, 9), (5, 9), (6, 7), (6, 9)]

private def seedSteps10 : List (ℕ × ℕ × List ℕ) := [
  (4, 7, [4, 7, 3, 1, 9, 0, 2, 6]),
  (4, 8, [4, 8, 7, 1, 9, 2, 0, 6]),
  (6, 8, [6, 8, 7, 1, 9, 2, 4, 3]),
  (7, 9, [7, 9, 1, 6, 4, 3, 8, 2]),
  (8, 9, [8, 9, 2, 6, 4, 7, 3, 1]),
  (0, 1, [0, 1, 6, 8, 9, 3, 7, 4]),
  (0, 2, [0, 2, 1, 3, 6, 8, 7, 4]),
  (0, 3, [0, 3, 2, 9, 7, 1, 6, 8]),
  (0, 4, [0, 4, 1, 7, 2, 8, 3, 9]),
  (0, 8, [0, 8, 1, 6, 4, 9, 3, 2]),
  (1, 2, [1, 2, 0, 6, 3, 9, 4, 7]),
  (1, 4, [1, 4, 0, 7, 2, 8, 3, 9]),
  (1, 5, [1, 5, 2, 0, 4, 9, 8, 6]),
  (1, 9, [1, 9, 0, 7, 2, 8, 3, 4]),
  (2, 4, [2, 4, 0, 7, 1, 8, 3, 9]),
  (2, 5, [2, 5, 0, 1, 3, 9, 4, 7]),
  (2, 7, [2, 7, 0, 4, 1, 6, 3, 9]),
  (3, 5, [3, 5, 0, 2, 1, 9, 4, 7]),
  (3, 6, [3, 6, 0, 7, 1, 8, 2, 4]),
  (3, 7, [3, 7, 0, 4, 1, 6, 2, 8]),
  (3, 8, [3, 8, 0, 4, 1, 6, 2, 7]),
  (4, 5, [4, 5, 0, 3, 1, 9, 2, 6]),
  (4, 6, [4, 6, 0, 3, 1, 7, 2, 9]),
  (5, 6, [5, 6, 0, 3, 1, 4, 2, 7]),
  (5, 7, [5, 7, 0, 3, 1, 4, 2, 6]),
  (5, 8, [5, 8, 0, 3, 1, 4, 2, 6]),
  (7, 8, [7, 8, 0, 3, 1, 4, 2, 5])
]

private def seedInit11 : List (ℕ × ℕ) := [(0, 3), (0, 5), (0, 7), (1, 2), (1, 4), (1, 6), (1, 9), (2, 3), (2, 5), (2, 6), (2, 8), (3, 6), (4, 6), (5, 7), (5, 10), (6, 7), (6, 8), (7, 9), (9, 10)]

private def seedSteps11 : List (ℕ × ℕ × List ℕ) := [
  (5, 9, [5, 9, 0, 7, 2, 1, 3, 6]),
  (8, 9, [8, 9, 2, 5, 6, 7, 3, 0]),
  (0, 1, [0, 1, 3, 6, 5, 9, 2, 8]),
  (0, 8, [0, 8, 3, 6, 5, 9, 2, 1]),
  (2, 7, [2, 7, 1, 9, 3, 6, 0, 8]),
  (3, 9, [3, 9, 0, 7, 2, 8, 1, 6]),
  (5, 6, [5, 6, 0, 3, 2, 7, 1, 9]),
  (4, 10, [4, 10, 1, 9, 6, 5, 2, 7]),
  (5, 8, [5, 8, 6, 2, 10, 9, 4, 1]),
  (6, 9, [6, 9, 2, 1, 5, 8, 7, 0]),
  (6, 10, [6, 10, 1, 9, 7, 5, 0, 8]),
  (7, 8, [7, 8, 0, 5, 2, 6, 1, 9]),
  (7, 10, [7, 10, 0, 5, 2, 6, 1, 9]),
  (8, 10, [8, 10, 0, 5, 2, 6, 1, 9]),
  (0, 2, [0, 2, 1, 6, 5, 7, 9, 8]),
  (0, 4, [0, 4, 1, 6, 5, 10, 2, 7]),
  (0, 6, [0, 6, 1, 9, 5, 7, 2, 8]),
  (0, 9, [0, 9, 1, 6, 5, 7, 2, 8]),
  (0, 10, [0, 10, 1, 9, 2, 5, 6, 7]),
  (1, 3, [1, 3, 0, 9, 2, 6, 5, 7]),
  (1, 5, [1, 5, 0, 6, 2, 7, 3, 9]),
  (1, 7, [1, 7, 0, 5, 2, 6, 3, 9]),
  (1, 8, [1, 8, 0, 5, 2, 6, 3, 9]),
  (1, 10, [1, 10, 0, 4, 2, 5, 3, 6]),
  (2, 4, [2, 4, 0, 6, 1, 10, 3, 9]),
  (2, 9, [2, 9, 0, 5, 1, 7, 3, 6]),
  (2, 10, [2, 10, 0, 4, 1, 5, 3, 6]),
  (3, 4, [3, 4, 0, 6, 1, 10, 2, 5]),
  (3, 5, [3, 5, 0, 6, 1, 7, 2, 8]),
  (3, 7, [3, 7, 0, 5, 1, 6, 2, 8]),
  (3, 8, [3, 8, 0, 5, 1, 6, 2, 7]),
  (3, 10, [3, 10, 0, 4, 1, 5, 2, 6]),
  (4, 5, [4, 5, 0, 3, 1, 6, 2, 7]),
  (4, 7, [4, 7, 0, 3, 1, 5, 2, 6]),
  (4, 8, [4, 8, 0, 3, 1, 5, 2, 6]),
  (4, 9, [4, 9, 0, 3, 1, 5, 2, 6])
]

private def seedInit12 : List (ℕ × ℕ) := [(0, 1), (0, 4), (0, 10), (1, 2), (1, 5), (1, 6), (2, 9), (2, 11), (3, 7), (3, 9), (4, 8), (4, 11), (5, 9), (5, 10), (6, 7), (6, 10), (6, 11), (7, 9), (7, 11), (8, 11), (10, 11)]

private def seedSteps12 : List (ℕ × ℕ × List ℕ) := [
  (7, 10, [7, 10, 9, 5, 11, 6, 2, 1]),
  (0, 9, [0, 9, 1, 2, 10, 7, 6, 11]),
  (0, 11, [0, 11, 1, 6, 9, 7, 5, 10]),
  (1, 7, [1, 7, 2, 11, 5, 10, 9, 0]),
  (2, 10, [2, 10, 1, 6, 9, 7, 0, 11]),
  (5, 11, [5, 11, 1, 2, 9, 7, 0, 10]),
  (6, 9, [6, 9, 1, 2, 10, 5, 0, 11]),
  (3, 4, [3, 4, 7, 11, 9, 0, 6, 10]),
  (3, 6, [3, 6, 4, 11, 9, 7, 0, 10]),
  (4, 5, [4, 5, 3, 9, 11, 10, 6, 7]),
  (4, 6, [4, 6, 0, 9, 5, 10, 1, 2]),
  (4, 7, [4, 7, 0, 9, 5, 10, 1, 2]),
  (4, 9, [4, 9, 3, 7, 11, 0, 6, 1]),
  (4, 10, [4, 10, 0, 11, 3, 6, 9, 7]),
  (5, 6, [5, 6, 1, 7, 4, 3, 0, 9]),
  (5, 7, [5, 7, 1, 6, 4, 3, 0, 9]),
  (5, 8, [5, 8, 6, 4, 7, 11, 1, 0]),
  (6, 8, [6, 8, 1, 5, 3, 4, 7, 9]),
  (7, 8, [7, 8, 1, 5, 3, 4, 6, 9]),
  (8, 9, [8, 9, 4, 0, 5, 7, 6, 1]),
  (8, 10, [8, 10, 4, 0, 5, 7, 6, 1]),
  (9, 10, [9, 10, 0, 4, 2, 11, 1, 5]),
  (9, 11, [9, 11, 0, 4, 2, 10, 1, 5]),
  (0, 2, [0, 2, 4, 10, 9, 11, 3, 6]),
  (0, 3, [0, 3, 1, 6, 4, 7, 5, 8]),
  (0, 5, [0, 5, 1, 7, 3, 4, 6, 8]),
  (0, 6, [0, 6, 1, 5, 3, 4, 7, 8]),
  (0, 7, [0, 7, 1, 5, 3, 4, 6, 8]),
  (0, 8, [0, 8, 1, 5, 3, 4, 6, 7]),
  (1, 3, [1, 3, 0, 4, 2, 9, 10, 5]),
  (1, 4, [1, 4, 0, 3, 2, 10, 9, 6]),
  (1, 8, [1, 8, 0, 4, 2, 10, 9, 5]),
  (1, 9, [1, 9, 0, 3, 2, 11, 10, 4]),
  (1, 10, [1, 10, 0, 4, 2, 11, 9, 5]),
  (1, 11, [1, 11, 0, 4, 2, 10, 9, 5]),
  (2, 3, [2, 3, 0, 6, 1, 7, 4, 5]),
  (2, 4, [2, 4, 0, 5, 1, 6, 3, 7]),
  (2, 5, [2, 5, 0, 4, 1, 6, 3, 7]),
  (2, 6, [2, 6, 0, 4, 1, 5, 3, 7]),
  (2, 7, [2, 7, 0, 4, 1, 5, 3, 6]),
  (2, 8, [2, 8, 0, 4, 1, 5, 3, 6]),
  (3, 5, [3, 5, 0, 4, 1, 6, 2, 7]),
  (3, 8, [3, 8, 0, 4, 1, 5, 2, 6]),
  (3, 10, [3, 10, 0, 4, 1, 5, 2, 6]),
  (3, 11, [3, 11, 0, 4, 1, 5, 2, 6])
]

private lemma seed_8 :
    ∃ G : SimpleGraph (Fin 8), IsWeaklyCubeSaturated G ∧ G.edgeSet.ncard = 15 :=
  seed_cert_sound 8 seedInit8 seedSteps8 (by decide) (by decide)

private lemma seed_9 :
    ∃ G : SimpleGraph (Fin 9), IsWeaklyCubeSaturated G ∧ G.edgeSet.ncard = 16 :=
  seed_cert_sound 9 seedInit9 seedSteps9 (by decide) (by decide)

private lemma seed_10 :
    ∃ G : SimpleGraph (Fin 10), IsWeaklyCubeSaturated G ∧ G.edgeSet.ncard = 18 :=
  seed_cert_sound 10 seedInit10 seedSteps10 (by decide) (by decide)

private lemma seed_11 :
    ∃ G : SimpleGraph (Fin 11), IsWeaklyCubeSaturated G ∧ G.edgeSet.ncard = 19 :=
  seed_cert_sound 11 seedInit11 seedSteps11 (by decide) (by decide)

private lemma seed_12 :
    ∃ G : SimpleGraph (Fin 12), IsWeaklyCubeSaturated G ∧ G.edgeSet.ncard = 21 :=
  seed_cert_sound 12 seedInit12 seedSteps12 (by decide) (by decide)

/-! ### Part 2: Face-gadget induction `n → n + 4` adding 7 edges (`n ≥ 8`) -/

private lemma cubeReach_addPrismEdge {n : ℕ} (G : SimpleGraph (Fin n))
    (p0 p1 p2 p3 q0 q1 q2 q3 : Fin n)
    (hdist : List.Nodup [p0, p1, p2, p3, q0, q1, q2, q3])
    (hp01 : G.Adj p0 p1) (hp12 : G.Adj p1 p2) (hp23 : G.Adj p2 p3) (hp30 : G.Adj p3 p0)
    (hq01 : G.Adj q0 q1) (hq12 : G.Adj q1 q2) (hq23 : G.Adj q2 q3) (hq30 : G.Adj q3 q0)
    (hm1 : G.Adj p1 q1) (hm2 : G.Adj p2 q2) (hm3 : G.Adj p3 q3)
    (h00 : p0 ≠ q0) :
    CubeReach G (addEdge G p0 q0 h00) := by
  let v : Fin 8 → Fin n := ![p0, q0, p1, q1, p3, q3, p2, q2]
  have hv_inj : Function.Injective v := by
    have hL : [p0, q0, p1, q1, p3, q3, p2, q2].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist ⊢
      tauto
    intro i j hij
    have h1 : [p0, q0, p1, q1, p3, q3, p2, q2].get (i.cast rfl) = v i := by fin_cases i <;> rfl
    have h2 : [p0, q0, p1, q1, p3, q3, p2, q2].get (j.cast rfl) = v j := by fin_cases j <;> rfl
    have := (List.Nodup.get_inj_iff hL).mp (h1.trans (hij.trans h2.symm))
    exact Fin.ext (congrArg Fin.val this)
  refine cubeReach_addEdge_of_cube G p0 q0 h00 v hv_inj rfl rfl ?_
  intro x y hxy hnot01
  fin_cases x <;> fin_cases y <;> simp [cubeIdxAdj] at hxy <;>
    try exact (hnot01 (by decide)).elim
  all_goals first
    | exact hp01 | exact hp01.symm | exact hp12 | exact hp12.symm
    | exact hp23 | exact hp23.symm | exact hp30 | exact hp30.symm
    | exact hq01 | exact hq01.symm | exact hq12 | exact hq12.symm
    | exact hq23 | exact hq23.symm | exact hq30 | exact hq30.symm
    | exact hm1 | exact hm1.symm | exact hm2 | exact hm2.symm | exact hm3 | exact hm3.symm

private lemma cubeReach_lift_gadget {n : ℕ} (G H : SimpleGraph (Fin n))
    (E : SimpleGraph (Fin (n + 4)))
    (hE : ∀ u v : Fin n, ¬ E.Adj (Fin.castAdd 4 u) (Fin.castAdd 4 v))
    (hreach : CubeReach G H) :
    CubeReach
      (SimpleGraph.fromRel (fun u v : Fin (n + 4) =>
        (∃ (u' v' : Fin n), u = Fin.castAdd 4 u' ∧ v = Fin.castAdd 4 v' ∧ G.Adj u' v') ∨ E.Adj u v))
      (SimpleGraph.fromRel (fun u v : Fin (n + 4) =>
        (∃ (u' v' : Fin n), u = Fin.castAdd 4 u' ∧ v = Fin.castAdd 4 v' ∧ H.Adj u' v') ∨ E.Adj u v)) := by
  let lift (K : SimpleGraph (Fin n)) : SimpleGraph (Fin (n + 4)) :=
    SimpleGraph.fromRel (fun u v : Fin (n + 4) =>
      (∃ (u' v' : Fin n), u = Fin.castAdd 4 u' ∧ v = Fin.castAdd 4 v' ∧ K.Adj u' v') ∨ E.Adj u v)
  have hlift_adj : ∀ (K : SimpleGraph (Fin n)) (u v : Fin (n + 4)),
      (lift K).Adj u v ↔
        (∃ (u' v' : Fin n), u = Fin.castAdd 4 u' ∧ v = Fin.castAdd 4 v' ∧ K.Adj u' v') ∨ E.Adj u v := by
    intro K u v
    simp only [lift, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · rcases h with ⟨u', v', rfl, rfl, hadj⟩ | hadj
        · exact Or.inl ⟨v', u', rfl, rfl, hadj.symm⟩
        · exact Or.inr hadj.symm
    · intro h
      refine ⟨?_, Or.inl h⟩
      rintro rfl
      rcases h with ⟨u', v', h1, h2, hadj⟩ | hadj
      · exact hadj.ne (Fin.castAdd_injective n 4 (h1.symm.trans h2))
      · exact hadj.ne rfl
  obtain ⟨steps, stage, h0, hl, hst⟩ := hreach
  refine ⟨steps, fun i => lift (stage i), by dsimp only; rw [h0], by dsimp only; rw [hl], fun i => ?_⟩
  obtain ⟨a, b, hab, hno, hiff, f, hfadj, x, y, hxy, hfx, hfy⟩ := hst i
  refine ⟨Fin.castAdd 4 a, Fin.castAdd 4 b, fun h => hab (Fin.castAdd_injective n 4 h), ?_, ?_, ?_⟩
  · rw [hlift_adj]
    rintro (⟨u', v', hu, hv, hadj⟩ | hadj)
    · rw [← Fin.castAdd_injective n 4 hu, ← Fin.castAdd_injective n 4 hv] at hadj
      exact hno hadj
    · exact hE a b hadj
  · intro u v
    rw [hlift_adj, hlift_adj]
    constructor
    · rintro (⟨u', v', rfl, rfl, hadj⟩ | hadj)
      · rcases (hiff u' v').mp hadj with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl ⟨u', v', rfl, rfl, h⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl (Or.inr hadj)
    · rintro ((⟨u', v', rfl, rfl, hadj⟩ | hadj) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨u', v', rfl, rfl, (hiff u' v').mpr (Or.inl hadj)⟩
      · exact Or.inr hadj
      · exact Or.inl ⟨a, b, rfl, rfl, (hiff a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact Or.inl ⟨b, a, rfl, rfl, (hiff b a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · refine ⟨f.trans ⟨Fin.castAdd 4, Fin.castAdd_injective n 4⟩, ?_, x, y, hxy, by simp [hfx], by simp [hfy]⟩
    intro x' y' hx'y'
    rw [hlift_adj]
    exact Or.inl ⟨f x', f y', rfl, rfl, hfadj x' y' hx'y'⟩

private lemma nodup8 {n : ℕ} {u0 u1 u2 u3 u4 u5 u6 u7 : Fin n}
    (h01 : u0.1 ≠ u1.1) (h02 : u0.1 ≠ u2.1) (h03 : u0.1 ≠ u3.1) (h04 : u0.1 ≠ u4.1)
    (h05 : u0.1 ≠ u5.1) (h06 : u0.1 ≠ u6.1) (h07 : u0.1 ≠ u7.1)
    (h12 : u1.1 ≠ u2.1) (h13 : u1.1 ≠ u3.1) (h14 : u1.1 ≠ u4.1) (h15 : u1.1 ≠ u5.1)
    (h16 : u1.1 ≠ u6.1) (h17 : u1.1 ≠ u7.1)
    (h23 : u2.1 ≠ u3.1) (h24 : u2.1 ≠ u4.1) (h25 : u2.1 ≠ u5.1) (h26 : u2.1 ≠ u6.1) (h27 : u2.1 ≠ u7.1)
    (h34 : u3.1 ≠ u4.1) (h35 : u3.1 ≠ u5.1) (h36 : u3.1 ≠ u6.1) (h37 : u3.1 ≠ u7.1)
    (h45 : u4.1 ≠ u5.1) (h46 : u4.1 ≠ u6.1) (h47 : u4.1 ≠ u7.1)
    (h56 : u5.1 ≠ u6.1) (h57 : u5.1 ≠ u7.1)
    (h67 : u6.1 ≠ u7.1) :
    [u0, u1, u2, u3, u4, u5, u6, u7].Nodup := by
  simp [Fin.ext_iff, *]

private lemma face_gadget_step (n : ℕ) (hn : 8 ≤ n) (G : SimpleGraph (Fin n))
    (hG : IsWeaklyCubeSaturated G) :
    ∃ G' : SimpleGraph (Fin (n + 4)),
      IsWeaklyCubeSaturated G' ∧ G'.edgeSet.ncard = G.edgeSet.ncard + 7 := by
  classical
  let a : Fin (n + 4) := ⟨n, by omega⟩
  let b : Fin (n + 4) := ⟨n + 1, by omega⟩
  let c : Fin (n + 4) := ⟨n + 2, by omega⟩
  let d : Fin (n + 4) := ⟨n + 3, by omega⟩
  let v0 : Fin (n + 4) := ⟨0, by omega⟩
  let v1 : Fin (n + 4) := ⟨1, by omega⟩
  let v2 : Fin (n + 4) := ⟨2, by omega⟩
  let v3 : Fin (n + 4) := ⟨3, by omega⟩
  let v4 : Fin (n + 4) := ⟨4, by omega⟩
  let v5 : Fin (n + 4) := ⟨5, by omega⟩
  let v6 : Fin (n + 4) := ⟨6, by omega⟩
  let gadPairs : Finset (Sym2 (Fin (n + 4))) :=
    {s(a, b), s(b, c), s(c, d), s(d, a), s(a, v0), s(b, v1), s(c, v2)}
  let E : SimpleGraph (Fin (n + 4)) :=
    SimpleGraph.fromEdgeSet (gadPairs : Set (Sym2 (Fin (n + 4))))
  have hgad_card : gadPairs.card = 7 := by
    have h1 : s(a, b) ∉ ({s(b, c), s(c, d), s(d, a), s(a, v0), s(b, v1), s(c, v2)} : Finset _) := by
      simp [Fin.ext_iff, a, b, c, d, v0, v1, v2]; omega
    have h2 : s(b, c) ∉ ({s(c, d), s(d, a), s(a, v0), s(b, v1), s(c, v2)} : Finset _) := by
      simp [Fin.ext_iff, a, b, c, d, v0, v1, v2]; omega
    have h3 : s(c, d) ∉ ({s(d, a), s(a, v0), s(b, v1), s(c, v2)} : Finset _) := by
      simp [Fin.ext_iff, a, b, c, d, v0, v1, v2]
    have h4 : s(d, a) ∉ ({s(a, v0), s(b, v1), s(c, v2)} : Finset _) := by
      simp [Fin.ext_iff, a, b, c, d, v0, v1, v2]
    have h5 : s(a, v0) ∉ ({s(b, v1), s(c, v2)} : Finset _) := by
      simp [Fin.ext_iff, a, b, c, v0, v1, v2]
    have h6 : s(b, v1) ∉ ({s(c, v2)} : Finset _) := by
      simp [Fin.ext_iff, b, c, v1, v2]
    simp only [gadPairs, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
      Finset.card_insert_of_notMem h5, Finset.card_insert_of_notMem h6, Finset.card_singleton]
  have hE_no_old : ∀ u v : Fin n, ¬ E.Adj (Fin.castAdd 4 u) (Fin.castAdd 4 v) := by
    intro u v hadj
    have hmem : s(Fin.castAdd 4 u, Fin.castAdd 4 v) ∈ gadPairs := by
      simpa [E, SimpleGraph.fromEdgeSet_adj] using hadj.1
    simp only [gadPairs, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff,
      Fin.val_castAdd, a, b, c, d, v0, v1, v2] at hmem
    have hu := u.2; have hv := v.2
    omega
  have hE_diag : ∀ u : Fin (n + 4), s(u, u) ∉ gadPairs := by
    intro u hmem
    simp only [gadPairs, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff,
      a, b, c, d, v0, v1, v2] at hmem
    omega
  let G' : SimpleGraph (Fin (n + 4)) :=
    SimpleGraph.fromRel (fun u v : Fin (n + 4) =>
      (∃ (u' v' : Fin n), u = Fin.castAdd 4 u' ∧ v = Fin.castAdd 4 v' ∧ G.Adj u' v') ∨ E.Adj u v)
  have hG'_adj : ∀ u v : Fin (n + 4),
      G'.Adj u v ↔
        (∃ (u' v' : Fin n), u = Fin.castAdd 4 u' ∧ v = Fin.castAdd 4 v' ∧ G.Adj u' v') ∨ E.Adj u v := by
    intro u v
    simp only [G', SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · rcases h with ⟨u', v', rfl, rfl, hadj⟩ | hadj
        · exact Or.inl ⟨v', u', rfl, rfl, hadj.symm⟩
        · exact Or.inr hadj.symm
    · intro h
      refine ⟨?_, Or.inl h⟩
      rintro rfl
      rcases h with ⟨u', v', h1, h2, hadj⟩ | hadj
      · exact hadj.ne (Fin.castAdd_injective n 4 (h1.symm.trans h2))
      · exact hadj.ne rfl
  have hcard : G'.edgeSet.ncard = G.edgeSet.ncard + 7 := by
    let oldImg : Finset (Sym2 (Fin (n + 4))) :=
      G.edgeFinset.image (Sym2.map (Fin.castAdd 4))
    have hdisj : Disjoint oldImg gadPairs := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he1
      induction e' using Sym2.ind with
      | _ u v =>
        simp only [Sym2.map_mk] at he2
        have huv : u ≠ v := ((SimpleGraph.mem_edgeFinset).mp he').ne
        exact hE_no_old u v ⟨he2, fun h => huv (Fin.castAdd_injective n 4 h)⟩
    have hunion : G'.edgeFinset = oldImg ∪ gadPairs := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
          oldImg, Finset.mem_image]
        rw [hG'_adj]
        constructor
        · rintro (⟨u', v', rfl, rfl, hadj⟩ | hadj)
          · exact Or.inl ⟨s(u', v'), hadj, by simp⟩
          · exact Or.inr (by simpa [E, SimpleGraph.fromEdgeSet_adj] using hadj.1)
        · rintro (⟨e', he', heq⟩ | hmem)
          · induction e' using Sym2.ind with
            | _ u' v' =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at heq
              have hadj : G.Adj u' v' := he'
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨u', v', rfl, rfl, hadj⟩
              · exact Or.inl ⟨v', u', rfl, rfl, hadj.symm⟩
          · refine Or.inr ⟨hmem, fun h => ?_⟩
            subst h; exact hE_diag u hmem
    have hold_card : oldImg.card = G.edgeFinset.card :=
      Finset.card_image_of_injective _ (Sym2.map.injective (Fin.castAdd_injective n 4))
    have h1 : G'.edgeSet.ncard = G'.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
    have h2 : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
    rw [h1, h2, hunion, Finset.card_union_of_disjoint hdisj, hold_card, hgad_card]
  let H0 : SimpleGraph (Fin (n + 4)) :=
    SimpleGraph.fromRel (fun u v : Fin (n + 4) =>
      (∃ (u' v' : Fin n), u = Fin.castAdd 4 u' ∧ v = Fin.castAdd 4 v' ∧ (⊤ : SimpleGraph (Fin n)).Adj u' v') ∨
      E.Adj u v)
  have hreach0 : CubeReach G' H0 := cubeReach_lift_gadget G ⊤ E hE_no_old hG
  have hH0_old : ∀ u v : Fin (n + 4), u.1 < n → v.1 < n → u ≠ v → H0.Adj u v := by
    intro u v hu hv hne
    rw [SimpleGraph.fromRel_adj]
    refine ⟨hne, Or.inl (Or.inl ⟨⟨u.1, hu⟩, ⟨v.1, hv⟩, Fin.ext rfl, Fin.ext rfl, ?_⟩)⟩
    exact fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
  have hH0_gad : ∀ u v : Fin (n + 4), s(u, v) ∈ gadPairs → u ≠ v → H0.Adj u v := by
    intro u v hmem hne
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl (Or.inr ⟨hmem, hne⟩)⟩
  have hadd_range : ∀ (lo hi : ℕ) (hhi : hi ≤ n) (p : Fin (n + 4)) (hp : n ≤ p.1)
      (K0 : SimpleGraph (Fin (n + 4)))
      (hstep : ∀ (k : ℕ) (hk : lo ≤ k ∧ k < hi) (K : SimpleGraph (Fin (n + 4))),
        (∀ u v, K0.Adj u v → K.Adj u v) →
        CubeReach K (addEdge K p ⟨k, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega))),
      ∃ K1 : SimpleGraph (Fin (n + 4)),
        CubeReach K0 K1 ∧
        (∀ u v, K1.Adj u v ↔ K0.Adj u v ∨
          (∃ (k : ℕ) (hk : lo ≤ k ∧ k < hi),
            (u = p ∧ v = ⟨k, by omega⟩) ∨ (u = ⟨k, by omega⟩ ∧ v = p))) := by
    intro lo hi hhi p hp K0 hstep
    suffices hrec : ∀ (m : ℕ) (hm : lo + m ≤ hi),
        ∃ Km : SimpleGraph (Fin (n + 4)),
          CubeReach K0 Km ∧
          (∀ u v, Km.Adj u v ↔ K0.Adj u v ∨
            (∃ (k : ℕ) (hk : lo ≤ k ∧ k < lo + m),
              (u = p ∧ v = ⟨k, by omega⟩) ∨ (u = ⟨k, by omega⟩ ∧ v = p))) by
      by_cases hle : lo ≤ hi
      · obtain ⟨Km, hr, hiff⟩ := hrec (hi - lo) (by omega)
        refine ⟨Km, hr, fun u v => ?_⟩
        rw [hiff]
        have hsum : lo + (hi - lo) = hi := by omega
        simp only [hsum]
      · refine ⟨K0, cubeReach_refl K0, fun u v => ?_⟩
        constructor
        · exact Or.inl
        · rintro (h | ⟨k, hk, _⟩)
          · exact h
          · omega
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨K0, cubeReach_refl K0, fun u v => ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨k, hk, _⟩)
        · exact h
        · omega
    | succ m ih =>
      intro hm
      obtain ⟨Km, hrm, hiffm⟩ := ih (by omega)
      have hsub : ∀ u v, K0.Adj u v → Km.Adj u v := fun u v h => (hiffm u v).mpr (Or.inl h)
      have hnext := hstep (lo + m) ⟨by omega, by omega⟩ Km hsub
      refine ⟨addEdge Km p ⟨lo + m, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
        cubeReach_trans hrm hnext, fun u v => ?_⟩
      simp only [addEdge]
      rw [hiffm]
      constructor
      · rintro ((h | ⟨k, hk, hpair⟩) | hpair)
        · exact Or.inl h
        · exact Or.inr ⟨k, ⟨hk.1, by omega⟩, hpair⟩
        · exact Or.inr ⟨lo + m, ⟨by omega, by omega⟩, hpair⟩
      · rintro (h | ⟨k, hk, hpair⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hkm : k = lo + m
          · subst hkm; exact Or.inr hpair
          · exact Or.inl (Or.inr ⟨k, ⟨hk.1, by omega⟩, hpair⟩)
  have ha_v : a.1 = n := rfl
  have hb_v : b.1 = n + 1 := rfl
  have hc_v : c.1 = n + 2 := rfl
  have hd_v : d.1 = n + 3 := rfl
  have hv0_v : v0.1 = 0 := rfl
  have hv1_v : v1.1 = 1 := rfl
  have hv2_v : v2.1 = 2 := rfl
  have hv3_v : v3.1 = 3 := rfl
  have hv4_v : v4.1 = 4 := rfl
  have hv5_v : v5.1 = 5 := rfl
  have hv6_v : v6.1 = 6 := rfl
  have hH0_ab : H0.Adj a b := hH0_gad a b (by simp [gadPairs]) (by simp [Fin.ext_iff, a, b])
  have hH0_bc : H0.Adj b c := hH0_gad b c (by simp [gadPairs]) (by simp [Fin.ext_iff, b, c])
  have hH0_cd : H0.Adj c d := hH0_gad c d (by simp [gadPairs]) (by simp [Fin.ext_iff, c, d])
  have hH0_da : H0.Adj d a := hH0_gad d a (by simp [gadPairs]) (by simp [Fin.ext_iff, d, a])
  have hH0_a0 : H0.Adj a v0 := hH0_gad a v0 (by simp [gadPairs]) (by simp [Fin.ext_iff, a, v0]; omega)
  have hH0_b1 : H0.Adj b v1 := hH0_gad b v1 (by simp [gadPairs]) (by simp [Fin.ext_iff, b, v1]; omega)
  have hH0_c2 : H0.Adj c v2 := hH0_gad c v2 (by simp [gadPairs]) (by simp [Fin.ext_iff, c, v2]; omega)
  -- Phase 1: add (d, k) for 3 ≤ k < n
  obtain ⟨H1, hreach1, hH1⟩ := hadd_range 3 n le_rfl d (by omega) H0 (fun k hk K hK => by
    let x : Fin (n + 4) := ⟨k, by omega⟩
    have hx_v : x.1 = k := rfl
    have hnod : [d, a, b, c, x, v0, v1, v2].Nodup := by
      apply nodup8 <;> omega
    exact cubeReach_addPrismEdge K d a b c x v0 v1 v2 hnod
      (hK _ _ hH0_da) (hK _ _ hH0_ab) (hK _ _ hH0_bc) (hK _ _ hH0_cd)
      (hK _ _ (hH0_old x v0 (by omega) (by omega) (by simp [Fin.ext_iff, x, v0]; omega)))
      (hK _ _ (hH0_old v0 v1 (by omega) (by omega) (by simp [v0, v1])))
      (hK _ _ (hH0_old v1 v2 (by omega) (by omega) (by simp [Fin.ext_iff, v1, v2])))
      (hK _ _ (hH0_old v2 x (by omega) (by omega) (by simp [Fin.ext_iff, v2, x]; omega)))
      (hK _ _ hH0_a0) (hK _ _ hH0_b1) (hK _ _ hH0_c2)
      (by simp [Fin.ext_iff, d, x]; omega))
  have hH0_to_H1 : ∀ u v, H0.Adj u v → H1.Adj u v := fun u v h => (hH1 u v).mpr (Or.inl h)
  have hH1_dk : ∀ (k : ℕ) (hk : 3 ≤ k ∧ k < n), H1.Adj d ⟨k, by omega⟩ := fun k hk =>
    (hH1 _ _).mpr (Or.inr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩)
  -- Phase 2: add (a, k) for 3 ≤ k < n
  obtain ⟨H2, hreach2, hH2⟩ := hadd_range 3 n le_rfl a (by omega) H1 (fun k hk K hK => by
    let x : Fin (n + 4) := ⟨k, by omega⟩
    have hx_v : x.1 = k := rfl
    let y : Fin (n + 4) := if k = 3 then v4 else v3
    have hy_ge : 3 ≤ y.1 ∧ y.1 < n := by dsimp [y]; split_ifs <;> omega
    have hy_ne : y.1 ≠ k := by dsimp [y]; split_ifs <;> omega
    have hnod : [a, b, c, d, x, v1, v2, y].Nodup := by
      apply nodup8 <;> omega
    have hdy : K.Adj d y := hK _ _ (by convert hH1_dk y.1 hy_ge using 1)
    exact cubeReach_addPrismEdge K a b c d x v1 v2 y hnod
      (hK _ _ (hH0_to_H1 _ _ hH0_ab)) (hK _ _ (hH0_to_H1 _ _ hH0_bc))
      (hK _ _ (hH0_to_H1 _ _ hH0_cd)) (hK _ _ (hH0_to_H1 _ _ hH0_da))
      (hK _ _ (hH0_to_H1 _ _ (hH0_old x v1 (by omega) (by omega) (by simp [Fin.ext_iff, x, v1]; omega))))
      (hK _ _ (hH0_to_H1 _ _ (hH0_old v1 v2 (by omega) (by omega) (by simp [Fin.ext_iff, v1, v2]))))
      (hK _ _ (hH0_to_H1 _ _ (hH0_old v2 y (by omega) hy_ge.2 (by simp [Fin.ext_iff, v2]; omega))))
      (hK _ _ (hH0_to_H1 _ _ (hH0_old y x hy_ge.2 (by omega) (by simp [Fin.ext_iff, x]; omega))))
      (hK _ _ (hH0_to_H1 _ _ hH0_b1)) (hK _ _ (hH0_to_H1 _ _ hH0_c2)) hdy
      (by simp [Fin.ext_iff, a, x]; omega))
  have hH1_to_H2 : ∀ u v, H1.Adj u v → H2.Adj u v := fun u v h => (hH2 u v).mpr (Or.inl h)
  have hH2_ak : ∀ (k : ℕ) (hk : 3 ≤ k ∧ k < n), H2.Adj a ⟨k, by omega⟩ := fun k hk =>
    (hH2 _ _).mpr (Or.inr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩)
  -- Phase 3: add (b, k) for 3 ≤ k < n
  obtain ⟨H3, hreach3, hH3⟩ := hadd_range 3 n le_rfl b (by omega) H2 (fun k hk K hK => by
    let x : Fin (n + 4) := ⟨k, by omega⟩
    have hx_v : x.1 = k := rfl
    let y : Fin (n + 4) := if k = 3 then v4 else v3
    let z : Fin (n + 4) := if k = 3 then v5 else if k = 4 then v5 else v4
    have hy_ge : 3 ≤ y.1 ∧ y.1 < n := by dsimp [y]; split_ifs <;> omega
    have hz_ge : 3 ≤ z.1 ∧ z.1 < n := by dsimp [z]; split_ifs <;> omega
    have hyz : y.1 ≠ z.1 ∧ y.1 ≠ k ∧ z.1 ≠ k := by dsimp [y, z]; split_ifs <;> omega
    have hnod : [b, c, d, a, x, v2, y, z].Nodup := by
      apply nodup8 <;> omega
    have hdy : K.Adj d y := hK _ _ (hH1_to_H2 _ _ (by convert hH1_dk y.1 hy_ge using 1))
    have haz : K.Adj a z := hK _ _ (by convert hH2_ak z.1 hz_ge using 1)
    exact cubeReach_addPrismEdge K b c d a x v2 y z hnod
      (hK _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ hH0_bc)))
      (hK _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ hH0_cd)))
      (hK _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ hH0_da)))
      (hK _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ hH0_ab)))
      (hK _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ (hH0_old x v2 (by omega) (by omega) (by simp [Fin.ext_iff, x, v2]; omega)))))
      (hK _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ (hH0_old v2 y (by omega) hy_ge.2 (by simp [Fin.ext_iff, v2]; omega)))))
      (hK _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ (hH0_old y z hy_ge.2 hz_ge.2 (by simp [Fin.ext_iff]; omega)))))
      (hK _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ (hH0_old z x hz_ge.2 (by omega) (by simp [Fin.ext_iff, x]; omega)))))
      (hK _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ hH0_c2))) hdy haz
      (by simp [Fin.ext_iff, b, x]; omega))
  have hH2_to_H3 : ∀ u v, H2.Adj u v → H3.Adj u v := fun u v h => (hH3 u v).mpr (Or.inl h)
  have hH3_bk : ∀ (k : ℕ) (hk : 3 ≤ k ∧ k < n), H3.Adj b ⟨k, by omega⟩ := fun k hk =>
    (hH3 _ _).mpr (Or.inr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩)
  -- Phase 4: add (c, k) for 3 ≤ k < n
  obtain ⟨H4, hreach4, hH4⟩ := hadd_range 3 n le_rfl c (by omega) H3 (fun k hk K hK => by
    let x : Fin (n + 4) := ⟨k, by omega⟩
    have hx_v : x.1 = k := rfl
    let y : Fin (n + 4) := if k = 3 then v4 else v3
    let z : Fin (n + 4) := if k ≤ 4 then v5 else v4
    let t : Fin (n + 4) := if k ≤ 5 then v6 else v5
    have hy_ge : 3 ≤ y.1 ∧ y.1 < n := by dsimp [y]; split_ifs <;> omega
    have hz_ge : 3 ≤ z.1 ∧ z.1 < n := by dsimp [z]; split_ifs <;> omega
    have ht_ge : 3 ≤ t.1 ∧ t.1 < n := by dsimp [t]; split_ifs <;> omega
    have hdiff : y.1 ≠ z.1 ∧ y.1 ≠ t.1 ∧ z.1 ≠ t.1 ∧ y.1 ≠ k ∧ z.1 ≠ k ∧ t.1 ≠ k := by
      dsimp [y, z, t]; split_ifs <;> omega
    have hnod : [c, d, a, b, x, y, z, t].Nodup := by
      apply nodup8 <;> omega
    have hdy : K.Adj d y := hK _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (by convert hH1_dk y.1 hy_ge using 1)))
    have haz : K.Adj a z := hK _ _ (hH2_to_H3 _ _ (by convert hH2_ak z.1 hz_ge using 1))
    have hbt : K.Adj b t := hK _ _ (by convert hH3_bk t.1 ht_ge using 1)
    exact cubeReach_addPrismEdge K c d a b x y z t hnod
      (hK _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ hH0_cd))))
      (hK _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ hH0_da))))
      (hK _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ hH0_ab))))
      (hK _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ hH0_bc))))
      (hK _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ (hH0_old x y (by omega) hy_ge.2 (by simp [Fin.ext_iff, x]; omega))))))
      (hK _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ (hH0_old y z hy_ge.2 hz_ge.2 (by simp [Fin.ext_iff]; omega))))))
      (hK _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ (hH0_old z t hz_ge.2 ht_ge.2 (by simp [Fin.ext_iff]; omega))))))
      (hK _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ (hH0_old t x ht_ge.2 (by omega) (by simp [Fin.ext_iff, x]; omega))))))
      hdy haz hbt
      (by simp [Fin.ext_iff, c, x]; omega))
  have hH3_to_H4 : ∀ u v, H3.Adj u v → H4.Adj u v := fun u v h => (hH4 u v).mpr (Or.inl h)
  have hH4_sub : ∀ u v, H0.Adj u v → H4.Adj u v := fun u v h => hH3_to_H4 _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (hH0_to_H1 _ _ h)))
  have hH4_ge3 : ∀ (p : Fin (n + 4)), n ≤ p.1 → ∀ (k : ℕ) (hk : 3 ≤ k ∧ k < n), H4.Adj p ⟨k, by omega⟩ := by
    intro p hp k hk
    have hp_cases : p = a ∨ p = b ∨ p = c ∨ p = d := by
      have := p.2
      simp only [Fin.ext_iff]; omega
    rcases hp_cases with rfl | rfl | rfl | rfl
    · exact hH3_to_H4 _ _ (hH2_to_H3 _ _ (hH2_ak k hk))
    · exact hH3_to_H4 _ _ (hH3_bk k hk)
    · exact (hH4 _ _).mpr (Or.inr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩)
    · exact hH3_to_H4 _ _ (hH2_to_H3 _ _ (hH1_to_H2 _ _ (hH1_dk k hk)))
  -- Phase 5: add (p, k) for p ∈ {a, b, c, d} and k ∈ {0, 1, 2}
  have hadd_small : ∀ (p p1 p2 p3 : Fin (n + 4))
      (hp : n ≤ p.1) (hp1 : n ≤ p1.1) (hp2 : n ≤ p2.1) (hp3 : n ≤ p3.1)
      (hcyc : H4.Adj p p1 ∧ H4.Adj p1 p2 ∧ H4.Adj p2 p3 ∧ H4.Adj p3 p)
      (hdistp : [p, p1, p2, p3].Nodup)
      (K0 : SimpleGraph (Fin (n + 4))) (hK0 : ∀ u v, H4.Adj u v → K0.Adj u v),
      ∃ K1 : SimpleGraph (Fin (n + 4)),
        CubeReach K0 K1 ∧
        (∀ u v, K1.Adj u v ↔ K0.Adj u v ∨
          (∃ (k : ℕ) (hk : 0 ≤ k ∧ k < 3),
            (u = p ∧ v = ⟨k, by omega⟩) ∨ (u = ⟨k, by omega⟩ ∧ v = p))) := by
    intro p p1 p2 p3 hp hp1 hp2 hp3 hcyc hdistp K0 hK0
    refine hadd_range 0 3 (by omega) p hp K0 (fun k hk K hK => ?_)
    let x : Fin (n + 4) := ⟨k, by omega⟩
    have hx_v : x.1 = k := rfl
    have hdistp' : (p.1 ≠ p1.1 ∧ p.1 ≠ p2.1 ∧ p.1 ≠ p3.1) ∧
        (p1.1 ≠ p2.1 ∧ p1.1 ≠ p3.1) ∧ p2.1 ≠ p3.1 := by
      simpa [List.nodup_cons, List.mem_cons, Fin.ext_iff] using hdistp
    have hnod : [p, p1, p2, p3, x, v3, v4, v5].Nodup := by
      apply nodup8 <;> omega
    exact cubeReach_addPrismEdge K p p1 p2 p3 x v3 v4 v5 hnod
      (hK _ _ (hK0 _ _ hcyc.1)) (hK _ _ (hK0 _ _ hcyc.2.1))
      (hK _ _ (hK0 _ _ hcyc.2.2.1)) (hK _ _ (hK0 _ _ hcyc.2.2.2))
      (hK _ _ (hK0 _ _ (hH4_sub _ _ (hH0_old x v3 (by omega) (by omega) (by simp [Fin.ext_iff, x, v3]; omega)))))
      (hK _ _ (hK0 _ _ (hH4_sub _ _ (hH0_old v3 v4 (by omega) (by omega) (by simp [Fin.ext_iff, v3, v4])))))
      (hK _ _ (hK0 _ _ (hH4_sub _ _ (hH0_old v4 v5 (by omega) (by omega) (by simp [Fin.ext_iff, v4, v5])))))
      (hK _ _ (hK0 _ _ (hH4_sub _ _ (hH0_old v5 x (by omega) (by omega) (by simp [Fin.ext_iff, v5, x]; omega)))))
      (hK _ _ (hK0 _ _ (hH4_ge3 p1 hp1 3 ⟨le_rfl, by omega⟩)))
      (hK _ _ (hK0 _ _ (hH4_ge3 p2 hp2 4 ⟨by omega, by omega⟩)))
      (hK _ _ (hK0 _ _ (hH4_ge3 p3 hp3 5 ⟨by omega, by omega⟩)))
      (by simp [Fin.ext_iff, x]; omega)
  obtain ⟨H5a, hr5a, hH5a⟩ := hadd_small a b c d (by omega) (by omega) (by omega) (by omega)
    ⟨hH4_sub _ _ hH0_ab, hH4_sub _ _ hH0_bc, hH4_sub _ _ hH0_cd, hH4_sub _ _ hH0_da⟩
    (by simp [Fin.ext_iff, a, b, c, d]) H4 (fun _ _ h => h)
  have h4_5a : ∀ u v, H4.Adj u v → H5a.Adj u v := fun u v h => (hH5a u v).mpr (Or.inl h)
  obtain ⟨H5b, hr5b, hH5b⟩ := hadd_small b c d a (by omega) (by omega) (by omega) (by omega)
    ⟨hH4_sub _ _ hH0_bc, hH4_sub _ _ hH0_cd, hH4_sub _ _ hH0_da, hH4_sub _ _ hH0_ab⟩
    (by simp [Fin.ext_iff, a, b, c, d]) H5a h4_5a
  have h5a_5b : ∀ u v, H5a.Adj u v → H5b.Adj u v := fun u v h => (hH5b u v).mpr (Or.inl h)
  obtain ⟨H5c, hr5c, hH5c⟩ := hadd_small c d a b (by omega) (by omega) (by omega) (by omega)
    ⟨hH4_sub _ _ hH0_cd, hH4_sub _ _ hH0_da, hH4_sub _ _ hH0_ab, hH4_sub _ _ hH0_bc⟩
    (by simp [Fin.ext_iff, a, b, c, d]) H5b (fun u v h => h5a_5b _ _ (h4_5a _ _ h))
  have h5b_5c : ∀ u v, H5b.Adj u v → H5c.Adj u v := fun u v h => (hH5c u v).mpr (Or.inl h)
  obtain ⟨H5d, hr5d, hH5d⟩ := hadd_small d a b c (by omega) (by omega) (by omega) (by omega)
    ⟨hH4_sub _ _ hH0_da, hH4_sub _ _ hH0_ab, hH4_sub _ _ hH0_bc, hH4_sub _ _ hH0_cd⟩
    (by simp [Fin.ext_iff, a, b, c, d]) H5c (fun u v h => h5b_5c _ _ (h5a_5b _ _ (h4_5a _ _ h)))
  have h5c_5d : ∀ u v, H5c.Adj u v → H5d.Adj u v := fun u v h => (hH5d u v).mpr (Or.inl h)
  have hH4_to_H5d : ∀ u v, H4.Adj u v → H5d.Adj u v :=
    fun u v h => h5c_5d _ _ (h5b_5c _ _ (h5a_5b _ _ (h4_5a _ _ h)))
  have hH5d_cross : ∀ (p q : Fin (n + 4)), n ≤ p.1 → q.1 < n → H5d.Adj p q := by
    intro p q hp hq
    by_cases hq3 : 3 ≤ q.1
    · exact hH4_to_H5d _ _ (by convert hH4_ge3 p hp q.1 ⟨hq3, hq⟩ using 1)
    · have hp_cases : p = a ∨ p = b ∨ p = c ∨ p = d := by
        have := p.2; simp only [Fin.ext_iff]; omega
      rcases hp_cases with rfl | rfl | rfl | rfl
      · exact h5c_5d _ _ (h5b_5c _ _ (h5a_5b _ _ ((hH5a _ _).mpr (Or.inr ⟨q.1, ⟨Nat.zero_le _, by omega⟩, Or.inl ⟨rfl, Fin.ext rfl⟩⟩))))
      · exact h5c_5d _ _ (h5b_5c _ _ ((hH5b _ _).mpr (Or.inr ⟨q.1, ⟨Nat.zero_le _, by omega⟩, Or.inl ⟨rfl, Fin.ext rfl⟩⟩)))
      · exact h5c_5d _ _ ((hH5c _ _).mpr (Or.inr ⟨q.1, ⟨Nat.zero_le _, by omega⟩, Or.inl ⟨rfl, Fin.ext rfl⟩⟩))
      · exact (hH5d _ _).mpr (Or.inr ⟨q.1, ⟨Nat.zero_le _, by omega⟩, Or.inl ⟨rfl, Fin.ext rfl⟩⟩)
  -- Phase 6: add diagonals (a, c) and (b, d)
  have hac_ne : a ≠ c := by simp [Fin.ext_iff, a, c]
  have hbd_ne : b ≠ d := by simp [Fin.ext_iff, b, d]
  have hreach6a : CubeReach H5d (addEdge H5d a c hac_ne) := by
    have hnod : [a, v0, v4, v2, c, v1, v5, v3].Nodup := by
      apply nodup8 <;> omega
    exact cubeReach_addPrismEdge H5d a v0 v4 v2 c v1 v5 v3 hnod
      (hH5d_cross a v0 (by omega) (by omega))
      (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v0 v4 (by omega) (by omega) (by simp [Fin.ext_iff, v0, v4]))))
      (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v4 v2 (by omega) (by omega) (by simp [Fin.ext_iff, v4, v2]))))
      (hH5d_cross a v2 (by omega) (by omega)).symm
      (hH5d_cross c v1 (by omega) (by omega))
      (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v1 v5 (by omega) (by omega) (by simp [Fin.ext_iff, v1, v5]))))
      (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v5 v3 (by omega) (by omega) (by simp [Fin.ext_iff, v5, v3]))))
      (hH5d_cross c v3 (by omega) (by omega)).symm
      (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v0 v1 (by omega) (by omega) (by simp [v0, v1]))))
      (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v4 v5 (by omega) (by omega) (by simp [Fin.ext_iff, v4, v5]))))
      (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v2 v3 (by omega) (by omega) (by simp [Fin.ext_iff, v2, v3]))))
      hac_ne
  let H6a := addEdge H5d a c hac_ne
  have h5d_6a : ∀ u v, H5d.Adj u v → H6a.Adj u v := fun _ _ h => Or.inl h
  have hreach6b : CubeReach H6a (addEdge H6a b d hbd_ne) := by
    have hnod : [b, v0, v4, v2, d, v1, v5, v3].Nodup := by
      apply nodup8 <;> omega
    exact cubeReach_addPrismEdge H6a b v0 v4 v2 d v1 v5 v3 hnod
      (h5d_6a _ _ (hH5d_cross b v0 (by omega) (by omega)))
      (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v0 v4 (by omega) (by omega) (by simp [Fin.ext_iff, v0, v4])))))
      (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v4 v2 (by omega) (by omega) (by simp [Fin.ext_iff, v4, v2])))))
      (h5d_6a _ _ (hH5d_cross b v2 (by omega) (by omega))).symm
      (h5d_6a _ _ (hH5d_cross d v1 (by omega) (by omega)))
      (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v1 v5 (by omega) (by omega) (by simp [Fin.ext_iff, v1, v5])))))
      (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v5 v3 (by omega) (by omega) (by simp [Fin.ext_iff, v5, v3])))))
      (h5d_6a _ _ (hH5d_cross d v3 (by omega) (by omega))).symm
      (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v0 v1 (by omega) (by omega) (by simp [v0, v1])))))
      (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v4 v5 (by omega) (by omega) (by simp [Fin.ext_iff, v4, v5])))))
      (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old v2 v3 (by omega) (by omega) (by simp [Fin.ext_iff, v2, v3])))))
      hbd_ne
  have htop : addEdge H6a b d hbd_ne = ⊤ := by
    ext u v
    simp only [SimpleGraph.top_adj]
    constructor
    · exact fun h => h.ne
    · intro huv
      by_cases hu : u.1 < n <;> by_cases hv : v.1 < n
      · exact Or.inl (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ (hH0_old u v hu hv huv))))
      · exact Or.inl (h5d_6a _ _ (hH5d_cross v u (by omega) hu).symm)
      · exact Or.inl (h5d_6a _ _ (hH5d_cross u v (by omega) hv))
      · have hu' : u = a ∨ u = b ∨ u = c ∨ u = d := by
          have := u.2; simp only [Fin.ext_iff, a, b, c, d]; omega
        have hv' : v = a ∨ v = b ∨ v = c ∨ v = d := by
          have := v.2; simp only [Fin.ext_iff, a, b, c, d]; omega
        rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl
        · exact absurd rfl huv
        · exact Or.inl (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ hH0_ab)))
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inl (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ hH0_da.symm)))
        · exact Or.inl (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ hH0_ab.symm)))
        · exact absurd rfl huv
        · exact Or.inl (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ hH0_bc)))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inl (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ hH0_bc.symm)))
        · exact absurd rfl huv
        · exact Or.inl (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ hH0_cd)))
        · exact Or.inl (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ hH0_da)))
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inl (h5d_6a _ _ (hH4_to_H5d _ _ (hH4_sub _ _ hH0_cd.symm)))
        · exact absurd rfl huv
  have hfull : CubeReach G' ⊤ := by
    rw [← htop]
    exact cubeReach_trans hreach0
      (cubeReach_trans hreach1
        (cubeReach_trans hreach2
          (cubeReach_trans hreach3
            (cubeReach_trans hreach4
              (cubeReach_trans hr5a
                (cubeReach_trans hr5b
                  (cubeReach_trans hr5c
                    (cubeReach_trans hr5d
                      (cubeReach_trans hreach6a hreach6b)))))))))
  exact ⟨G', hfull, hcard⟩

end OMA.Proof_opg_wsat_Q3_R1_H1

theorem OMA.solution : OMA.R_opg_weak_saturation_of_the_cube_in_the_clique_R1.H1 := by
  open OMA.S_opg_weak_saturation_of_the_cube_in_the_clique OMA.Proof_opg_wsat_Q3_R1_H1 in
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h8 : n = 8
    · subst h8; simpa [proposedValue] using seed_8
    by_cases h9 : n = 9
    · subst h9; simpa [proposedValue] using seed_9
    by_cases h10 : n = 10
    · subst h10; simpa [proposedValue] using seed_10
    by_cases h11 : n = 11
    · subst h11; simpa [proposedValue] using seed_11
    by_cases h12 : n = 12
    · subst h12; simpa [proposedValue] using seed_12
    have hge13 : 13 ≤ n := by omega
    obtain ⟨G, hG, hcard⟩ := ih (n - 4) (by omega) (by omega)
    obtain ⟨G', hG', hcard'⟩ := face_gadget_step (n - 4) (by omega) G hG
    have heq : n - 4 + 4 = n := by omega
    have hval : proposedValue (n - 4) + 7 = proposedValue (n - 4 + 4) := by
      unfold proposedValue
      split_ifs <;> omega
    rw [hcard, hval] at hcard'
    exact heq ▸ (⟨G', hG', hcard'⟩ : ∃ G'' : SimpleGraph (Fin (n - 4 + 4)),
      IsWeaklyCubeSaturated G'' ∧ G''.edgeSet.ncard = proposedValue (n - 4 + 4))
