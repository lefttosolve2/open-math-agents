import OMAStatements.S_arxiv_2209_07847

open OMA.S_arxiv_2209_07847

private def counterG : List ℕ := [21, 37, 69, 133, 25, 14, 38]

private def ySupp : List (List ℕ) :=
  [ [21, 37, 69, 133, 14]
  , [21, 69, 133, 25, 38]
  , [21, 69, 133, 14, 38]
  , [37, 69, 133, 25, 14]
  , [37, 69, 133, 25, 38] ]

private def zVal (b : List ℕ) : ZMod 2 :=
  if b = [21, 37, 69, 133, 14] then 1 else 0

private def yVal (b : List ℕ) : ZMod 2 :=
  if b ∈ ySupp then 1 else 0

private lemma z_cycle :
    ∀ a ∈ basisAt counterG 4 255,
      ((basisAt counterG 5 255).map fun b => entry (ZMod 2) a b * zVal b).sum = 0 := by
  decide

private lemma y_cocycle :
    ∀ c ∈ basisAt counterG 6 255,
      ((basisAt counterG 5 255).map fun b => yVal b * entry (ZMod 2) b c).sum = 0 := by
  decide

private lemma yz_nonzero :
    ((basisAt counterG 5 255).map fun b => yVal b * zVal b).sum ≠ 0 := by
  decide

private lemma map_sum_ulift.{u} {α : Type*} (l : List α) (f : α → ZMod 2) :
    (l.map fun x => ULift.up.{u} (f x)).sum = ULift.up.{u} ((l.map f).sum) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rfl

private lemma pow_neg_one_ulift.{u} (j : ℕ) :
    (-1 : ULift.{u} (ZMod 2)) ^ j = ULift.up.{u} ((-1 : ZMod 2) ^ j) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    rfl

private lemma entry_ulift.{u} (a b : List ℕ) :
    entry (ULift.{u} (ZMod 2)) a b = ULift.up.{u} (entry (ZMod 2) a b) := by
  unfold entry
  have hmap :
      ((List.range b.length).map fun j =>
        if b.eraseIdx j = a then (-1 : ULift.{u} (ZMod 2)) ^ j else 0) =
      (List.range b.length).map fun j =>
        ULift.up.{u} (if b.eraseIdx j = a then (-1 : ZMod 2) ^ j else 0) := by
    refine List.map_congr_left fun j _ => ?_
    split_ifs
    · exact pow_neg_one_ulift.{u} j
    · rfl
  rw [hmap]
  exact map_sum_ulift.{u} _ _

private lemma hasTor_counterG.{u} : hasTor (ULift.{u} (ZMod 2)) counterG 5 := by
  refine ⟨255, fun b => ULift.up.{u} (zVal b), fun b => ULift.up.{u} (yVal b), ?_, ?_, ?_⟩
  · intro a ha
    have h := z_cycle a ha
    have hmap :
        ((basisAt counterG 5 255).map fun b =>
          entry (ULift.{u} (ZMod 2)) a b * ULift.up.{u} (zVal b)) =
        (basisAt counterG 5 255).map fun b => ULift.up.{u} (entry (ZMod 2) a b * zVal b) := by
      refine List.map_congr_left fun b _ => ?_
      rw [entry_ulift.{u}]
      rfl
    rw [hmap, map_sum_ulift.{u}, h]
    rfl
  · intro c hc
    have h := y_cocycle c hc
    have hmap :
        ((basisAt counterG 5 255).map fun b =>
          ULift.up.{u} (yVal b) * entry (ULift.{u} (ZMod 2)) b c) =
        (basisAt counterG 5 255).map fun b => ULift.up.{u} (yVal b * entry (ZMod 2) b c) := by
      refine List.map_congr_left fun b _ => ?_
      rw [entry_ulift.{u}]
      rfl
    rw [hmap, map_sum_ulift.{u}, h]
    rfl
  · have h := yz_nonzero
    have hmap :
        ((basisAt counterG 5 255).map fun b => ULift.up.{u} (yVal b) * ULift.up.{u} (zVal b)) =
        (basisAt counterG 5 255).map fun b => ULift.up.{u} (yVal b * zVal b) := by
      refine List.map_congr_left fun b _ => rfl
    rw [hmap, map_sum_ulift.{u}]
    intro heq
    apply h
    exact congrArg ULift.down heq

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_07847.main) := by
  intro hmain
  have h1 : ∀ a ∈ counterG, 0 < a ∧ a < 2 ^ 8 := by decide
  have h2 : counterG.Pairwise (fun a b => a &&& b ≠ a ∧ a &&& b ≠ b) := by decide
  have h3 : squarePower counterG (1 + 1) ≠ [] := by decide
  have hineq := hmain (ULift (ZMod 2)) 8 counterG h1 h2 1 (by omega) h3
  have hsp1 : squarePower counterG 1 = counterG := by decide
  have hsp2 : squarePower counterG (1 + 1) = [63] := by decide
  have hmd1 : minDegree 8 counterG = 3 := by decide
  have hmd2 : minDegree 8 [63] = 6 := by decide
  dsimp only [normalized] at hineq
  rw [hsp1, hsp2, hmd1, hmd2] at hineq
  have hpd1 : 5 ≤ projDim (ULift (ZMod 2)) counterG := by
    classical
    unfold projDim
    have hmem : 5 ∈ (Finset.range (counterG.length + 1)).filter (hasTor (ULift (ZMod 2)) counterG) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by decide, hasTor_counterG⟩
    exact Finset.le_sup (f := id) hmem
  have hpd2 : projDim (ULift (ZMod 2)) [63] ≤ 1 := by
    classical
    unfold projDim
    refine Finset.sup_le fun i hi => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hi
    have hlen : ([63] : List ℕ).length = 1 := rfl
    change i ≤ 1
    omega
  omega
