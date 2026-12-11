import OMAStatements.S_mo_99853

namespace OMA.P_mo_99853

open OMA.S_mo_99853

private lemma mem_filterMap_iff {α β : Type} {f : α → Option β} {l : List α} {y : β} :
    y ∈ l.filterMap f ↔ ∃ x ∈ l, f x = some y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filterMap_cons]
    cases h : f a with
    | none =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro ⟨x, hx, hfx⟩
        exact ⟨x, Or.inr hx, hfx⟩
      · rintro ⟨x, rfl | hx, hfx⟩
        · rw [h] at hfx
          cases hfx
        · exact ⟨x, hx, hfx⟩
    | some b =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨x, hx, hfx⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨x, Or.inr hx, hfx⟩
      · rintro ⟨x, rfl | hx, hfx⟩
        · rw [h] at hfx
          cases hfx
          exact Or.inl rfl
        · exact Or.inr ⟨x, hx, hfx⟩

private lemma mem_legalLeftBurned {V : Type} (G : ResourceGame V) (u v : V) (bL bR bL' bR' : Nat) :
    (v, bL', bR') ∈ legalLeftBurned G u bL bR ↔
      ∃ c, (v, c) ∈ G.leftMoves u ∧ c ≤ bL ∧ bL' = bL - c ∧ bR' = bR := by
  unfold legalLeftBurned
  rw [mem_filterMap_iff]
  constructor
  · rintro ⟨⟨v', c⟩, hmem, hsome⟩
    by_cases hc : c ≤ bL
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      exact ⟨c, hmem, hc, rfl, rfl⟩
    · simp [hc] at hsome
  · rintro ⟨c, hmem, hc, rfl, rfl⟩
    exact ⟨(v, c), hmem, by simp [hc]⟩

private lemma mem_legalRightBurned {V : Type} (G : ResourceGame V) (u v : V) (bL bR bL' bR' : Nat) :
    (v, bL', bR') ∈ legalRightBurned G u bL bR ↔
      ∃ c, (v, c) ∈ G.rightMoves u ∧ c ≤ bR ∧ bL' = bL ∧ bR' = bR - c := by
  unfold legalRightBurned
  rw [mem_filterMap_iff]
  constructor
  · rintro ⟨⟨v', c⟩, hmem, hsome⟩
    by_cases hc : c ≤ bR
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      exact ⟨c, hmem, hc, rfl, rfl⟩
    · simp [hc] at hsome
  · rintro ⟨c, hmem, hc, rfl, rfl⟩
    exact ⟨(v, c), hmem, by simp [hc]⟩

private lemma mem_legalLeftTransfer {V : Type} (G : ResourceGame V) (u v : V) (bL bR bL' bR' : Nat) :
    (v, bL', bR') ∈ legalLeftTransfer G u bL bR ↔
      ∃ c, (v, c) ∈ G.leftMoves u ∧ c ≤ bL ∧ bL' = bL - c ∧ bR' = bR + c := by
  unfold legalLeftTransfer
  rw [mem_filterMap_iff]
  constructor
  · rintro ⟨⟨v', c⟩, hmem, hsome⟩
    by_cases hc : c ≤ bL
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      exact ⟨c, hmem, hc, rfl, rfl⟩
    · simp [hc] at hsome
  · rintro ⟨c, hmem, hc, rfl, rfl⟩
    exact ⟨(v, c), hmem, by simp [hc]⟩

private lemma mem_legalRightTransfer {V : Type} (G : ResourceGame V) (u v : V) (bL bR bL' bR' : Nat) :
    (v, bL', bR') ∈ legalRightTransfer G u bL bR ↔
      ∃ c, (v, c) ∈ G.rightMoves u ∧ c ≤ bR ∧ bL' = bL + c ∧ bR' = bR - c := by
  unfold legalRightTransfer
  rw [mem_filterMap_iff]
  constructor
  · rintro ⟨⟨v', c⟩, hmem, hsome⟩
    by_cases hc : c ≤ bR
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      exact ⟨c, hmem, hc, rfl, rfl⟩
    · simp [hc] at hsome
  · rintro ⟨c, hmem, hc, rfl, rfl⟩
    exact ⟨(v, c), hmem, by simp [hc]⟩

private lemma leftWinsBurned_eq {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) :
    LeftWinsBurned G u bL bR ↔
      (∃ v c, ∃ (_ : (v, c) ∈ G.leftMoves u), c ≤ bL ∧
        ∀ w d, (w, d) ∈ G.rightMoves v → d ≤ bR → LeftWinsBurned G w (bL - c) (bR - d)) := by
  constructor
  · intro h; unfold LeftWinsBurned at h; exact h
  · intro h; unfold LeftWinsBurned; exact h

private lemma rightWinsBurned_eq {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) :
    RightWinsBurned G u bL bR ↔
      (∃ v c, ∃ (_ : (v, c) ∈ G.rightMoves u), c ≤ bR ∧
        ∀ w d, (w, d) ∈ G.leftMoves v → d ≤ bL → RightWinsBurned G w (bL - d) (bR - c)) := by
  constructor
  · intro h; unfold RightWinsBurned at h; exact h
  · intro h; unfold RightWinsBurned; exact h

private lemma leftWinsTransfer_eq {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) :
    LeftWinsTransfer G u bL bR ↔
      (∃ v c, ∃ (_ : (v, c) ∈ G.leftMoves u), c ≤ bL ∧
        ∀ w d, (w, d) ∈ G.rightMoves v → d ≤ bR + c →
          LeftWinsTransfer G w (bL - c + d) (bR + c - d)) := by
  constructor
  · intro h; unfold LeftWinsTransfer at h; exact h
  · intro h; unfold LeftWinsTransfer; exact h

private lemma rightWinsTransfer_eq {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) :
    RightWinsTransfer G u bL bR ↔
      (∃ v c, ∃ (_ : (v, c) ∈ G.rightMoves u), c ≤ bR ∧
        ∀ w d, (w, d) ∈ G.leftMoves v → d ≤ bL + c →
          RightWinsTransfer G w (bL + c - d) (bR - c + d)) := by
  constructor
  · intro h; unfold RightWinsTransfer at h; exact h
  · intro h; unfold RightWinsTransfer; exact h

private lemma leftWinsBurned_iff_aux {V : Type} (G : ResourceGame V) :
    ∀ k u bL bR, G.rank u ≤ k →
      (LeftWinsBurned G u bL bR ↔ LeftWinsGame (reduceBurnedAux G k u bL bR))
  | 0, u, bL, bR, hrk => by
    rw [leftWinsBurned_eq]
    constructor
    · rintro ⟨v, c, hv, _⟩
      have hlt := G.left_rank u v c hv
      omega
    · intro hg
      cases hg with
      | intro hmem _ => cases hmem
  | k + 1, u, bL, bR, hrk => by
    rw [leftWinsBurned_eq]
    constructor
    · rintro ⟨v, c, hv, hc, hcont⟩
      have hv_rk : G.rank v ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (G.left_rank u v c hv) hrk)
      have hv_mem : (v, bL - c, bR) ∈ legalLeftBurned G u bL bR :=
        (mem_legalLeftBurned G u v bL bR (bL - c) bR).mpr ⟨c, hv, hc, rfl, rfl⟩
      cases k with
      | zero =>
        refine LeftWinsGame.intro (gl := []) (gr := []) ?_ ?_
        · exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceBurnedAux G 0 v bL' bR')
            hv_mem
        · intro g' hg'
          cases hg'
      | succ k' =>
        refine LeftWinsGame.intro
          (gl := (legalLeftBurned G v (bL - c) bR).map (fun (v, bL', bR') => reduceBurnedAux G k' v bL' bR'))
          (gr := (legalRightBurned G v (bL - c) bR).map (fun (v, bL', bR') => reduceBurnedAux G k' v bL' bR')) ?_ ?_
        · exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceBurnedAux G (k' + 1) v bL' bR')
            hv_mem
        · intro g' hg'
          rw [List.mem_map] at hg'
          rcases hg' with ⟨⟨w, bL'', bR''⟩, hw_mem, rfl⟩
          rw [mem_legalRightBurned] at hw_mem
          rcases hw_mem with ⟨d, hd, hdb, rfl, rfl⟩
          have hw_rk : G.rank w ≤ k' := by
            have hlt := G.right_rank v w d hd
            omega
          exact (leftWinsBurned_iff_aux G k' w (bL - c) (bR - d) hw_rk).mp (hcont w d hd hdb)
    · intro hg
      cases hg with
      | intro hmem hcont =>
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨v, bL', bR'⟩, hv_mem, heq⟩
        rw [mem_legalLeftBurned] at hv_mem
        rcases hv_mem with ⟨c, hv, hc, hbL, hbR⟩
        have hv_rk : G.rank v ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (G.left_rank u v c hv) hrk)
        refine ⟨v, c, hv, hc, fun w d hw hd => ?_⟩
        cases k with
        | zero =>
          have hlt := G.right_rank v w d hw
          omega
        | succ k' =>
          rw [hbL, hbR] at heq
          simp only [reduceBurnedAux, Game.mk.injEq] at heq
          rw [← heq.2] at hcont
          have hg'_mem : reduceBurnedAux G k' w (bL - c) (bR - d) ∈
              (legalRightBurned G v (bL - c) bR).map
                (fun (v, bL', bR') => reduceBurnedAux G k' v bL' bR') := by
            exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceBurnedAux G k' v bL' bR')
              ((mem_legalRightBurned G v w (bL - c) bR (bL - c) (bR - d)).mpr
                ⟨d, hw, hd, rfl, rfl⟩)
          have hw_rk : G.rank w ≤ k' := by
            have hlt := G.right_rank v w d hw
            omega
          exact (leftWinsBurned_iff_aux G k' w (bL - c) (bR - d) hw_rk).mpr (hcont _ hg'_mem)

private lemma rightWinsBurned_iff_aux {V : Type} (G : ResourceGame V) :
    ∀ k u bL bR, G.rank u ≤ k →
      (RightWinsBurned G u bL bR ↔ RightWinsGame (reduceBurnedAux G k u bL bR))
  | 0, u, bL, bR, hrk => by
    rw [rightWinsBurned_eq]
    constructor
    · rintro ⟨v, c, hv, _⟩
      have hlt := G.right_rank u v c hv
      omega
    · intro hg
      cases hg with
      | intro hmem _ => cases hmem
  | k + 1, u, bL, bR, hrk => by
    rw [rightWinsBurned_eq]
    constructor
    · rintro ⟨v, c, hv, hc, hcont⟩
      have hv_rk : G.rank v ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (G.right_rank u v c hv) hrk)
      have hv_mem : (v, bL, bR - c) ∈ legalRightBurned G u bL bR :=
        (mem_legalRightBurned G u v bL bR bL (bR - c)).mpr ⟨c, hv, hc, rfl, rfl⟩
      cases k with
      | zero =>
        refine RightWinsGame.intro (gl := []) (gr := []) ?_ ?_
        · exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceBurnedAux G 0 v bL' bR')
            hv_mem
        · intro g' hg'
          cases hg'
      | succ k' =>
        refine RightWinsGame.intro
          (gl := (legalLeftBurned G v bL (bR - c)).map (fun (v, bL', bR') => reduceBurnedAux G k' v bL' bR'))
          (gr := (legalRightBurned G v bL (bR - c)).map (fun (v, bL', bR') => reduceBurnedAux G k' v bL' bR')) ?_ ?_
        · exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceBurnedAux G (k' + 1) v bL' bR')
            hv_mem
        · intro g' hg'
          rw [List.mem_map] at hg'
          rcases hg' with ⟨⟨w, bL'', bR''⟩, hw_mem, rfl⟩
          rw [mem_legalLeftBurned] at hw_mem
          rcases hw_mem with ⟨d, hd, hdb, rfl, rfl⟩
          have hw_rk : G.rank w ≤ k' := by
            have hlt := G.left_rank v w d hd
            omega
          exact (rightWinsBurned_iff_aux G k' w (bL - d) (bR - c) hw_rk).mp (hcont w d hd hdb)
    · intro hg
      cases hg with
      | intro hmem hcont =>
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨v, bL', bR'⟩, hv_mem, heq⟩
        rw [mem_legalRightBurned] at hv_mem
        rcases hv_mem with ⟨c, hv, hc, hbL, hbR⟩
        have hv_rk : G.rank v ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (G.right_rank u v c hv) hrk)
        refine ⟨v, c, hv, hc, fun w d hw hd => ?_⟩
        cases k with
        | zero =>
          have hlt := G.left_rank v w d hw
          omega
        | succ k' =>
          rw [hbL, hbR] at heq
          simp only [reduceBurnedAux, Game.mk.injEq] at heq
          rw [← heq.1] at hcont
          have hg'_mem : reduceBurnedAux G k' w (bL - d) (bR - c) ∈
              (legalLeftBurned G v bL (bR - c)).map
                (fun (v, bL', bR') => reduceBurnedAux G k' v bL' bR') := by
            exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceBurnedAux G k' v bL' bR')
              ((mem_legalLeftBurned G v w bL (bR - c) (bL - d) (bR - c)).mpr
                ⟨d, hw, hd, rfl, rfl⟩)
          have hw_rk : G.rank w ≤ k' := by
            have hlt := G.left_rank v w d hw
            omega
          exact (rightWinsBurned_iff_aux G k' w (bL - d) (bR - c) hw_rk).mpr (hcont _ hg'_mem)

private lemma leftWinsTransfer_iff_aux {V : Type} (G : ResourceGame V) :
    ∀ k u bL bR, G.rank u ≤ k →
      (LeftWinsTransfer G u bL bR ↔ LeftWinsGame (reduceTransferAux G k u bL bR))
  | 0, u, bL, bR, hrk => by
    rw [leftWinsTransfer_eq]
    constructor
    · rintro ⟨v, c, hv, _⟩
      have hlt := G.left_rank u v c hv
      omega
    · intro hg
      cases hg with
      | intro hmem _ => cases hmem
  | k + 1, u, bL, bR, hrk => by
    rw [leftWinsTransfer_eq]
    constructor
    · rintro ⟨v, c, hv, hc, hcont⟩
      have hv_rk : G.rank v ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (G.left_rank u v c hv) hrk)
      have hv_mem : (v, bL - c, bR + c) ∈ legalLeftTransfer G u bL bR :=
        (mem_legalLeftTransfer G u v bL bR (bL - c) (bR + c)).mpr ⟨c, hv, hc, rfl, rfl⟩
      cases k with
      | zero =>
        refine LeftWinsGame.intro (gl := []) (gr := []) ?_ ?_
        · exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceTransferAux G 0 v bL' bR')
            hv_mem
        · intro g' hg'
          cases hg'
      | succ k' =>
        refine LeftWinsGame.intro
          (gl := (legalLeftTransfer G v (bL - c) (bR + c)).map (fun (v, bL', bR') => reduceTransferAux G k' v bL' bR'))
          (gr := (legalRightTransfer G v (bL - c) (bR + c)).map (fun (v, bL', bR') => reduceTransferAux G k' v bL' bR')) ?_ ?_
        · exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceTransferAux G (k' + 1) v bL' bR')
            hv_mem
        · intro g' hg'
          rw [List.mem_map] at hg'
          rcases hg' with ⟨⟨w, bL'', bR''⟩, hw_mem, rfl⟩
          rw [mem_legalRightTransfer] at hw_mem
          rcases hw_mem with ⟨d, hd, hdb, rfl, rfl⟩
          have hw_rk : G.rank w ≤ k' := by
            have hlt := G.right_rank v w d hd
            omega
          exact (leftWinsTransfer_iff_aux G k' w (bL - c + d) (bR + c - d) hw_rk).mp
            (hcont w d hd hdb)
    · intro hg
      cases hg with
      | intro hmem hcont =>
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨v, bL', bR'⟩, hv_mem, heq⟩
        rw [mem_legalLeftTransfer] at hv_mem
        rcases hv_mem with ⟨c, hv, hc, rfl, rfl⟩
        have hv_rk : G.rank v ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (G.left_rank u v c hv) hrk)
        refine ⟨v, c, hv, hc, fun w d hw hd => ?_⟩
        cases k with
        | zero =>
          have hlt := G.right_rank v w d hw
          omega
        | succ k' =>
          simp only [reduceTransferAux, Game.mk.injEq] at heq
          rcases heq with ⟨_, rfl⟩
          have hg'_mem : reduceTransferAux G k' w (bL - c + d) (bR + c - d) ∈
              (legalRightTransfer G v (bL - c) (bR + c)).map
                (fun (v, bL', bR') => reduceTransferAux G k' v bL' bR') := by
            exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceTransferAux G k' v bL' bR')
              ((mem_legalRightTransfer G v w (bL - c) (bR + c) (bL - c + d) (bR + c - d)).mpr
                ⟨d, hw, hd, rfl, rfl⟩)
          have hw_rk : G.rank w ≤ k' := by
            have hlt := G.right_rank v w d hw
            omega
          exact (leftWinsTransfer_iff_aux G k' w (bL - c + d) (bR + c - d) hw_rk).mpr
            (hcont _ hg'_mem)

private lemma rightWinsTransfer_iff_aux {V : Type} (G : ResourceGame V) :
    ∀ k u bL bR, G.rank u ≤ k →
      (RightWinsTransfer G u bL bR ↔ RightWinsGame (reduceTransferAux G k u bL bR))
  | 0, u, bL, bR, hrk => by
    rw [rightWinsTransfer_eq]
    constructor
    · rintro ⟨v, c, hv, _⟩
      have hlt := G.right_rank u v c hv
      omega
    · intro hg
      cases hg with
      | intro hmem _ => cases hmem
  | k + 1, u, bL, bR, hrk => by
    rw [rightWinsTransfer_eq]
    constructor
    · rintro ⟨v, c, hv, hc, hcont⟩
      have hv_rk : G.rank v ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (G.right_rank u v c hv) hrk)
      have hv_mem : (v, bL + c, bR - c) ∈ legalRightTransfer G u bL bR :=
        (mem_legalRightTransfer G u v bL bR (bL + c) (bR - c)).mpr ⟨c, hv, hc, rfl, rfl⟩
      cases k with
      | zero =>
        refine RightWinsGame.intro (gl := []) (gr := []) ?_ ?_
        · exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceTransferAux G 0 v bL' bR')
            hv_mem
        · intro g' hg'
          cases hg'
      | succ k' =>
        refine RightWinsGame.intro
          (gl := (legalLeftTransfer G v (bL + c) (bR - c)).map (fun (v, bL', bR') => reduceTransferAux G k' v bL' bR'))
          (gr := (legalRightTransfer G v (bL + c) (bR - c)).map (fun (v, bL', bR') => reduceTransferAux G k' v bL' bR')) ?_ ?_
        · exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceTransferAux G (k' + 1) v bL' bR')
            hv_mem
        · intro g' hg'
          rw [List.mem_map] at hg'
          rcases hg' with ⟨⟨w, bL'', bR''⟩, hw_mem, rfl⟩
          rw [mem_legalLeftTransfer] at hw_mem
          rcases hw_mem with ⟨d, hd, hdb, rfl, rfl⟩
          have hw_rk : G.rank w ≤ k' := by
            have hlt := G.left_rank v w d hd
            omega
          exact (rightWinsTransfer_iff_aux G k' w (bL + c - d) (bR - c + d) hw_rk).mp
            (hcont w d hd hdb)
    · intro hg
      cases hg with
      | intro hmem hcont =>
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨v, bL', bR'⟩, hv_mem, heq⟩
        rw [mem_legalRightTransfer] at hv_mem
        rcases hv_mem with ⟨c, hv, hc, rfl, rfl⟩
        have hv_rk : G.rank v ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (G.right_rank u v c hv) hrk)
        refine ⟨v, c, hv, hc, fun w d hw hd => ?_⟩
        cases k with
        | zero =>
          have hlt := G.left_rank v w d hw
          omega
        | succ k' =>
          simp only [reduceTransferAux, Game.mk.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          have hg'_mem : reduceTransferAux G k' w (bL + c - d) (bR - c + d) ∈
              (legalLeftTransfer G v (bL + c) (bR - c)).map
                (fun (v, bL', bR') => reduceTransferAux G k' v bL' bR') := by
            exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceTransferAux G k' v bL' bR')
              ((mem_legalLeftTransfer G v w (bL + c) (bR - c) (bL + c - d) (bR - c + d)).mpr
                ⟨d, hw, hd, rfl, rfl⟩)
          have hw_rk : G.rank w ≤ k' := by
            have hlt := G.left_rank v w d hw
            omega
          exact (rightWinsTransfer_iff_aux G k' w (bL + c - d) (bR - c + d) hw_rk).mpr
            (hcont _ hg'_mem)

private lemma leftSecondWinsBurned_iff_game {V : Type} (G : ResourceGame V) (u : V) (bL bR : Nat) :
    LeftSecondWinsBurned G u bL bR ↔ LeftSecondWinsGame (reduceBurned G u bL bR) := by
  unfold LeftSecondWinsBurned reduceBurned
  cases hrk : G.rank u with
  | zero =>
    simp only [reduceBurnedAux, LeftSecondWinsGame]
    constructor
    · intro _ g hg
      cases hg
    · intro _ v c hv _
      have hlt := G.right_rank u v c hv
      omega
  | succ k =>
    simp only [reduceBurnedAux, LeftSecondWinsGame]
    constructor
    · intro h g hg
      rw [List.mem_map] at hg
      rcases hg with ⟨⟨v, bL', bR'⟩, hv_mem, rfl⟩
      rw [mem_legalRightBurned] at hv_mem
      rcases hv_mem with ⟨c, hv, hc, hbL, hbR⟩
      have hv_rk : G.rank v ≤ k := by
        have hlt := G.right_rank u v c hv
        omega
      rw [hbL, hbR]
      exact (leftWinsBurned_iff_aux G k v bL (bR - c) hv_rk).mp (h v c hv hc)
    · intro h v c hv hc
      have hv_rk : G.rank v ≤ k := by
        have hlt := G.right_rank u v c hv
        omega
      have hg_mem : reduceBurnedAux G k v bL (bR - c) ∈
          (legalRightBurned G u bL bR).map (fun (v, bL', bR') => reduceBurnedAux G k v bL' bR') := by
        exact List.mem_map_of_mem (f := fun (v, bL', bR') => reduceBurnedAux G k v bL' bR')
          ((mem_legalRightBurned G u v bL bR bL (bR - c)).mpr ⟨c, hv, hc, rfl, rfl⟩)
      exact (leftWinsBurned_iff_aux G k v bL (bR - c) hv_rk).mpr (h _ hg_mem)

private lemma list_exists_or_forall_not {α : Type} {P : α → Prop} (l : List α)
    (hdec : ∀ x ∈ l, P x ∨ ¬ P x) : (∃ x ∈ l, P x) ∨ (∀ x ∈ l, ¬ P x) := by
  induction l with
  | nil => exact Or.inr fun _ h => nomatch h
  | cons a t ih =>
    have ha := hdec a List.mem_cons_self
    have ht := ih fun x hx => hdec x (List.mem_cons_of_mem a hx)
    rcases ha with hpa | hna
    · exact Or.inl ⟨a, List.mem_cons_self, hpa⟩
    · rcases ht with ⟨x, hx, hpx⟩ | hnt
      · exact Or.inl ⟨x, List.mem_cons_of_mem a hx, hpx⟩
      · exact Or.inr fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hna
          · exact hnt x hx'

private lemma determinacy_aux {V : Type} (G : ResourceGame V) :
    ∀ k u bL bR, G.rank u ≤ k →
      (LeftWinsBurned G u bL bR ∨ ¬ LeftWinsBurned G u bL bR) ∧
      (RightWinsBurned G u bL bR ∨ ¬ RightWinsBurned G u bL bR) ∧
      (LeftSecondWinsBurned G u bL bR ↔ ¬ RightWinsBurned G u bL bR) := by
  intro k
  induction k with
  | zero =>
    intro u bL bR hrk
    refine ⟨Or.inr ?_, Or.inr ?_, ?_⟩
    · rw [leftWinsBurned_eq]; rintro ⟨v, c, hv, _⟩
      have hlt := G.left_rank u v c hv
      omega
    · rw [rightWinsBurned_eq]; rintro ⟨v, c, hv, _⟩
      have hlt := G.right_rank u v c hv
      omega
    · constructor
      · intro _; rw [rightWinsBurned_eq]; rintro ⟨v, c, hv, _⟩
        have hlt := G.right_rank u v c hv
        omega
      · intro _ v c hv _
        have hlt := G.right_rank u v c hv
        omega
  | succ k ih =>
    intro u bL bR hrk
    have hL_dec : ∀ vc ∈ G.leftMoves u,
        (vc.2 ≤ bL ∧ ∀ w d, (w, d) ∈ G.rightMoves vc.1 → d ≤ bR →
          LeftWinsBurned G w (bL - vc.2) (bR - d)) ∨
        ¬ (vc.2 ≤ bL ∧ ∀ w d, (w, d) ∈ G.rightMoves vc.1 → d ≤ bR →
          LeftWinsBurned G w (bL - vc.2) (bR - d)) := by
      rintro ⟨v, c⟩ hvc
      by_cases hc : c ≤ bL
      · have hsub : ∀ wd ∈ G.rightMoves v,
            (wd.2 ≤ bR ∧ ¬ LeftWinsBurned G wd.1 (bL - c) (bR - wd.2)) ∨
            ¬ (wd.2 ≤ bR ∧ ¬ LeftWinsBurned G wd.1 (bL - c) (bR - wd.2)) := by
          rintro ⟨w, d⟩ hwd
          by_cases hd : d ≤ bR
          · have hw_rk : G.rank w ≤ k := by
              have h1 := G.left_rank u v c hvc
              have h2 := G.right_rank v w d hwd
              omega
            rcases (ih w (bL - c) (bR - d) hw_rk).1 with hw_win | hw_lose
            · exact Or.inr fun ⟨_, hno⟩ => hno hw_win
            · exact Or.inl ⟨hd, hw_lose⟩
          · exact Or.inr fun ⟨h, _⟩ => hd h
        rcases list_exists_or_forall_not (G.rightMoves v) hsub with
          ⟨⟨w, d⟩, hwd, hd, hno⟩ | hall
        · exact Or.inr fun ⟨_, hcont⟩ => hno (hcont w d hwd hd)
        · exact Or.inl ⟨hc, fun w d hwd hd => by
            have hw_rk : G.rank w ≤ k := by
              have h1 := G.left_rank u v c hvc
              have h2 := G.right_rank v w d hwd
              omega
            rcases (ih w (bL - c) (bR - d) hw_rk).1 with hw_win | hw_lose
            · exact hw_win
            · exact absurd ⟨hd, hw_lose⟩ (hall (w, d) hwd)⟩
      · exact Or.inr fun ⟨h, _⟩ => hc h
    have hR_dec : ∀ vc ∈ G.rightMoves u,
        (vc.2 ≤ bR ∧ ∀ w d, (w, d) ∈ G.leftMoves vc.1 → d ≤ bL →
          RightWinsBurned G w (bL - d) (bR - vc.2)) ∨
        ¬ (vc.2 ≤ bR ∧ ∀ w d, (w, d) ∈ G.leftMoves vc.1 → d ≤ bL →
          RightWinsBurned G w (bL - d) (bR - vc.2)) := by
      rintro ⟨v, c⟩ hvc
      by_cases hc : c ≤ bR
      · have hsub : ∀ wd ∈ G.leftMoves v,
            (wd.2 ≤ bL ∧ ¬ RightWinsBurned G wd.1 (bL - wd.2) (bR - c)) ∨
            ¬ (wd.2 ≤ bL ∧ ¬ RightWinsBurned G wd.1 (bL - wd.2) (bR - c)) := by
          rintro ⟨w, d⟩ hwd
          by_cases hd : d ≤ bL
          · have hw_rk : G.rank w ≤ k := by
              have h1 := G.right_rank u v c hvc
              have h2 := G.left_rank v w d hwd
              omega
            rcases (ih w (bL - d) (bR - c) hw_rk).2.1 with hw_win | hw_lose
            · exact Or.inr fun ⟨_, hno⟩ => hno hw_win
            · exact Or.inl ⟨hd, hw_lose⟩
          · exact Or.inr fun ⟨h, _⟩ => hd h
        rcases list_exists_or_forall_not (G.leftMoves v) hsub with
          ⟨⟨w, d⟩, hwd, hd, hno⟩ | hall
        · exact Or.inr fun ⟨_, hcont⟩ => hno (hcont w d hwd hd)
        · exact Or.inl ⟨hc, fun w d hwd hd => by
            have hw_rk : G.rank w ≤ k := by
              have h1 := G.right_rank u v c hvc
              have h2 := G.left_rank v w d hwd
              omega
            rcases (ih w (bL - d) (bR - c) hw_rk).2.1 with hw_win | hw_lose
            · exact hw_win
            · exact absurd ⟨hd, hw_lose⟩ (hall (w, d) hwd)⟩
      · exact Or.inr fun ⟨h, _⟩ => hc h
    refine ⟨?_, ?_, ?_⟩
    · rw [leftWinsBurned_eq]
      rcases list_exists_or_forall_not (G.leftMoves u) hL_dec with
        ⟨⟨v, c⟩, hvc, hc, hcont⟩ | hall
      · exact Or.inl ⟨v, c, hvc, hc, hcont⟩
      · exact Or.inr fun ⟨v, c, hvc, hc, hcont⟩ => hall (v, c) hvc ⟨hc, hcont⟩
    · rw [rightWinsBurned_eq]
      rcases list_exists_or_forall_not (G.rightMoves u) hR_dec with
        ⟨⟨v, c⟩, hvc, hc, hcont⟩ | hall
      · exact Or.inl ⟨v, c, hvc, hc, hcont⟩
      · exact Or.inr fun ⟨v, c, hvc, hc, hcont⟩ => hall (v, c) hvc ⟨hc, hcont⟩
    · constructor
      · intro h2 hR; rw [rightWinsBurned_eq] at hR; rcases hR with ⟨v, c, hvc, hc, hcont⟩
        have hv_win := h2 v c hvc hc; rw [leftWinsBurned_eq] at hv_win; rcases hv_win with ⟨w, d, hwd, hd, hLcont⟩
        have hw_rk : G.rank w ≤ k := by
          have h1 := G.right_rank u v c hvc
          have h2' := G.left_rank v w d hwd
          omega
        have hRwin := hcont w d hwd hd
        have hL2 : LeftSecondWinsBurned G w (bL - d) (bR - c) := fun x e hxe he =>
          hLcont x e hxe he
        exact (ih w (bL - d) (bR - c) hw_rk).2.2.mp hL2 hRwin
      · intro hno v c hvc hc
        have hnot : ¬ (c ≤ bR ∧ ∀ w d, (w, d) ∈ G.leftMoves v → d ≤ bL →
            RightWinsBurned G w (bL - d) (bR - c)) :=
          fun ⟨_, hcont⟩ => hno ((rightWinsBurned_eq G u bL bR).mpr ⟨v, c, hvc, hc, hcont⟩)
        have hsub : ∀ wd ∈ G.leftMoves v,
            (wd.2 ≤ bL ∧ ¬ RightWinsBurned G wd.1 (bL - wd.2) (bR - c)) ∨
            ¬ (wd.2 ≤ bL ∧ ¬ RightWinsBurned G wd.1 (bL - wd.2) (bR - c)) := by
          rintro ⟨w, d⟩ hwd
          by_cases hd : d ≤ bL
          · have hw_rk : G.rank w ≤ k := by
              have h1 := G.right_rank u v c hvc
              have h2' := G.left_rank v w d hwd
              omega
            rcases (ih w (bL - d) (bR - c) hw_rk).2.1 with hw_win | hw_lose
            · exact Or.inr fun ⟨_, hno'⟩ => hno' hw_win
            · exact Or.inl ⟨hd, hw_lose⟩
          · exact Or.inr fun ⟨h, _⟩ => hd h
        rcases list_exists_or_forall_not (G.leftMoves v) hsub with
          ⟨⟨w, d⟩, hwd, hd, hno'⟩ | hall
        · have hw_rk : G.rank w ≤ k := by
            have h1 := G.right_rank u v c hvc
            have h2' := G.left_rank v w d hwd
            omega
          have hL2 : LeftSecondWinsBurned G w (bL - d) (bR - c) :=
            (ih w (bL - d) (bR - c) hw_rk).2.2.mpr hno'
          exact (leftWinsBurned_eq G v bL (bR - c)).mpr ⟨w, d, hwd, hd, fun x e hxe he => hL2 x e hxe he⟩
        · exfalso
          apply hnot
          refine ⟨hc, fun w d hwd hd => ?_⟩
          have hw_rk : G.rank w ≤ k := by
            have h1 := G.right_rank u v c hvc
            have h2' := G.left_rank v w d hwd
            omega
          rcases (ih w (bL - d) (bR - c) hw_rk).2.1 with hw_win | hw_lose
          · exact hw_win
          · exact absurd ⟨hd, hw_lose⟩ (hall (w, d) hwd)

private lemma budget_monotone_aux {V : Type} (G : ResourceGame V) :
    ∀ k u bL bL' bR bR', G.rank u ≤ k → bL ≤ bL' → bR' ≤ bR →
      LeftWinsBurned G u bL bR → LeftWinsBurned G u bL' bR' := by
  intro k
  induction k with
  | zero =>
    intro u bL bL' bR bR' hrk _ _ hL; rw [leftWinsBurned_eq] at hL; rcases hL with ⟨v, c, hv, _⟩
    have hlt := G.left_rank u v c hv
    omega
  | succ k ih =>
    intro u bL bL' bR bR' hrk hbL hbR hL; rw [leftWinsBurned_eq] at hL ⊢; rcases hL with ⟨v, c, hv, hc, hcont⟩
    refine ⟨v, c, hv, Nat.le_trans hc hbL, fun w d hw hd => ?_⟩
    have hw_rk : G.rank w ≤ k := by
      have h1 := G.left_rank u v c hv
      have h2 := G.right_rank v w d hw
      omega
    exact ih w (bL - c) (bL' - c) (bR - d) (bR' - d) hw_rk
      (Nat.sub_le_sub_right hbL c) (Nat.sub_le_sub_right hbR d)
      (hcont w d hw (Nat.le_trans hd hbR))

private lemma reachBurned_bound {n : Nat} (G : ResourceGame (Fin n)) (u v : Fin n)
    (bL bR x y : Nat) (h : ReachBurned G (u, bL, bR) (v, x, y)) : x ≤ bL ∧ y ≤ bR := by
  have hgen : ∀ s₁ s₂, ReachBurned G s₁ s₂ → s₂.2.1 ≤ s₁.2.1 ∧ s₂.2.2 ≤ s₁.2.2 := by
    intro s₁ s₂ hr
    induction hr with
    | refl _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | leftStep hstep _ ih =>
      rw [mem_legalLeftBurned] at hstep
      rcases hstep with ⟨c, _, hc, rfl, rfl⟩
      exact ⟨Nat.le_trans ih.1 (Nat.sub_le _ _), ih.2⟩
    | rightStep hstep _ ih =>
      rw [mem_legalRightBurned] at hstep
      rcases hstep with ⟨c, _, hc, rfl, rfl⟩
      exact ⟨ih.1, Nat.le_trans ih.2 (Nat.sub_le _ _)⟩
  exact hgen (u, bL, bR) (v, x, y) h

private lemma reachTransfer_bound {n : Nat} (G : ResourceGame (Fin n)) (u v : Fin n)
    (bL bR x y : Nat) (h : ReachTransfer G (u, bL, bR) (v, x, y)) :
    x + y = bL + bR ∧ x ≤ bL + bR := by
  have hgen : ∀ s₁ s₂, ReachTransfer G s₁ s₂ → s₂.2.1 + s₂.2.2 = s₁.2.1 + s₁.2.2 := by
    intro s₁ s₂ hr
    induction hr with
    | refl _ => rfl
    | leftStep hstep _ ih =>
      rw [mem_legalLeftTransfer] at hstep
      rcases hstep with ⟨c, _, hc, rfl, rfl⟩
      dsimp only at ih ⊢; omega
    | rightStep hstep _ ih =>
      rw [mem_legalRightTransfer] at hstep
      rcases hstep with ⟨c, _, hc, rfl, rfl⟩
      dsimp only at ih ⊢; omega
  have heq := hgen (u, bL, bR) (v, x, y) h
  dsimp only at heq; exact ⟨heq, by omega⟩

private lemma chainGame_leftMoves_odd (B m : Nat) (hm : 2 * m + 1 < 2 * B + 2) :
    (chainGame B).leftMoves ⟨2 * m + 1, hm⟩ = [(⟨2 * m, by omega⟩, 1)] := by
  unfold chainGame
  dsimp only
  have hu : 0 < (⟨2 * m + 1, hm⟩ : Fin (2 * B + 2)).val ∧
      (⟨2 * m + 1, hm⟩ : Fin (2 * B + 2)).val % 2 = 1 := by dsimp; omega
  rw [dif_pos hu]
  congr 1

private lemma chainGame_rightMoves_zero (B : Nat) :
    (chainGame B).rightMoves ⟨0, by omega⟩ = [] := by
  unfold chainGame
  dsimp only
  have h0 : ¬ (0 < (⟨0, by omega⟩ : Fin (2 * B + 2)).val ∧
      (⟨0, by omega⟩ : Fin (2 * B + 2)).val % 2 = 0) := by dsimp; omega
  exact dif_neg h0

private lemma chainGame_rightMoves_even (B m : Nat) (hm : 2 * m + 2 < 2 * B + 2) :
    (chainGame B).rightMoves ⟨2 * m + 2, hm⟩ = [(⟨2 * m + 1, by omega⟩, 0)] := by
  unfold chainGame
  dsimp only
  have hu : 0 < (⟨2 * m + 2, hm⟩ : Fin (2 * B + 2)).val ∧
      (⟨2 * m + 2, hm⟩ : Fin (2 * B + 2)).val % 2 = 0 := by dsimp; omega
  rw [dif_pos hu]
  congr 1

private lemma chainGame_threshold (B m k : Nat) (hm : 2 * m + 1 < 2 * B + 2) :
    LeftWinsBurned (chainGame B) ⟨2 * m + 1, hm⟩ k 0 ↔ m + 1 ≤ k := by
  induction m generalizing k with
  | zero =>
    rw [leftWinsBurned_eq]
    constructor
    · rintro ⟨v, c, hv, hc, _⟩
      rw [chainGame_leftMoves_odd B 0 hm, List.mem_singleton, Prod.mk.injEq] at hv
      rcases hv with ⟨_, rfl⟩
      omega
    · intro hk
      refine ⟨⟨0, by omega⟩, 1, ?_, hk, fun w d hw _ => ?_⟩
      · rw [chainGame_leftMoves_odd B 0 hm, List.mem_singleton]
      · rw [chainGame_rightMoves_zero] at hw
        cases hw
  | succ m ih =>
    have hm' : 2 * m + 1 < 2 * B + 2 := by omega
    have hm_even : 2 * m + 2 < 2 * B + 2 := by omega
    rw [leftWinsBurned_eq]
    constructor
    · rintro ⟨v, c, hv, hc, hcont⟩
      rw [chainGame_leftMoves_odd B (m + 1) hm, List.mem_singleton, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      have hw_mem : (⟨2 * m + 1, hm'⟩, 0) ∈ (chainGame B).rightMoves ⟨2 * m + 2, hm_even⟩ := by
        rw [chainGame_rightMoves_even B m hm_even, List.mem_singleton]
      have hrec := hcont ⟨2 * m + 1, hm'⟩ 0 hw_mem (Nat.zero_le 0)
      have hsub := (ih (k - 1) hm').mp hrec
      omega
    · intro hk
      refine ⟨⟨2 * m + 2, hm_even⟩, 1, ?_, by omega, fun w d hw _ => ?_⟩
      · rw [chainGame_leftMoves_odd B (m + 1) hm, List.mem_singleton]
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · rw [chainGame_rightMoves_even B m hm_even, List.mem_singleton, Prod.mk.injEq] at hw
        rcases hw with ⟨rfl, rfl⟩
        exact (ih (k - 1) hm').mpr (by omega)

end OMA.P_mo_99853

theorem OMA.solution : type_of% @OMA.S_mo_99853.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V G u bL bR
    exact ⟨OMA.P_mo_99853.leftWinsBurned_iff_aux G (G.rank u) u bL bR (Nat.le_refl _),
      OMA.P_mo_99853.rightWinsBurned_iff_aux G (G.rank u) u bL bR (Nat.le_refl _),
      OMA.P_mo_99853.leftWinsTransfer_iff_aux G (G.rank u) u bL bR (Nat.le_refl _),
      OMA.P_mo_99853.rightWinsTransfer_iff_aux G (G.rank u) u bL bR (Nat.le_refl _)⟩
  · intro V G u bL bR
    exact ⟨OMA.P_mo_99853.leftSecondWinsBurned_iff_game G u bL bR,
      (OMA.P_mo_99853.determinacy_aux G (G.rank u) u bL bR (Nat.le_refl _)).2.2⟩
  · intro V G u bL bL' bR bR' hbL hbR h
    exact OMA.P_mo_99853.budget_monotone_aux G (G.rank u) u bL bL' bR bR' (Nat.le_refl _) hbL hbR h
  · exact OMA.P_mo_99853.reachBurned_bound
  · exact OMA.P_mo_99853.reachTransfer_bound
  · exact OMA.P_mo_99853.chainGame_threshold
