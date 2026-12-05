import OMAStatements.S_mo_285301

open scoped BigOperators

namespace OMA.S_mo_285301

private def leftSide (t : ℕ) : Finset (Cell t) :=
  insert Cell.leftTip (Finset.univ.image Cell.left)

private theorem leftCoreCard (t : ℕ) :
    (Finset.univ.image (@Cell.left t)).card = t + 2 := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => Cell.left.inj h)]
  simp

private theorem rightCoreCard (t : ℕ) :
    (Finset.univ.image (@Cell.right t)).card = t + 2 := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => Cell.right.inj h)]
  simp

private theorem cellTriangleFree (t : ℕ) : SimpleTriangleFree (inside t) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i | _ | _ | _) <;> simp [inside]
  · rintro (i | i | _ | _ | _) (j | j | _ | _ | _) <;> simp [inside]
  · rintro (i | i | _ | _ | _) (j | j | _ | _ | _) h (k | k | _ | _ | _) hk <;>
      simp [inside] at *

private theorem insideCard {t : ℕ} (c : Cell t) (hc : c ≠ Cell.socket) :
    (inside t c).card = t + 3 := by
  cases c <;>
    simp_all [inside, Finset.card_insert_of_notMem, leftCoreCard, rightCoreCard]

private theorem socketCard (t : ℕ) : (inside t Cell.socket).card = 2 := by
  simp [inside, Finset.card_insert_of_notMem]

private theorem cellCard (t : ℕ) : Fintype.card (Cell t) = 2 * (t + 3) + 1 := by
  let e : Cell t ≃ Fin (t + 2) ⊕ Fin (t + 2) ⊕ (Unit ⊕ Unit ⊕ Unit) :=
    { toFun := fun
        | .left i => .inl i
        | .right i => .inr (.inl i)
        | .leftTip => .inr (.inr (.inl ()))
        | .rightTip => .inr (.inr (.inr (.inl ())))
        | .socket => .inr (.inr (.inr (.inr ())))
      invFun := fun
        | .inl i => .left i
        | .inr (.inl i) => .right i
        | .inr (.inr (.inl _)) => .leftTip
        | .inr (.inr (.inr (.inl _))) => .rightTip
        | .inr (.inr (.inr (.inr _))) => .socket
      left_inv := by rintro (i | i | _ | _ | _) <;> rfl
      right_inv := by rintro (i | i | _ | _ | _) <;> rfl }
  rw [Fintype.card_congr e]
  simp
  omega

private theorem leftSideCard (t : ℕ) : (leftSide t).card = t + 3 := by
  rw [leftSide, Finset.card_insert_of_notMem (by simp), leftCoreCard]

private theorem leftSideIndependent (t : ℕ) : Independent (inside t) (leftSide t) := by
  rintro (i | i | _ | _ | _) hx (j | j | _ | _ | _) hy <;>
    simp [leftSide, inside] at *

private theorem socketNotInLeftSide (t : ℕ) : Cell.socket ∉ leftSide t := by
  simp [leftSide]

private theorem cellBoundWithCore {t : ℕ} {s core : Finset (Cell t)} {tip : Cell t}
    (hs : Independent (inside t) s) (hc : core.card = t + 2)
    (ht : tip ∈ inside t Cell.socket) (hsub : s ⊆ insert Cell.socket (insert tip core)) :
    s.card ≤ t + 3 := by
  by_cases hsocket : Cell.socket ∈ s
  · have htip : tip ∉ s := fun hm => hs _ hsocket _ hm ht
    calc
      s.card ≤ (insert Cell.socket core).card := by
        apply Finset.card_le_card
        intro c hm
        simpa [Finset.mem_insert, show c ≠ tip from fun h => htip (h ▸ hm)] using hsub hm
      _ ≤ core.card + 1 := Finset.card_insert_le _ _
      _ = t + 3 := by rw [hc]
  · calc
      s.card ≤ (insert tip core).card := by
        apply Finset.card_le_card
        intro c hm
        simpa [Finset.mem_insert, show c ≠ Cell.socket from fun h => hsocket (h ▸ hm)]
          using hsub hm
      _ ≤ core.card + 1 := Finset.card_insert_le _ _
      _ = t + 3 := by rw [hc]

private theorem cellBound {t : ℕ} {s : Finset (Cell t)} (hs : Independent (inside t) s) :
    s.card ≤ t + 3 := by
  by_cases hleft : ∃ i, Cell.left i ∈ s
  · obtain ⟨i, hi⟩ := hleft
    apply cellBoundWithCore hs (leftCoreCard t) (tip := Cell.leftTip) (by simp [inside])
    rintro (j | j | _ | _ | _) hj
    all_goals first | (simp; done) | exact (hs _ hi _ hj (by simp [inside])).elim
  · by_cases hright : ∃ i, Cell.right i ∈ s
    · obtain ⟨i, hi⟩ := hright
      apply cellBoundWithCore hs (rightCoreCard t) (tip := Cell.rightTip) (by simp [inside])
      rintro (j | j | _ | _ | _) hj
      all_goals first | (simp; done) | exact (hs _ hi _ hj (by simp [inside])).elim
    · calc
        s.card ≤ ({Cell.socket, Cell.leftTip, Cell.rightTip} : Finset (Cell t)).card := by
          apply Finset.card_le_card
          rintro (j | j | _ | _ | _) hj
          · exact (hleft ⟨j, hj⟩).elim
          · exact (hright ⟨j, hj⟩).elim
          all_goals simp
        _ ≤ 3 := Finset.card_le_three
        _ ≤ t + 3 := by omega

variable {n t : ℕ} {G : Fin n → Finset (Fin n)}

private theorem adjCopyCopy (i j : Fin (t + 1)) (v u : Fin n) :
    Sum.inl (j,u) ∈ neighbors t G (.inl (i,v)) ↔ i = j ∧ u ∈ G v := by
  simp [neighbors, and_comm, and_left_comm]

private theorem adjCellCell (h k : Hole t G) (c b : Cell t) :
    Sum.inr (k,b) ∈ neighbors t G (.inr (h,c)) ↔ h = k ∧ b ∈ inside t c := by
  simp [neighbors, and_comm, and_left_comm]

private theorem adjCopyCell (i : Fin (t + 1)) (v : Fin n) (h : Hole t G) (c : Cell t) :
    Sum.inr (h,c) ∈ neighbors t G (.inl (i,v)) ↔ h.1 = v ∧ c = Cell.socket := by
  obtain ⟨u,j⟩ := h
  simp only [neighbors, Finset.inr_mem_disjSum, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, hc⟩
    exact ⟨(congrArg Sigma.fst hk).symm, hc.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨j, rfl, rfl⟩

private theorem adjCellCopy (h : Hole t G) (c : Cell t) (i : Fin (t + 1)) (v : Fin n) :
    Sum.inl (i,v) ∈ neighbors t G (.inr (h,c)) ↔ h.1 = v ∧ c = Cell.socket := by
  by_cases hc : c = Cell.socket
  · subst c
    simp [neighbors]
  · simp [neighbors, hc]

private theorem outputTriangleFree (hG : SimpleTriangleFree G) :
    SimpleTriangleFree (neighbors t G) := by
  obtain ⟨hloop, hsymm, htri⟩ := hG
  obtain ⟨cloop, csymm, ctri⟩ := cellTriangleFree t
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨i,v⟩ | ⟨h,c⟩)
    · simpa only [adjCopyCopy, true_and] using hloop v
    · simpa only [adjCellCell, true_and] using cloop c
  · rintro (⟨i,v⟩ | ⟨h,c⟩) (⟨j,u⟩ | ⟨k,b⟩)
    · simp only [adjCopyCopy]
      rw [eq_comm (a := i), hsymm v u]
    · simp only [adjCopyCell, adjCellCopy]
    · simp only [adjCellCopy, adjCopyCell]
    · simp only [adjCellCell]
      rw [eq_comm (a := h), csymm c b]
  · rintro (⟨i,v⟩ | ⟨h,c⟩) (⟨j,u⟩ | ⟨k,b⟩) hxy (⟨l,w⟩ | ⟨m,d⟩) hxz hyz <;>
      simp only [adjCopyCopy, adjCellCell, adjCopyCell, adjCellCopy] at hxy hxz hyz
    · exact htri v u hxy.2 w hxz.2 hyz.2
    · exact hloop v ((hxz.1.symm.trans hyz.1).symm ▸ hxy.2)
    · exact hloop v ((hxy.1.symm.trans hyz.1).symm ▸ hxz.2)
    · apply cloop Cell.socket
      simpa only [hxy.2, hxz.2] using hyz.2
    · exact hloop u ((hxy.1.symm.trans hxz.1).symm ▸ hyz.2)
    · apply cloop Cell.socket
      simpa only [hxy.2, hyz.2] using hxz.2
    · apply cloop Cell.socket
      simpa only [hxz.2, hyz.2] using hxy.2
    · exact ctri c b hxy.2 d hxz.2 hyz.2

private theorem outputRegular (hG : ∀ v, (G v).card ≤ 3) (x : Output t G) :
    (neighbors t G x).card = t + 3 := by
  rcases x with ⟨i,v⟩ | ⟨h,c⟩
  · have hcopy : Function.Injective (fun u : Fin n => (i,u)) :=
      fun _ _ h => congrArg Prod.snd h
    have hsocket : Function.Injective (fun j : Fin (t + 3 - (G v).card) =>
        (((⟨v,j⟩ : Hole t G), Cell.socket) : Hole t G × Cell t)) :=
      fun _ _ h => Fin.ext (congrArg (fun p : Hole t G × Cell t => p.1.2.val) h)
    simp only [neighbors, Finset.card_disjSum, Finset.card_image_of_injective _ hcopy,
      Finset.card_image_of_injective _ hsocket, Finset.card_univ, Fintype.card_fin]
    have := hG v
    omega
  · have hcell : Function.Injective (fun b : Cell t => (h,b)) :=
      fun _ _ h => congrArg Prod.snd h
    have hcopy : Function.Injective (fun i : Fin (t + 1) => (i,h.1)) :=
      fun _ _ h => congrArg Prod.fst h
    by_cases hc : c = Cell.socket
    · subst c
      simp [neighbors, Finset.card_image_of_injective _ hcell,
        Finset.card_image_of_injective _ hcopy, socketCard]
    · simp [neighbors, hc, Finset.card_image_of_injective _ hcell, insideCard c hc]

private def slice {A B : Type} [Fintype B] [DecidableEq A] [DecidableEq B]
    (s : Finset (A × B)) (a : A) : Finset B :=
  Finset.univ.filter fun b => (a,b) ∈ s

private theorem memSlice {A B : Type} [Fintype B] [DecidableEq A] [DecidableEq B]
    {s : Finset (A × B)} {a : A} {b : B} : b ∈ slice s a ↔ (a,b) ∈ s := by
  simp [slice]

private theorem cardLeOfSlices {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (s : Finset (A × B)) (k : ℕ) (hs : ∀ a, (slice s a).card ≤ k) :
    s.card ≤ Fintype.card A * k := by
  have hcount (a : A) : (s.filter fun p => p.1 = a).card = (slice s a).card := by
    have heq : (slice s a).image (fun b => (a,b)) = s.filter (fun p => p.1 = a) := by
      ext ⟨u,v⟩
      simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq, memSlice]
      constructor
      · rintro ⟨b, hb, rfl, rfl⟩
        exact ⟨hb, rfl⟩
      · rintro ⟨hv, rfl⟩
        exact ⟨v, hv, rfl, rfl⟩
    rw [← heq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
  calc
    s.card = ∑ a : A, (s.filter fun p => p.1 = a).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : A, k := Finset.sum_le_sum fun a _ => hcount a ▸ hs a
    _ = Fintype.card A * k := by simp

private theorem outputIndependence {a : ℕ} (hG : IsIndependenceNumber G a) :
    IsIndependenceNumber (neighbors t G) ((t+1)*a + Fintype.card (Hole t G)*(t+3)) := by
  obtain ⟨⟨best, hbest, hcard⟩, hupper⟩ := hG
  let witness : Finset (Output t G) :=
    ((Finset.univ : Finset (Fin (t + 1))) ×ˢ best).disjSum
      ((Finset.univ : Finset (Hole t G)) ×ˢ leftSide t)
  refine ⟨⟨witness, ?_, ?_⟩, ?_⟩
  · rintro (⟨i,v⟩ | ⟨h,c⟩) hx (⟨j,u⟩ | ⟨k,b⟩) hy hadj <;>
      simp only [witness, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
        Finset.mem_product, Finset.mem_univ, true_and] at hx hy <;>
      simp only [adjCopyCopy, adjCellCell, adjCopyCell, adjCellCopy] at hadj
    · exact hbest v hx u hy hadj.2
    · exact socketNotInLeftSide t (hadj.2 ▸ hy)
    · exact socketNotInLeftSide t (hadj.2 ▸ hx)
    · exact leftSideIndependent t c hx b hy hadj.2
  · simp [witness, Finset.card_product, hcard, leftSideCard]
  · intro s hs
    have hcopy (i : Fin (t + 1)) : Independent G (slice s.toLeft i) := by
      intro v hv u hu hadj
      exact hs _ (Finset.mem_toLeft.mp (memSlice.mp hv)) _
        (Finset.mem_toLeft.mp (memSlice.mp hu)) ((adjCopyCopy i i v u).2 ⟨rfl, hadj⟩)
    have hcell (h : Hole t G) : Independent (inside t) (slice s.toRight h) := by
      intro c hc b hb hadj
      exact hs _ (Finset.mem_toRight.mp (memSlice.mp hc)) _
        (Finset.mem_toRight.mp (memSlice.mp hb)) ((adjCellCell h h c b).2 ⟨rfl, hadj⟩)
    rw [← Finset.card_toLeft_add_card_toRight]
    apply Nat.add_le_add
    · simpa using cardLeOfSlices s.toLeft a (fun i => hupper _ (hcopy i))
    · exact cardLeOfSlices s.toRight (t + 3) (fun h => cellBound (hcell h))

end OMA.S_mo_285301

open OMA.S_mo_285301

theorem OMA.solution : type_of% @OMA.S_mo_285301.main := by
  intro n t a G hG hdeg hind
  refine ⟨outputTriangleFree hG, outputRegular hdeg, ?_, outputIndependence hind⟩
  change Fintype.card ((Fin (t + 1) × Fin n) ⊕ (Hole t G × Cell t)) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, cellCard]
