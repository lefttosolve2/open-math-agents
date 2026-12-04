import OMAStatements.S_mo_127878

private def reducedWords (k : ℕ) : ℕ → Finset (List (Fin k × Bool))
  | 0 => {[]}
  | 1 => Finset.univ.image fun a => [a]
  | n + 2 =>
    (reducedWords k (n + 1)).biUnion fun w =>
      match w with
      | [] => ∅
      | b :: _ =>
        (Finset.univ.filter fun a : Fin k × Bool => a ≠ (b.1, !b.2)).image (· :: w)

private lemma ne_not_snd_iff {α : Type*} (a b : α × Bool) :
    a ≠ (b.1, !b.2) ↔ (a.1 = b.1 → a.2 = b.2) := by
  rcases a with ⟨a₁, _ | _⟩ <;> rcases b with ⟨b₁, _ | _⟩ <;> simp [Prod.ext_iff]

private lemma mem_reducedWords (k n : ℕ) (w : List (Fin k × Bool)) :
    w ∈ reducedWords k n ↔ FreeGroup.IsReduced w ∧ w.length = n := by
  induction n using Nat.twoStepInduction generalizing w with
  | zero =>
    simp only [reducedWords, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨FreeGroup.IsReduced.nil, rfl⟩
    · rintro ⟨_, h⟩; exact h
  | one =>
    simp only [reducedWords, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨FreeGroup.IsReduced.singleton, rfl⟩
    · rintro ⟨_, hw⟩
      rcases w with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp at hw
      exact ⟨a, rfl⟩
  | more n _ ih =>
    rw [reducedWords, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hwu⟩
      rcases (ih u).mp hu with ⟨huR, huL⟩
      rcases u with _ | ⟨b, L⟩
      · simp at hwu
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hwu
        rcases hwu with ⟨a, ha, rfl⟩
        refine ⟨FreeGroup.isReduced_cons_cons.mpr ⟨(ne_not_snd_iff a b).mp ha, huR⟩, ?_⟩
        simp [huL]
    · rintro ⟨hwR, hwL⟩
      rcases w with _ | ⟨a, _ | ⟨b, L⟩⟩ <;> simp at hwL
      rw [FreeGroup.isReduced_cons_cons] at hwR
      refine ⟨b :: L, (ih (b :: L)).mpr ⟨hwR.2, by simpa using hwL⟩, ?_⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, (ne_not_snd_iff a b).mpr hwR.1, rfl⟩

private lemma card_reducedWords (k n : ℕ) (hn : 1 ≤ n) :
    (reducedWords k n).card = 2 * k * (2 * k - 1) ^ (n - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one =>
    rw [reducedWords, Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1)]
    simp [Fintype.card_prod, mul_comm]
  | more n _ ih =>
    rw [reducedWords, Finset.card_biUnion]
    · have hconst : ∀ w ∈ reducedWords k (n + 1),
          (match w with
          | [] => (∅ : Finset (List (Fin k × Bool)))
          | b :: _ =>
            (Finset.univ.filter fun a : Fin k × Bool => a ≠ (b.1, !b.2)).image (· :: w)).card =
          2 * k - 1 := by
        intro w hw
        have hlen := ((mem_reducedWords k (n + 1) w).mp hw).2
        rcases w with _ | ⟨b, L⟩
        · simp at hlen
        · rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1)]
          rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          simp [Fintype.card_prod, mul_comm]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, ih (Nat.le_add_left 1 n)]
      rw [show n + 2 - 1 = n + 1 from rfl, show n + 1 - 1 = n from rfl, pow_succ]
      ring
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases w₁ with _ | ⟨b₁, L₁⟩
      · simp at hz₁
      rcases w₂ with _ | ⟨b₂, L₂⟩
      · simp at hz₂
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      rcases hz₁ with ⟨x₁, _, rfl⟩
      rcases hz₂ with ⟨x₂, _, h⟩
      exact hne (List.cons.inj h).2.symm

theorem OMA.solution : type_of% @OMA.S_mo_127878.main := by
  intro k n hn
  have hbij : Set.ncard {g : FreeGroup (Fin k) | g.norm = n} =
      Set.ncard (reducedWords k n : Set (List (Fin k × Bool))) := by
    refine Set.ncard_congr (fun g _ => g.toWord) ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_coe, mem_reducedWords]
      exact ⟨FreeGroup.isReduced_toWord, hg⟩
    · intro g₁ _ g₂ _ h
      exact FreeGroup.toWord_injective h
    · intro w hw
      rw [Finset.mem_coe, mem_reducedWords] at hw
      refine ⟨FreeGroup.mk w, ?_, ?_⟩
      · change (FreeGroup.mk w).toWord.length = n
        rw [FreeGroup.toWord_mk, hw.1.reduce_eq]
        exact hw.2
      · rw [FreeGroup.toWord_mk, hw.1.reduce_eq]
  rw [hbij, Set.ncard_coe_finset, card_reducedWords k n hn]
