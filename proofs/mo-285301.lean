import OMAStatements.S_mo_285301

namespace OMA.S_mo_285301.Aux

open OMA.S_mo_285301

variable {n : ℕ} {t : ℕ} {G : Fin n → Finset (Fin n)}

lemma mem_ll (i i' : Fin (t+1)) (v u : Fin n) :
    (Sum.inl (i', u) : Output t G) ∈ neighbors t G (Sum.inl (i, v)) ↔ i' = i ∧ u ∈ G v := by
  simp only [neighbors, Finset.inl_mem_disjSum, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hw⟩
  · rintro ⟨rfl, hu⟩
    exact ⟨u, hu, rfl⟩

lemma mem_rl (i : Fin (t+1)) (v : Fin n) (h : Hole t G) (c : Cell t) :
    (Sum.inr (h, c) : Output t G) ∈ neighbors t G (Sum.inl (i, v)) ↔
      h.1 = v ∧ c = Cell.socket := by
  simp only [neighbors, Finset.inr_mem_disjSum, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    simp only [Prod.mk.injEq] at hj
    obtain ⟨h1, rfl⟩ := hj
    subst h1
    exact ⟨rfl, rfl⟩
  · obtain ⟨w, j⟩ := h
    rintro ⟨h1, rfl⟩
    simp only at h1
    subst h1
    exact ⟨j, rfl⟩

lemma mem_lr (i : Fin (t+1)) (v : Fin n) (h : Hole t G) (c : Cell t) :
    (Sum.inl (i, v) : Output t G) ∈ neighbors t G (Sum.inr (h, c)) ↔
      c = Cell.socket ∧ v = h.1 := by
  simp only [neighbors, Finset.inl_mem_disjSum]
  split_ifs with hc
  · simp [hc, eq_comm]
  · simp [hc]

lemma mem_rr (h h' : Hole t G) (c c' : Cell t) :
    (Sum.inr (h', c') : Output t G) ∈ neighbors t G (Sum.inr (h, c)) ↔
      h' = h ∧ c' ∈ inside t c := by
  simp only [neighbors, Finset.inr_mem_disjSum, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, hb⟩
  · rintro ⟨rfl, hc⟩
    exact ⟨c', hc, rfl⟩

lemma inside_irrefl (c : Cell t) : c ∉ inside t c := by
  cases c <;> simp [inside]

lemma inside_symm (c c' : Cell t) : c' ∈ inside t c ↔ c ∈ inside t c' := by
  cases c <;> cases c' <;> simp [inside]

lemma inside_tri (c c' c'' : Cell t) (h1 : c' ∈ inside t c) (h2 : c'' ∈ inside t c)
    (h3 : c'' ∈ inside t c') : False := by
  cases c <;> cases c' <;> cases c'' <;> simp [inside] at h1 h2 h3

lemma card_inside (c : Cell t) :
    (inside t c).card = if c = Cell.socket then 2 else t + 3 := by
  have hl : (Finset.univ.image (Cell.left (t := t))).card = t + 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp
  have hr : (Finset.univ.image (Cell.right (t := t))).card = t + 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]; simp
  cases c <;> simp [inside, Finset.card_insert_of_notMem, hl, hr]

lemma inside_indep (S : Finset (Cell t)) (hS : ∀ x ∈ S, ∀ y ∈ S, y ∉ inside t x) :
    S.card ≤ t + 3 := by
  classical
  by_cases hl : ∃ i, Cell.left i ∈ S
  · obtain ⟨i, hi⟩ := hl
    by_cases hs : Cell.socket ∈ S
    · have : S ⊆ insert Cell.socket (Finset.univ.image Cell.left) := by
        intro x hx
        have h1 := hS _ hi x hx
        have h2 := hS _ hs x hx
        cases x <;> simp_all [inside]
      calc S.card ≤ _ := Finset.card_le_card this
        _ ≤ (Finset.univ.image Cell.left).card + 1 := Finset.card_insert_le _ _
        _ ≤ t + 2 + 1 := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (t+2)))) (f := Cell.left)
          simp at this; omega
    · have : S ⊆ insert Cell.leftTip (Finset.univ.image Cell.left) := by
        intro x hx
        have h1 := hS _ hi x hx
        cases x <;> simp_all [inside]
      calc S.card ≤ _ := Finset.card_le_card this
        _ ≤ (Finset.univ.image Cell.left).card + 1 := Finset.card_insert_le _ _
        _ ≤ t + 2 + 1 := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (t+2)))) (f := Cell.left)
          simp at this; omega
  by_cases hr : ∃ i, Cell.right i ∈ S
  · obtain ⟨i, hi⟩ := hr
    by_cases hs : Cell.socket ∈ S
    · have : S ⊆ insert Cell.socket (Finset.univ.image Cell.right) := by
        intro x hx
        have h1 := hS _ hi x hx
        have h2 := hS _ hs x hx
        cases x <;> simp_all [inside]
      calc S.card ≤ _ := Finset.card_le_card this
        _ ≤ (Finset.univ.image Cell.right).card + 1 := Finset.card_insert_le _ _
        _ ≤ t + 2 + 1 := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (t+2)))) (f := Cell.right)
          simp at this; omega
    · have : S ⊆ insert Cell.rightTip (Finset.univ.image Cell.right) := by
        intro x hx
        have h1 := hS _ hi x hx
        cases x <;> simp_all [inside]
      calc S.card ≤ _ := Finset.card_le_card this
        _ ≤ (Finset.univ.image Cell.right).card + 1 := Finset.card_insert_le _ _
        _ ≤ t + 2 + 1 := by
          have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (t+2)))) (f := Cell.right)
          simp at this; omega
  · push Not at hl hr
    have : S ⊆ {Cell.leftTip, Cell.rightTip, Cell.socket} := by
      intro x hx
      cases x <;> simp_all
    calc S.card ≤ _ := Finset.card_le_card this
      _ ≤ 3 := Finset.card_le_three
      _ ≤ t + 3 := by omega

def cellEquiv (t : ℕ) : Cell t ≃ (Fin (t+2) ⊕ Fin (t+2)) ⊕ Fin 3 where
  toFun
    | .left i => .inl (.inl i)
    | .right i => .inl (.inr i)
    | .leftTip => .inr 0
    | .rightTip => .inr 1
    | .socket => .inr 2
  invFun
    | .inl (.inl i) => .left i
    | .inl (.inr i) => .right i
    | .inr 0 => .leftTip
    | .inr 1 => .rightTip
    | .inr 2 => .socket
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with (i | i) | i
    · rfl
    · rfl
    · fin_cases i <;> rfl

lemma card_cell : Fintype.card (Cell t) = 2 * (t+3) + 1 := by
  rw [Fintype.card_congr (cellEquiv t)]
  simp; ring

end OMA.S_mo_285301.Aux

open OMA.S_mo_285301 OMA.S_mo_285301.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_285301.main := by
  intro n t a G hG hdeg hind
  obtain ⟨hirr, hsymm, htri⟩ := hG
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- irreflexive
    rintro (⟨i, v⟩ | ⟨h, c⟩)
    · rw [mem_ll]; exact fun h => hirr v h.2
    · rw [mem_rr]; exact fun h => inside_irrefl c h.2
  · -- symmetric
    rintro (⟨i, v⟩ | ⟨h, c⟩) (⟨i', v'⟩ | ⟨h', c'⟩)
    · rw [mem_ll, mem_ll, hsymm]; exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b⟩, fun ⟨a, b⟩ => ⟨a.symm, b⟩⟩
    · rw [mem_rl, mem_lr]; exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    · rw [mem_rl, mem_lr]; exact ⟨fun ⟨a, b⟩ => ⟨b.symm, a⟩, fun ⟨a, b⟩ => ⟨b, a.symm⟩⟩
    · rw [mem_rr, mem_rr, inside_symm]
      exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b⟩, fun ⟨a, b⟩ => ⟨a.symm, b⟩⟩
  · -- triangle free
    rintro (⟨i, v⟩ | ⟨h, c⟩) (⟨i', v'⟩ | ⟨h', c'⟩) hy (⟨i'', v''⟩ | ⟨h'', c''⟩) hz hzy
    · rw [mem_ll] at hy hz hzy
      exact htri v v' hy.2 v'' hz.2 hzy.2
    · rw [mem_ll] at hy; rw [mem_rl] at hz hzy
      exact hirr v (by rw [← hzy.1, hz.1] at hy; exact hy.2)
    · rw [mem_rl] at hy; rw [mem_ll] at hz; rw [mem_lr] at hzy
      exact hirr v (by rw [hzy.2, hy.1] at hz; exact hz.2)
    · rw [mem_rl] at hy hz; rw [mem_rr] at hzy
      rw [hy.2, hz.2] at hzy; exact inside_irrefl _ hzy.2
    · rw [mem_lr] at hy hz; rw [mem_ll] at hzy
      rw [hy.2, hz.2] at hzy; exact hirr _ hzy.2
    · rw [mem_lr] at hy; rw [mem_rr] at hz; rw [mem_rl] at hzy
      rw [hy.1, hzy.2] at hz; exact inside_irrefl _ hz.2
    · rw [mem_rr] at hy; rw [mem_lr] at hz hzy
      rw [hz.1, ← hzy.1] at hy; exact inside_irrefl _ hy.2
    · rw [mem_rr] at hy hz hzy
      exact inside_tri c c' c'' hy.2 hz.2 hzy.2
  · -- degree
    rintro (⟨i, v⟩ | ⟨h, c⟩)
    · simp only [neighbors, Finset.card_disjSum]
      rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab),
        Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]
      simp only [Finset.card_univ, Fintype.card_fin]
      have := hdeg v
      omega
    · simp only [neighbors, Finset.card_disjSum]
      rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), card_inside]
      split_ifs with hc
      · rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]
        simp
      · simp
  · -- cardinality
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_cell]
  · -- independence number
    classical
    obtain ⟨⟨I, hI, hIc⟩, hImax⟩ := hind
    set T : Finset (Cell t) := insert Cell.leftTip (Finset.univ.image Cell.left) with hT
    have hTc : T.card = t + 3 := by
      rw [hT, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)]
      simp
    have hTind : ∀ x ∈ T, ∀ y ∈ T, y ∉ inside t x := by
      intro x hx y hy
      simp only [hT, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
      rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩ <;> simp [inside]
    refine ⟨⟨(Finset.univ ×ˢ I).disjSum (Finset.univ ×ˢ T), ?_, ?_⟩, ?_⟩
    · rintro (⟨i, v⟩ | ⟨h, c⟩) hx (⟨i', v'⟩ | ⟨h', c'⟩) hy
      · simp only [Finset.inl_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and] at hx hy
        rw [mem_ll]; exact fun h => hI v hx v' hy h.2
      · simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and] at hy
        rw [mem_rl]; rintro ⟨-, rfl⟩
        simp [hT] at hy
      · simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and] at hx
        rw [mem_lr]; rintro ⟨rfl, -⟩
        simp [hT] at hx
      · simp only [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_univ, true_and] at hx hy
        rw [mem_rr]; exact fun h => hTind c hx c' hy h.2
    · rw [Finset.card_disjSum, Finset.card_product, Finset.card_product, hIc, hTc]
      simp
    · intro s hs
      rw [← Finset.card_toLeft_add_card_toRight (u := s)]
      have h1 : s.toLeft.card ≤ (t+1) * a := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        calc _ ≤ ∑ _i : Fin (t+1), a := by
              apply Finset.sum_le_sum
              intro i _
              rw [← Finset.card_image_of_injOn (f := Prod.snd)]
              · apply hImax
                intro x hx y hy hxy
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
                rw [Finset.mem_filter, Finset.mem_toLeft] at hp hq
                apply hs _ hp.1 _ hq.1
                rw [show p = (p.1, p.2) from rfl, show q = (q.1, q.2) from rfl, mem_ll]
                exact ⟨hq.2.trans hp.2.symm, hxy⟩
              · intro x hx y hy hxy
                simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
                exact Prod.ext (hx.2.trans hy.2.symm) hxy
          _ = (t+1) * a := by simp
      have h2 : s.toRight.card ≤ Fintype.card (Hole t G) * (t+3) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        calc _ ≤ ∑ _h : Hole t G, (t+3) := by
              apply Finset.sum_le_sum
              intro i _
              rw [← Finset.card_image_of_injOn (f := Prod.snd)]
              · apply inside_indep
                intro x hx y hy hxy
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
                rw [Finset.mem_filter, Finset.mem_toRight] at hp hq
                apply hs _ hp.1 _ hq.1
                rw [show p = (p.1, p.2) from rfl, show q = (q.1, q.2) from rfl, mem_rr]
                exact ⟨hq.2.trans hp.2.symm, hxy⟩
              · intro x hx y hy hxy
                simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
                exact Prod.ext (hx.2.trans hy.2.symm) hxy
          _ = _ := by simp
      omega
