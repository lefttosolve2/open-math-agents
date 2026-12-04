import OMAStatements.S_mo_285301

namespace OMA.X_mo_285301
open OMA.S_mo_285301

def cadj {t : ℕ} : Cell t → Cell t → Prop
  | .left _, .right _ => True
  | .left _, .rightTip => True
  | .right _, .left _ => True
  | .right _, .leftTip => True
  | .leftTip, .socket => True
  | .leftTip, .right _ => True
  | .rightTip, .socket => True
  | .rightTip, .left _ => True
  | .socket, .leftTip => True
  | .socket, .rightTip => True
  | _, _ => False

theorem mem_inside {t : ℕ} (c c' : Cell t) : c' ∈ inside t c ↔ cadj c c' := by
  cases c <;> cases c' <;> simp [inside, cadj]

theorem cadj_symm {t : ℕ} (c c' : Cell t) : cadj c c' → cadj c' c := by
  cases c <;> cases c' <;> simp [cadj]

theorem cadj_irrefl {t : ℕ} (c : Cell t) : ¬ cadj c c := by
  cases c <;> simp [cadj]

theorem cadj_tri {t : ℕ} (c c' c'' : Cell t) : cadj c c' → cadj c c'' → ¬ cadj c' c'' := by
  cases c <;> cases c' <;> cases c'' <;> simp [cadj]

theorem card_inside {t : ℕ} (c : Cell t) (hc : c ≠ .socket) : (inside t c).card = t + 3 := by
  cases c with
  | socket => exact absurd rfl hc
  | left i =>
    simp only [inside]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp
  | right i =>
    simp only [inside]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp
  | leftTip =>
    simp only [inside]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp
  | rightTip =>
    simp only [inside]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp

variable {n t : ℕ} {G : Fin n → Finset (Fin n)}

theorem mem_ll (i j : Fin (t+1)) (v u : Fin n) :
    (Sum.inl (j, u) : Output t G) ∈ neighbors t G (Sum.inl (i, v)) ↔ j = i ∧ u ∈ G v := by
  simp only [neighbors, Finset.inl_mem_disjSum, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, h⟩; cases h; exact ⟨rfl, hw⟩
  · rintro ⟨rfl, hu⟩; exact ⟨u, hu, rfl⟩

theorem mem_lr (i : Fin (t+1)) (v : Fin n) (h : Hole t G) (c : Cell t) :
    (Sum.inr (h, c) : Output t G) ∈ neighbors t G (Sum.inl (i, v)) ↔ h.1 = v ∧ c = .socket := by
  simp only [neighbors, Finset.inr_mem_disjSum, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩; cases hj; exact ⟨rfl, rfl⟩
  · obtain ⟨w, j⟩ := h
    rintro ⟨hw, rfl⟩
    simp only at hw; subst hw
    exact ⟨j, rfl⟩

theorem mem_rl (i : Fin (t+1)) (v : Fin n) (h : Hole t G) (c : Cell t) :
    (Sum.inl (i, v) : Output t G) ∈ neighbors t G (Sum.inr (h, c)) ↔ c = .socket ∧ v = h.1 := by
  simp only [neighbors, Finset.inl_mem_disjSum]
  by_cases hc : c = .socket
  · subst hc
    constructor
    · intro hm
      simp only [if_true, Finset.mem_image, Finset.mem_univ, true_and] at hm
      obtain ⟨j, hj⟩ := hm; cases hj; exact ⟨rfl, rfl⟩
    · rintro ⟨-, rfl⟩
      simp only [if_true, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩
  · simp [hc]

theorem mem_rr (h h' : Hole t G) (c c' : Cell t) :
    (Sum.inr (h', c') : Output t G) ∈ neighbors t G (Sum.inr (h, c)) ↔ h' = h ∧ cadj c c' := by
  simp only [neighbors, Finset.inr_mem_disjSum, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, he⟩; cases he; exact ⟨rfl, (mem_inside _ _).1 hb⟩
  · rintro ⟨rfl, hc⟩; exact ⟨c', (mem_inside _ _).2 hc, rfl⟩

theorem triangleFree (hG : SimpleTriangleFree G) : SimpleTriangleFree (neighbors t G) := by
  obtain ⟨h1, h2, h3⟩ := hG
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨i, v⟩ | ⟨h, c⟩)
    · rw [mem_ll]; exact fun ⟨_, hv⟩ => h1 v hv
    · rw [mem_rr]; exact fun ⟨_, hc⟩ => cadj_irrefl c hc
  · rintro (⟨i, v⟩ | ⟨h, c⟩) (⟨j, u⟩ | ⟨h', c'⟩)
    · rw [mem_ll, mem_ll]
      constructor
      · rintro ⟨rfl, hu⟩; exact ⟨rfl, (h2 v u).1 hu⟩
      · rintro ⟨rfl, hu⟩; exact ⟨rfl, (h2 u v).1 hu⟩
    · rw [mem_lr, mem_rl]; constructor
      · rintro ⟨a, b⟩; exact ⟨b, a.symm⟩
      · rintro ⟨a, b⟩; exact ⟨b.symm, a⟩
    · rw [mem_rl, mem_lr]; constructor
      · rintro ⟨a, b⟩; exact ⟨b.symm, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a.symm⟩
    · rw [mem_rr, mem_rr]
      constructor
      · rintro ⟨rfl, hc⟩; exact ⟨rfl, cadj_symm _ _ hc⟩
      · rintro ⟨rfl, hc⟩; exact ⟨rfl, cadj_symm _ _ hc⟩
  · rintro (⟨i, v⟩ | ⟨h, c⟩) (⟨j, u⟩ | ⟨h', c'⟩) hy (⟨k, w⟩ | ⟨h'', c''⟩) hz
    · rw [mem_ll] at hy hz ⊢
      obtain ⟨rfl, hu⟩ := hy; obtain ⟨rfl, hw⟩ := hz
      exact fun ⟨_, hw'⟩ => h3 v u hu w hw hw'
    · rw [mem_ll] at hy; rw [mem_lr] at hz; rw [mem_lr]
      obtain ⟨rfl, hu⟩ := hy; obtain ⟨hh, rfl⟩ := hz
      rintro ⟨hh', -⟩
      have huv : u = v := hh'.symm.trans hh
      exact h1 v (huv ▸ hu)
    · rw [mem_lr] at hy; rw [mem_ll] at hz; rw [mem_rl]
      obtain ⟨hh, rfl⟩ := hy; obtain ⟨rfl, hw⟩ := hz
      rintro ⟨-, hw'⟩
      exact h1 v (by rw [hw', hh] at hw; exact hw)
    · rw [mem_lr] at hy hz; rw [mem_rr]
      obtain ⟨-, rfl⟩ := hy; obtain ⟨-, rfl⟩ := hz
      exact fun ⟨_, hc⟩ => cadj_irrefl _ hc
    · rw [mem_rl] at hy hz; rw [mem_ll]
      obtain ⟨rfl, rfl⟩ := hy; obtain ⟨-, rfl⟩ := hz
      exact fun ⟨_, hw⟩ => h1 _ hw
    · rw [mem_rl] at hy; rw [mem_rr] at hz; rw [mem_lr]
      obtain ⟨rfl, rfl⟩ := hy; obtain ⟨rfl, hc⟩ := hz
      rintro ⟨-, rfl⟩
      exact cadj_irrefl _ hc
    · rw [mem_rr] at hy; rw [mem_rl] at hz; rw [mem_rl]
      obtain ⟨rfl, hc⟩ := hy; obtain ⟨rfl, rfl⟩ := hz
      rintro ⟨rfl, -⟩
      exact cadj_irrefl _ hc
    · rw [mem_rr] at hy hz ⊢
      obtain ⟨rfl, hc⟩ := hy; obtain ⟨rfl, hc'⟩ := hz
      exact fun ⟨_, h⟩ => cadj_tri c c' c'' hc hc' h

theorem degree (hdeg : ∀ v, (G v).card ≤ 3) (x : Output t G) : (neighbors t G x).card = t + 3 := by
  rcases x with ⟨i, v⟩ | ⟨h, c⟩
  · simp only [neighbors]
    rw [Finset.card_disjSum, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    simp only [Finset.card_univ, Fintype.card_fin]
    have := hdeg v; omega
  · simp only [neighbors]
    rw [Finset.card_disjSum, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
    by_cases hc : c = .socket
    · subst hc
      rw [if_pos rfl, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
      simp [inside]
    · rw [if_neg hc, card_inside c hc]; simp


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
    | .inr ⟨0, _⟩ => .leftTip
    | .inr ⟨1, _⟩ => .rightTip
    | .inr ⟨_, _⟩ => .socket
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with (i | i) | ⟨k, hk⟩
    · rfl
    · rfl
    · match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl

theorem card_cell (t : ℕ) : Fintype.card (Cell t) = 2 * (t + 3) + 1 := by
  rw [Fintype.card_congr (cellEquiv t)]
  simp [Fintype.card_sum]; omega

theorem cell_indep {t : ℕ} (s : Finset (Cell t)) (hs : ∀ c ∈ s, ∀ c' ∈ s, ¬ cadj c c') :
    s.card ≤ t + 3 := by
  by_cases hb : Cell.leftTip ∈ s ∧ Cell.rightTip ∈ s
  · have hsub : s ⊆ {Cell.leftTip, Cell.rightTip} := by
      intro c hc
      cases c with
      | left i => exact absurd trivial (hs _ hb.2 _ hc)
      | right i => exact absurd trivial (hs _ hb.1 _ hc)
      | socket => exact absurd trivial (hs _ hb.1 _ hc)
      | leftTip => simp
      | rightTip => simp
    have := Finset.card_le_card hsub
    have h2 : ({Cell.leftTip, Cell.rightTip} : Finset (Cell t)).card ≤ 2 := Finset.card_le_two
    omega
  · let f : Cell t → Fin (t+3) := fun c => match c with
      | .left i => ⟨i, by omega⟩
      | .right i => ⟨i, by omega⟩
      | _ => ⟨t+2, by omega⟩
    have hinj : Set.InjOn f s := by
      intro x hx y hy hxy
      cases x <;> cases y <;> simp [f, Fin.ext_iff] at hxy ⊢ <;>
        first
        | omega
        | exact absurd trivial (hs _ hx _ hy)
        | exact absurd trivial (hs _ hy _ hx)
        | exact hb ⟨hx, hy⟩
        | exact hb ⟨hy, hx⟩
    have := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    simpa using this

theorem indep_number (a : ℕ) (hα : IsIndependenceNumber G a) :
    IsIndependenceNumber (neighbors t G) ((t+1)*a + Fintype.card (Hole t G)*(t+3)) := by
  obtain ⟨⟨S0, hS0, hcard⟩, hmax⟩ := hα
  constructor
  · let sL : Finset (Cell t) := insert Cell.leftTip (Finset.univ.image Cell.left)
    have hsL : ∀ c ∈ sL, ∀ c' ∈ sL, ¬ cadj c c' := by
      intro c hc c' hc'
      simp only [sL, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hc hc'
      rcases hc with rfl | ⟨i, rfl⟩ <;> rcases hc' with rfl | ⟨j, rfl⟩ <;> simp [cadj]
    have hsLs : Cell.socket ∉ sL := by simp [sL]
    have hsLc : sL.card = t + 3 := by
      simp only [sL]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)]
      simp
    refine ⟨(Finset.univ ×ˢ S0).disjSum (Finset.univ ×ˢ sL), ?_, ?_⟩
    · rintro (⟨i, v⟩ | ⟨h, c⟩) hx (⟨j, u⟩ | ⟨h', c'⟩) hy
      · simp only [Finset.inl_mem_disjSum, Finset.mem_product] at hx hy
        rw [mem_ll]; exact fun ⟨_, hu⟩ => hS0 v hx.2 u hy.2 hu
      · simp only [Finset.inr_mem_disjSum, Finset.mem_product] at hy
        rw [mem_lr]; rintro ⟨-, rfl⟩; exact hsLs hy.2
      · simp only [Finset.inr_mem_disjSum, Finset.mem_product] at hx
        rw [mem_rl]; rintro ⟨rfl, -⟩; exact hsLs hx.2
      · simp only [Finset.inr_mem_disjSum, Finset.mem_product] at hx hy
        rw [mem_rr]; rintro ⟨-, hc⟩; exact hsL c hx.2 c' hy.2 hc
    · rw [Finset.card_disjSum, Finset.card_product, Finset.card_product, hcard, hsLc]
      simp
  · intro s hs
    rw [← Finset.card_toLeft_add_card_toRight]
    have hL : s.toLeft.card ≤ (t+1) * a := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      calc ∑ i, (s.toLeft.filter (fun x => x.1 = i)).card ≤ ∑ _i : Fin (t+1), a := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Finset.card_image_of_injOn (f := Prod.snd) ?_]
            · apply hmax
              intro v hv u hu
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_toLeft] at hv hu
              obtain ⟨⟨i1, v1⟩, ⟨h1, rfl⟩, rfl⟩ := hv
              obtain ⟨⟨i2, u1⟩, ⟨h2, rfl⟩, rfl⟩ := hu
              simp only at h1 h2 ⊢
              intro hu
              exact hs _ h1 _ h2 ((mem_ll _ _ _ _).2 ⟨rfl, hu⟩)
            · intro x hx y hy hxy
              simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
              exact Prod.ext (hx.2.trans hy.2.symm) hxy
        _ = (t+1) * a := by simp
    have hR : s.toRight.card ≤ Fintype.card (Hole t G) * (t+3) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      calc ∑ h, (s.toRight.filter (fun x => x.1 = h)).card ≤ ∑ _h : Hole t G, (t+3) := by
            refine Finset.sum_le_sum fun h _ => ?_
            rw [← Finset.card_image_of_injOn (f := Prod.snd) ?_]
            · apply cell_indep
              intro c hc c' hc'
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_toRight] at hc hc'
              obtain ⟨⟨h1, c1⟩, ⟨e1, rfl⟩, rfl⟩ := hc
              obtain ⟨⟨h2, c2⟩, ⟨e2, rfl⟩, rfl⟩ := hc'
              simp only at e1 e2 ⊢
              intro hcc
              exact hs _ e1 _ e2 ((mem_rr _ _ _ _).2 ⟨rfl, hcc⟩)
            · intro x hx y hy hxy
              simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
              exact Prod.ext (hx.2.trans hy.2.symm) hxy
        _ = Fintype.card (Hole t G) * (t+3) := by simp
    omega

end OMA.X_mo_285301

theorem OMA.solution : type_of% @OMA.S_mo_285301.main := by
  intro n t a G hG hdeg hα
  refine ⟨OMA.X_mo_285301.triangleFree hG, OMA.X_mo_285301.degree hdeg, ?_,
    OMA.X_mo_285301.indep_number a hα⟩
  simp only [OMA.S_mo_285301.Output, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    OMA.X_mo_285301.card_cell]
