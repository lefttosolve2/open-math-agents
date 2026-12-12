import OMAStatements.S_mo_238448

open OMA.S_mo_238448

namespace MO238448

private lemma coord_eq_zero {n m k : ℕ} (hk : 3 ≤ k) (s t : Fin m → Fin n) (e : Edge n m) :
    coord s t e ⟨0, Nat.lt_of_lt_of_le (by decide) hk⟩ = .inl (first e) := by
  simp [coord]

private lemma coord_eq_one {n m k : ℕ} (hk : 3 ≤ k) (s t : Fin m → Fin n) (e : Edge n m) :
    coord s t e ⟨1, Nat.lt_of_lt_of_le (by decide) hk⟩ = .inl (second e) := by
  simp [coord]

private lemma coord_eq_two {n m k : ℕ} (hk : 3 ≤ k) (s t : Fin m → Fin n) (e : Edge n m) :
    coord s t e ⟨2, Nat.lt_of_lt_of_le (by decide) hk⟩ = .inr (third s t e) := by
  simp [coord]

private lemma coord_injective {n m k : ℕ} (hk : 3 ≤ k) (s t : Fin m → Fin n) :
    Function.Injective (fun e : Edge n m => fun j : Fin k => coord s t e j) := by
  intro e1 e2 h
  have h0 : first e1 = first e2 := by
    have := congrFun h ⟨0, by omega⟩
    dsimp only at this
    rw [coord_eq_zero hk, coord_eq_zero hk] at this
    exact Sum.inl.inj this
  have h1 : second e1 = second e2 := by
    have := congrFun h ⟨1, by omega⟩
    dsimp only at this
    rw [coord_eq_one hk, coord_eq_one hk] at this
    exact Sum.inl.inj this
  have h2 : third s t e1 = third s t e2 := by
    have := congrFun h ⟨2, by omega⟩
    dsimp only at this
    rw [coord_eq_two hk, coord_eq_two hk] at this
    exact Sum.inr.inj this
  cases e1 with
  | inl p1 =>
    cases e2 with
    | inl p2 =>
      rcases p1 with ⟨v1, i1⟩
      rcases p2 with ⟨v2, i2⟩
      simp only [first, Prod.mk.injEq] at h0
      exact congrArg Sum.inl (Prod.ext h0.1 (Fin.ext h0.2))
    | inr q2 =>
      rcases p1 with ⟨v1, i1⟩
      rcases q2 with ⟨v2, i2, b2⟩
      simp only [first, Prod.mk.injEq] at h0
      simp only [second, Prod.mk.injEq] at h1
      omega
  | inr q1 =>
    cases e2 with
    | inl p2 =>
      rcases q1 with ⟨v1, i1, b1⟩
      rcases p2 with ⟨v2, i2⟩
      simp only [first, Prod.mk.injEq] at h0
      simp only [second, Prod.mk.injEq] at h1
      omega
    | inr q2 =>
      simp only [third, Sum.inr.injEq] at h2
      exact congrArg Sum.inr h2

private lemma card_edge (n m : ℕ) : Fintype.card (Edge n m) = n * (3 * m + 1) := by
  simp only [Edge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

private lemma fin3_eq_of_ne_pair {a b x y : Fin 3}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) : x = y := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all

private lemma graph_to_hyper {n m k : ℕ} (_hk : 3 ≤ k) (s t : Fin m → Fin n)
    (hG : GraphColour s t) : @HyperColour n m k s t := by
  obtain ⟨c, hc⟩ := hG
  let C : Edge n m → Fin 3 := fun e =>
    match e with
    | .inl (v, _) => c v
    | .inr (v, _, false) => c v + 1
    | .inr (v, _, true) => c v + 2
  refine ⟨C, fun e f hef ⟨j, hj⟩ => ?_⟩
  by_cases hj0 : j.val = 0
  · have hfirst : first e = first f := by
      simp only [coord, hj0, ↓reduceIte, Sum.inl.injEq] at hj
      exact hj
    rcases e with ⟨v1, i1⟩ | ⟨v1, i1, b1⟩ <;> rcases f with ⟨v2, i2⟩ | ⟨v2, i2, b2⟩
    · simp only [first, Prod.mk.injEq] at hfirst
      exact absurd (congrArg Sum.inl (Prod.ext hfirst.1 (Fin.ext hfirst.2))) hef
    · simp only [first, Prod.mk.injEq] at hfirst
      rcases hfirst with ⟨rfl, _⟩
      cases b2 <;> simp [C]
    · simp only [first, Prod.mk.injEq] at hfirst
      rcases hfirst with ⟨rfl, _⟩
      cases b1 <;> simp [C]
    · simp only [first, Prod.mk.injEq] at hfirst
      rcases hfirst with ⟨rfl, hi⟩
      have hi_eq : i1 = i2 := Fin.ext (by omega)
      subst hi_eq
      have hb_ne : b1 ≠ b2 := fun hb => hef (by rw [hb])
      cases b1 <;> cases b2 <;> try exact absurd rfl hb_ne
      all_goals (intro h; simp only [C] at h; generalize c v1 = x at h; fin_cases x <;> simp at h)
  · by_cases hj1 : j.val = 1
    · have hsecond : second e = second f := by
        simp only [coord, hj1, one_ne_zero, ↓reduceIte, Sum.inl.injEq] at hj
        exact hj
      rcases e with ⟨v1, i1⟩ | ⟨v1, i1, b1⟩ <;> rcases f with ⟨v2, i2⟩ | ⟨v2, i2, b2⟩
      · simp only [second, Prod.mk.injEq] at hsecond
        exact absurd (congrArg Sum.inl (Prod.ext hsecond.1 (Fin.ext hsecond.2))) hef
      · simp only [second, Prod.mk.injEq] at hsecond
        rcases hsecond with ⟨rfl, _⟩
        cases b2 <;> simp [C]
      · simp only [second, Prod.mk.injEq] at hsecond
        rcases hsecond with ⟨rfl, _⟩
        cases b1 <;> simp [C]
      · simp only [second, Prod.mk.injEq] at hsecond
        rcases hsecond with ⟨rfl, hi⟩
        have hi_eq : i1 = i2 := Fin.ext hi
        subst hi_eq
        have hb_ne : b1 ≠ b2 := fun hb => hef (by rw [hb])
        cases b1 <;> cases b2 <;> try exact absurd rfl hb_ne
        all_goals (intro h; simp only [C] at h; generalize c v1 = x at h; fin_cases x <;> simp at h)
    · by_cases hj2 : j.val = 2
      · have hthird : third s t e = third s t f := by
          have h20 : (2 : ℕ) ≠ 0 := by decide
          have h21 : (2 : ℕ) ≠ 1 := by decide
          simp only [coord, hj2, h20, h21, ↓reduceIte, Sum.inr.injEq] at hj
          exact hj
        rcases e with ⟨v1, i1⟩ | ⟨v1, i1, b1⟩ <;> rcases f with ⟨v2, i2⟩ | ⟨v2, i2, b2⟩
        · simp only [third] at hthird
          split_ifs at hthird with h1 h1' h2 h2' h2'' h2'''
          · have hi : (⟨i1.val, h1⟩ : Fin m) = ⟨i2.val, h2⟩ := Sum.inl.inj hthird
            have hi_eq : i1 = i2 := Fin.ext (congrArg (fun x : Fin m => x.val) hi)
            subst hi_eq
            have hv_ne : v1 ≠ v2 := fun hv => hef (by rw [hv])
            rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
            · exact absurd rfl hv_ne
            · exact hc ⟨i1.val, h1⟩
            · exact (hc ⟨i1.val, h1⟩).symm
            · exact absurd rfl hv_ne
          · exact absurd (Sum.inr.inj hthird) hef
          · exact absurd (Sum.inr.inj hthird) hef
          · exact absurd (Sum.inr.inj hthird) hef
          · exact absurd (Sum.inr.inj hthird) hef
        · simp only [third] at hthird
          split_ifs at hthird with h1 h1'
          · exact absurd (Sum.inr.inj hthird) hef
          · exact absurd (Sum.inr.inj hthird) hef
        · simp only [third] at hthird
          split_ifs at hthird with h2 h2'
          · exact absurd (Sum.inr.inj hthird) hef
          · exact absurd (Sum.inr.inj hthird) hef
        · simp only [third, Sum.inr.injEq] at hthird
          exact absurd (congrArg Sum.inr hthird) hef
      · simp only [coord, hj0, hj1, hj2, ↓reduceIte, Sum.inr.injEq] at hj
        exact absurd hj hef

private lemma hyper_to_graph {n m k : ℕ} (hk : 3 ≤ k) (s t : Fin m → Fin n)
    (hst : ∀ i, s i ≠ t i) (hH : @HyperColour n m k s t) : GraphColour s t := by
  obtain ⟨C, hC⟩ := hH
  have hconst : ∀ (v : Fin n) (r : ℕ) (hr : r ≤ m),
      C (.inl (v, ⟨r, by omega⟩)) = C (.inl (v, ⟨0, by omega⟩)) := by
    intro v r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hr_lt : r < m := by omega
      let i : Fin m := ⟨r, hr_lt⟩
      let eL : Edge n m := .inl (v, ⟨r, by omega⟩)
      let eR : Edge n m := .inl (v, ⟨r + 1, by omega⟩)
      let eF : Edge n m := .inr (v, i, false)
      let eT : Edge n m := .inr (v, i, true)
      have hFT : C eF ≠ C eT :=
        hC eF eT (by simp [eF, eT]) ⟨⟨1, by omega⟩, by simp [coord, second, eF, eT]⟩
      have hLF : C eL ≠ C eF :=
        hC eL eF (by simp [eL, eF]) ⟨⟨1, by omega⟩, by simp [coord, second, eL, eF, i]⟩
      have hLT : C eL ≠ C eT :=
        hC eL eT (by simp [eL, eT]) ⟨⟨1, by omega⟩, by simp [coord, second, eL, eT, i]⟩
      have hRF : C eR ≠ C eF :=
        hC eR eF (by simp [eR, eF]) ⟨⟨0, by omega⟩, by simp [coord, first, eR, eF, i]⟩
      have hRT : C eR ≠ C eT :=
        hC eR eT (by simp [eR, eT]) ⟨⟨0, by omega⟩, by simp [coord, first, eR, eT, i]⟩
      have hRL : C eR = C eL := fin3_eq_of_ne_pair hFT hRF hRT hLF hLT
      exact hRL.trans (ih (by omega))
  refine ⟨fun v => C (.inl (v, ⟨0, by omega⟩)), fun i => ?_⟩
  have h1 : C (.inl (s i, ⟨i.val, by omega⟩)) = C (.inl (s i, ⟨0, by omega⟩)) :=
    hconst (s i) i.val (by omega)
  have h2 : C (.inl (t i, ⟨i.val, by omega⟩)) = C (.inl (t i, ⟨0, by omega⟩)) :=
    hconst (t i) i.val (by omega)
  dsimp only
  rw [← h1, ← h2]
  refine hC (.inl (s i, ⟨i.val, by omega⟩)) (.inl (t i, ⟨i.val, by omega⟩)) ?_
    ⟨⟨2, by omega⟩, ?_⟩
  · intro heq
    exact hst i (congrArg Prod.fst (Sum.inl.inj heq))
  · simp [coord, third, i.isLt]

end MO238448

theorem OMA.solution : type_of% @OMA.S_mo_238448.main := by
  intro n m k hk s t hst
  exact ⟨MO238448.coord_injective hk s t, MO238448.card_edge n m,
    ⟨MO238448.graph_to_hyper hk s t, MO238448.hyper_to_graph hk s t hst⟩⟩
