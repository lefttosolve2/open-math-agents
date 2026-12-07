import OMAStatements.S_mo_333362

namespace OMA.S_mo_333362.Proof

private abbrev V (m : ℕ) := Sum (Fin (2 * m + 1)) (Sum (Fin 2) (Fin 4))

private def hAdj (m : ℕ) : V m → V m → Prop
  | .inl i, .inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | .inl _, .inr (.inl _) => True
  | .inr (.inl _), .inl _ => True
  | .inr (.inl a), .inr (.inl b) => a ≠ b
  | .inr (.inr p), .inr (.inr q) => p ≠ q
  | .inl i, .inr (.inr q) =>
      (i.val = 0 ∧ q ≠ 0) ∨ (i.val = 2 * m ∧ q = 0)
  | .inr (.inr q), .inl i =>
      (i.val = 0 ∧ q ≠ 0) ∨ (i.val = 2 * m ∧ q = 0)
  | .inr (.inl _), .inr (.inr _) => False
  | .inr (.inr _), .inr (.inl _) => False

private def HGraph (m : ℕ) : SimpleGraph (V m) where
  Adj := hAdj m
  symm := ⟨by
    intro x y h
    rcases x with i | (a | p) <;> rcases y with j | (b | q)
    · exact h.symm
    · trivial
    · exact h
    · trivial
    · exact h.symm
    · exact False.elim h
    · exact h
    · exact False.elim h
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    rcases x with i | (a | p) <;> simp only [hAdj] at h
    · omega
    · exact h rfl
    · exact h rfl⟩

private lemma compl_connected (m : ℕ) (hm : 1 ≤ m) : ((HGraph m)ᶜ).Connected := by
  let root : V m := .inr (.inl 0)
  have hreach : ∀ x : V m, (HGraph m)ᶜ.Reachable root x := by
    intro x
    rcases x with i | (a | q)
    · by_cases hi : i.val = 0
      · have h1 : (HGraph m)ᶜ.Adj root (.inr (.inr 0)) := ⟨by simp [root], by simp [root, HGraph, hAdj]⟩
        have h2 : (HGraph m)ᶜ.Adj (.inr (.inr 0)) (.inl i) := by
          refine ⟨by simp, ?_⟩
          simp only [HGraph, hAdj, hi, not_or, not_and]
          exact ⟨fun _ h => h rfl, fun h _ => by omega⟩
        exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
      · have h1 : (HGraph m)ᶜ.Adj root (.inr (.inr 1)) := ⟨by simp [root], by simp [root, HGraph, hAdj]⟩
        have h2 : (HGraph m)ᶜ.Adj (.inr (.inr 1)) (.inl i) := by
          refine ⟨by simp, ?_⟩
          simp only [HGraph, hAdj, not_or, not_and]
          exact ⟨fun h _ => hi h, fun _ h => absurd h (by decide)⟩
        exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
    · by_cases ha : a = 0
      · subst ha; exact SimpleGraph.Reachable.refl _
      · have h1 : (HGraph m)ᶜ.Adj root (.inr (.inr 1)) := ⟨by simp [root], by simp [root, HGraph, hAdj]⟩
        have h2 : (HGraph m)ᶜ.Adj (.inr (.inr 1)) (.inr (.inl a)) :=
          ⟨by simp, by simp [HGraph, hAdj]⟩
        exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
    · exact SimpleGraph.Adj.reachable ⟨by simp [root], by simp [root, HGraph, hAdj]⟩
  exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩

private lemma colorable_five (m : ℕ) (hm : 1 ≤ m) : (HGraph m).Colorable 5 := by
  let f : V m → Fin 5
    | .inl i => if i.val = 2 * m then 2 else if i.val % 2 = 0 then 0 else 1
    | .inr (.inl a) => if a = 0 then 3 else 4
    | .inr (.inr q) => ⟨q.val, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro x y hxy
  rcases x with i | (a | p) <;> rcases y with j | (b | q)
  · simp only [HGraph, hAdj] at hxy
    simp only [f]; split_ifs <;> omega
  · simp only [f]; split_ifs <;> decide
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    rcases hxy with ⟨hi, hq⟩ | ⟨hi, hq⟩
    · have hne : ¬ (0 = 2 * m) := by omega
      simp only [hi, hne, ↓reduceIte, Nat.zero_mod]
      intro h0
      exact hq (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h0.symm))
    · simp only [hi, ↓reduceIte, hq, Fin.val_zero]
      intro h0
      have h1 := congrArg Fin.val h0
      simp at h1
  · simp only [f]; split_ifs <;> decide
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact absurd (ha.trans hb.symm) hxy
    · simp [ha, hb]
    · simp [ha, hb]
    · exfalso; omega
  · exact False.elim hxy
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    rcases hxy with ⟨hj, hp⟩ | ⟨hj, hp⟩
    · have hne : ¬ (0 = 2 * m) := by omega
      simp only [hj, hne, ↓reduceIte, Nat.zero_mod]
      intro h0
      exact hp (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h0))
    · simp only [hj, ↓reduceIte, hp, Fin.val_zero]
      intro h0
      have h1 := congrArg Fin.val h0
      simp at h1
  · exact False.elim hxy
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    exact fun h => hxy (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h))

private lemma not_colorable_four (m : ℕ) : ¬ (HGraph m).Colorable 4 := by
  rintro ⟨c⟩
  have hq_inj : Function.Injective (fun q : Fin 4 => c (.inr (.inr q))) := by
    intro p q hpq
    by_contra hne
    exact c.valid (show (HGraph m).Adj (.inr (.inr p)) (.inr (.inr q)) from hne) hpq
  have hq_surj : Function.Surjective (fun q : Fin 4 => c (.inr (.inr q))) :=
    Finite.injective_iff_surjective.mp hq_inj
  have h0_eq : c (.inl ⟨0, by omega⟩) = c (.inr (.inr 0)) := by
    obtain ⟨q, hq⟩ := hq_surj (c (.inl ⟨0, by omega⟩))
    by_cases hq0 : q = 0
    · rw [← hq, hq0]
    · exfalso
      exact c.valid (show (HGraph m).Adj (.inl ⟨0, by omega⟩) (.inr (.inr q)) from
        Or.inl ⟨rfl, hq0⟩) hq.symm
  have h2m_ne : c (.inl ⟨2 * m, by omega⟩) ≠ c (.inr (.inr 0)) :=
    c.valid (show (HGraph m).Adj (.inl ⟨2 * m, by omega⟩) (.inr (.inr 0)) from
      Or.inr ⟨rfl, rfl⟩)
  have ha_ne_b : c (.inr (.inl 0)) ≠ c (.inr (.inl 1)) :=
    c.valid (show (HGraph m).Adj (.inr (.inl 0)) (.inr (.inl 1)) from by simp [HGraph, hAdj])
  have hnot_ab : ∀ i : Fin (2 * m + 1),
      c (.inl i) ≠ c (.inr (.inl 0)) ∧ c (.inl i) ≠ c (.inr (.inl 1)) := fun i =>
    ⟨c.valid (show (HGraph m).Adj (.inl i) (.inr (.inl 0)) from trivial),
     c.valid (show (HGraph m).Adj (.inl i) (.inr (.inl 1)) from trivial)⟩
  have hfin4 : ∀ x y z w : Fin 4, x ≠ y → z ≠ x → z ≠ y → w ≠ x → w ≠ y → w ≠ z →
      ∀ u : Fin 4, u ≠ x → u ≠ y → u = z ∨ u = w := by
    decide
  have hpath : ∀ k : ℕ, (hk : k < 2 * m + 1) →
      (k % 2 = 0 → c (.inl ⟨k, hk⟩) = c (.inl ⟨0, by omega⟩)) ∧
      (k % 2 = 1 → c (.inl ⟨k, hk⟩) ≠ c (.inl ⟨0, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ k ih =>
      intro hk
      have hk' : k < 2 * m + 1 := by omega
      have hprev := ih hk'
      have hadj : c (.inl ⟨k, hk'⟩) ≠ c (.inl ⟨k + 1, hk⟩) :=
        c.valid (show (HGraph m).Adj (.inl ⟨k, hk'⟩) (.inl ⟨k + 1, hk⟩) from Or.inl rfl)
      constructor
      · intro heven
        have hodd : k % 2 = 1 := by omega
        have hkne : c (.inl ⟨k, hk'⟩) ≠ c (.inl ⟨0, by omega⟩) := hprev.2 hodd
        have h2 := hfin4 (c (.inr (.inl 0))) (c (.inr (.inl 1)))
          (c (.inl ⟨0, by omega⟩)) (c (.inl ⟨k, hk'⟩))
          ha_ne_b (hnot_ab _).1 (hnot_ab _).2 (hnot_ab _).1 (hnot_ab _).2 hkne
          (c (.inl ⟨k + 1, hk⟩)) (hnot_ab _).1 (hnot_ab _).2
        rcases h2 with h | h
        · exact h
        · exact absurd h.symm hadj
      · intro hodd
        have heven : k % 2 = 0 := by omega
        rw [← hprev.1 heven]
        exact hadj.symm
  have h2m_eq : c (.inl ⟨2 * m, by omega⟩) = c (.inl ⟨0, by omega⟩) :=
    (hpath (2 * m) (by omega)).1 (by omega)
  exact h2m_ne (h2m_eq.trans h0_eq)

private lemma mk_col4 {m : ℕ} {u v : V m} (f : V m → Fin 4)
    (hf : ∀ x y, (HGraph m).Adj x y → ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) → f x ≠ f y) :
    (HGraph m \ SimpleGraph.fromEdgeSet {s(u, v)}).Colorable 4 := by
  refine ⟨SimpleGraph.Coloring.mk f fun {x y} h => hf x y h.1 ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact h.2 ⟨Set.mem_singleton _, h.1.ne⟩
  · exact h.2 ⟨by simp [Sym2.eq_swap], h.1.ne⟩

private lemma col4_del_path {m : ℕ} {i j : Fin (2 * m + 1)}
    (huv : (HGraph m).Adj (.inl i) (.inl j)) :
    (HGraph m \ SimpleGraph.fromEdgeSet {s(Sum.inl i, Sum.inl j)}).Colorable 4 := by
  simp only [HGraph, hAdj] at huv
  let k : ℕ := min i.val j.val
  have hk_lt : k < 2 * m := by omega
  let f : V m → Fin 4
    | .inl r => if r.val ≤ k then (if r.val % 2 = 0 then 0 else 1)
                else (if r.val % 2 = 0 then 1 else 0)
    | .inr (.inl a) => if a = 0 then 2 else 3
    | .inr (.inr r) => r
  apply mk_col4 f
  intro x y hxy hne
  rcases x with r₁ | (a₁ | p₁) <;> rcases y with r₂ | (a₂ | p₂)
  · simp only [HGraph, hAdj] at hxy
    have hneq : ¬ ((r₁.val = k ∧ r₂.val = k + 1) ∨ (r₂.val = k ∧ r₁.val = k + 1)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases (by omega : (i.val = k ∧ j.val = k + 1) ∨ (j.val = k ∧ i.val = k + 1)) with
            ⟨hi, hj⟩ | ⟨hj, hi⟩
        · exact hne (Or.inl ⟨congrArg Sum.inl (Fin.ext (by omega)),
            congrArg Sum.inl (Fin.ext (by omega))⟩)
        · exact hne (Or.inr ⟨congrArg Sum.inl (Fin.ext (by omega)),
            congrArg Sum.inl (Fin.ext (by omega))⟩)
      · rcases (by omega : (i.val = k ∧ j.val = k + 1) ∨ (j.val = k ∧ i.val = k + 1)) with
            ⟨hi, hj⟩ | ⟨hj, hi⟩
        · exact hne (Or.inr ⟨congrArg Sum.inl (Fin.ext (by omega)),
            congrArg Sum.inl (Fin.ext (by omega))⟩)
        · exact hne (Or.inl ⟨congrArg Sum.inl (Fin.ext (by omega)),
            congrArg Sum.inl (Fin.ext (by omega))⟩)
    simp only [f]; split_ifs <;> omega
  · simp only [f]; split_ifs <;> decide
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    rcases hxy with ⟨hr, hp⟩ | ⟨hr, hp⟩
    · simp only [hr, Nat.zero_le, ↓reduceIte, Nat.zero_mod]
      exact hp.symm
    · have hnotle : ¬ (r₁.val ≤ k) := by omega
      have hev : r₁.val % 2 = 0 := by omega
      simp only [hnotle, ↓reduceIte, hev, hp]
      decide
  · simp only [f]; split_ifs <;> decide
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
    · exact absurd (h1.trans h2.symm) hxy
    · simp [h1, h2]
    · simp [h1, h2]
    · exfalso; omega
  · exact False.elim hxy
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    rcases hxy with ⟨hr, hp⟩ | ⟨hr, hp⟩
    · simp only [hr, Nat.zero_le, ↓reduceIte, Nat.zero_mod]
      exact hp
    · have hnotle : ¬ (r₂.val ≤ k) := by omega
      have hev : r₂.val % 2 = 0 := by omega
      simp only [hnotle, ↓reduceIte, hev, hp]
      decide
  · exact False.elim hxy
  · exact hxy

private lemma col4_del_k2 {m : ℕ} (hm : 1 ≤ m) {a b : Fin 2}
    (huv : (HGraph m).Adj (.inr (.inl a)) (.inr (.inl b))) :
    (HGraph m \ SimpleGraph.fromEdgeSet {s(Sum.inr (Sum.inl a), Sum.inr (Sum.inl b))}).Colorable 4 := by
  simp only [HGraph, hAdj] at huv
  let f : V m → Fin 4
    | .inl r => if r.val = 2 * m then 2 else if r.val % 2 = 0 then 0 else 1
    | .inr (.inl _) => 3
    | .inr (.inr r) => r
  apply mk_col4 f
  intro x y hxy hne
  rcases x with r₁ | (a₁ | p₁) <;> rcases y with r₂ | (a₂ | p₂)
  · simp only [HGraph, hAdj] at hxy; simp only [f]; split_ifs <;> omega
  · simp only [f]; split_ifs <;> decide
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    rcases hxy with ⟨hr, hp⟩ | ⟨hr, hp⟩
    · have hne2 : ¬ (0 = 2 * m) := by omega
      simp only [hr, hne2, ↓reduceIte, Nat.zero_mod]
      exact hp.symm
    · simp only [hr, ↓reduceIte, hp]; decide
  · simp only [f]; split_ifs <;> decide
  · simp only [HGraph, hAdj] at hxy
    exfalso
    have : (a₁ = a ∧ a₂ = b) ∨ (a₁ = b ∧ a₂ = a) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (Or.inl ⟨rfl, rfl⟩)
    · exact hne (Or.inr ⟨rfl, rfl⟩)
  · exact False.elim hxy
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    rcases hxy with ⟨hr, hp⟩ | ⟨hr, hp⟩
    · have hne2 : ¬ (0 = 2 * m) := by omega
      simp only [hr, hne2, ↓reduceIte, Nat.zero_mod]
      exact hp
    · simp only [hr, ↓reduceIte, hp]; decide
  · exact False.elim hxy
  · exact hxy

private lemma col4_del_cross {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m + 1)) (b : Fin 2) :
    (HGraph m \ SimpleGraph.fromEdgeSet {s(Sum.inl i, Sum.inr (Sum.inl b))}).Colorable 4 := by
  by_cases hi0 : i.val = 0
  · let f : V m → Fin 4
      | .inl r => if r.val = 0 then 2 else if r.val % 2 = 0 then 1 else 0
      | .inr (.inl a') => if a' = b then 2 else 3
      | .inr (.inr q) => if q = 0 then 2 else if q = 1 then 0 else if q = 2 then 1 else 3
    have hq_inj : Function.Injective
        (fun q : Fin 4 => if q = 0 then (2 : Fin 4) else if q = 1 then 0 else if q = 2 then 1 else 3) := by
      decide
    apply mk_col4 f
    intro x y hxy hne
    rcases x with r₁ | (a₁ | p₁) <;> rcases y with r₂ | (a₂ | p₂)
    · simp only [HGraph, hAdj] at hxy; simp only [f]; split_ifs <;> omega
    · simp only [f]
      by_cases h1 : r₁.val = 0 ∧ a₂ = b
      · exfalso
        exact hne (Or.inl ⟨congrArg Sum.inl (Fin.ext (by omega)),
          congrArg (Sum.inr ∘ Sum.inl) h1.2⟩)
      · split_ifs <;> simp_all
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      rcases hxy with ⟨hr, hp⟩ | ⟨hr, hp⟩
      · simp only [hr, ↓reduceIte]
        fin_cases p₂
        · exact absurd rfl hp
        · decide
        · decide
        · decide
      · have hne0 : r₁.val ≠ 0 := by omega
        have hev : r₁.val % 2 = 0 := by omega
        simp only [hne0, ↓reduceIte, hev, hp]; decide
    · simp only [f]
      by_cases h1 : r₂.val = 0 ∧ a₁ = b
      · exfalso
        exact hne (Or.inr ⟨congrArg (Sum.inr ∘ Sum.inl) h1.2,
          congrArg Sum.inl (Fin.ext (by omega))⟩)
      · split_ifs <;> simp_all
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      by_cases h1 : a₁ = b <;> by_cases h2 : a₂ = b
      · exact absurd (h1.trans h2.symm) hxy
      · simp [h1, h2]
      · simp [h1, h2]
      · exfalso; omega
    · exact False.elim hxy
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      rcases hxy with ⟨hr, hp⟩ | ⟨hr, hp⟩
      · simp only [hr, ↓reduceIte]
        fin_cases p₁
        · exact absurd rfl hp
        · decide
        · decide
        · decide
      · have hne0 : r₂.val ≠ 0 := by omega
        have hev : r₂.val % 2 = 0 := by omega
        simp only [hne0, ↓reduceIte, hev, hp]; decide
    · exact False.elim hxy
    · exact fun h => hxy (hq_inj h)
  · let f : V m → Fin 4
      | .inl r => if r.val = i.val then 2
                  else if r.val < i.val then (if r.val % 2 = 0 then 0 else 1)
                  else (if r.val % 2 = 0 then 1 else 0)
      | .inr (.inl a') => if a' = b then 2 else 3
      | .inr (.inr r) => r
    apply mk_col4 f
    intro x y hxy hne
    rcases x with r₁ | (a₁ | p₁) <;> rcases y with r₂ | (a₂ | p₂)
    · simp only [HGraph, hAdj] at hxy; simp only [f]; split_ifs <;> omega
    · simp only [f]
      by_cases h1 : r₁.val = i.val ∧ a₂ = b
      · exfalso
        exact hne (Or.inl ⟨congrArg Sum.inl (Fin.ext h1.1),
          congrArg (Sum.inr ∘ Sum.inl) h1.2⟩)
      · split_ifs <;> simp_all
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      rcases hxy with ⟨hr, hp⟩ | ⟨hr, hp⟩
      · have h1 : ¬ (0 = i.val) := by omega
        have h2 : 0 < i.val := by omega
        simp only [hr, h1, h2, ↓reduceIte, Nat.zero_mod]
        exact hp.symm
      · by_cases hi2m : i.val = 2 * m
        · simp only [hr, hi2m, ↓reduceIte, hp]; decide
        · have h1 : r₁.val ≠ i.val := by omega
          have h2 : ¬ (r₁.val < i.val) := by omega
          have hev : r₁.val % 2 = 0 := by omega
          simp only [h1, ↓reduceIte, h2, hev, hp]; decide
    · simp only [f]
      by_cases h1 : r₂.val = i.val ∧ a₁ = b
      · exfalso
        exact hne (Or.inr ⟨congrArg (Sum.inr ∘ Sum.inl) h1.2,
          congrArg Sum.inl (Fin.ext h1.1)⟩)
      · split_ifs <;> simp_all
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      by_cases h1 : a₁ = b <;> by_cases h2 : a₂ = b
      · exact absurd (h1.trans h2.symm) hxy
      · simp [h1, h2]
      · simp [h1, h2]
      · exfalso; omega
    · exact False.elim hxy
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      rcases hxy with ⟨hr, hp⟩ | ⟨hr, hp⟩
      · have h1 : ¬ (0 = i.val) := by omega
        have h2 : 0 < i.val := by omega
        simp only [hr, h1, h2, ↓reduceIte, Nat.zero_mod]
        exact hp
      · by_cases hi2m : i.val = 2 * m
        · simp only [hr, hi2m, ↓reduceIte, hp]; decide
        · have h1 : r₂.val ≠ i.val := by omega
          have h2 : ¬ (r₂.val < i.val) := by omega
          have hev : r₂.val % 2 = 0 := by omega
          simp only [h1, ↓reduceIte, h2, hev, hp]; decide
    · exact False.elim hxy
    · exact hxy

private lemma col4_del_inl_inr {m : ℕ} {i : Fin (2 * m + 1)} {q : Fin 4}
    (huv : (HGraph m).Adj (.inl i) (.inr (.inr q))) :
    (HGraph m \ SimpleGraph.fromEdgeSet {s(Sum.inl i, Sum.inr (Sum.inr q))}).Colorable 4 := by
  simp only [HGraph, hAdj] at huv
  rcases huv with ⟨hi0, hq0⟩ | ⟨hi2m, hq0⟩
  · let g : Fin 4 → Fin 4 := fun r =>
      if r = 0 then 1
      else if r = q then 0
      else if q = 1 then (if r = 2 then 2 else 3)
      else (if r = 1 then 2 else 3)
    have hg_inj : Function.Injective g := by
      fin_cases q
      · exact absurd rfl hq0
      · decide
      · decide
      · decide
    let f : V m → Fin 4
      | .inl r => if r.val % 2 = 0 then 0 else 1
      | .inr (.inl a) => if a = 0 then 2 else 3
      | .inr (.inr r) => g r
    apply mk_col4 f
    intro x y hxy hne
    rcases x with r₁ | (a₁ | p₁) <;> rcases y with r₂ | (a₂ | p₂)
    · simp only [HGraph, hAdj] at hxy; simp only [f]; split_ifs <;> omega
    · simp only [f]; split_ifs <;> decide
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      rcases hxy with ⟨hr1, _⟩ | ⟨hr1, hp2⟩
      · by_cases hpq : p₂ = q
        · exfalso
          exact hne (Or.inl ⟨congrArg Sum.inl (Fin.ext (by omega)),
            congrArg (Sum.inr ∘ Sum.inr) hpq⟩)
        · simp only [hr1, Nat.zero_mod, ↓reduceIte]
          intro h0
          have : g p₂ = g q := by rw [← h0]; simp [g, hq0]
          exact hpq (hg_inj this)
      · have hev : r₁.val % 2 = 0 := by omega
        simp [hev, hp2, g]
    · simp only [f]; split_ifs <;> decide
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
      · exact absurd (h1.trans h2.symm) hxy
      · simp [h1, h2]
      · simp [h1, h2]
      · exfalso; omega
    · exact False.elim hxy
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      rcases hxy with ⟨hr2, _⟩ | ⟨hr2, hp1⟩
      · by_cases hpq : p₁ = q
        · exfalso
          exact hne (Or.inr ⟨congrArg (Sum.inr ∘ Sum.inr) hpq,
            congrArg Sum.inl (Fin.ext (by omega))⟩)
        · simp only [hr2, Nat.zero_mod, ↓reduceIte]
          intro h0
          have : g p₁ = g q := by rw [h0]; simp [g, hq0]
          exact hpq (hg_inj this)
      · have hev : r₂.val % 2 = 0 := by omega
        simp [hev, hp1, g]
    · exact False.elim hxy
    · exact fun h => hxy (hg_inj h)
  · let f : V m → Fin 4
      | .inl r => if r.val % 2 = 0 then 0 else 1
      | .inr (.inl a) => if a = 0 then 2 else 3
      | .inr (.inr r) => r
    apply mk_col4 f
    intro x y hxy hne
    rcases x with r₁ | (a₁ | p₁) <;> rcases y with r₂ | (a₂ | p₂)
    · simp only [HGraph, hAdj] at hxy; simp only [f]; split_ifs <;> omega
    · simp only [f]; split_ifs <;> decide
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      rcases hxy with ⟨hr1, hp2⟩ | ⟨hr1, hp2⟩
      · simp [hr1, hp2.symm]
      · exfalso
        exact hne (Or.inl ⟨congrArg Sum.inl (Fin.ext (by omega)),
          congrArg (Sum.inr ∘ Sum.inr) (hp2.trans hq0.symm)⟩)
    · simp only [f]; split_ifs <;> decide
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
      · exact absurd (h1.trans h2.symm) hxy
      · simp [h1, h2]
      · simp [h1, h2]
      · exfalso; omega
    · exact False.elim hxy
    · simp only [HGraph, hAdj] at hxy
      simp only [f]
      rcases hxy with ⟨hr2, hp1⟩ | ⟨hr2, hp1⟩
      · simp [hr2, hp1]
      · exfalso
        exact hne (Or.inr ⟨congrArg (Sum.inr ∘ Sum.inr) (hp1.trans hq0.symm),
          congrArg Sum.inl (Fin.ext (by omega))⟩)
    · exact False.elim hxy
    · exact hxy

private lemma col4_del_k4 {m : ℕ} {p q : Fin 4}
    (huv : (HGraph m).Adj (.inr (.inr p)) (.inr (.inr q))) :
    (HGraph m \ SimpleGraph.fromEdgeSet {s(Sum.inr (Sum.inr p), Sum.inr (Sum.inr q))}).Colorable 4 := by
  simp only [HGraph, hAdj] at huv
  let g : Fin 4 → Fin 4 → Fin 4 → Fin 4 := fun p q r =>
    if r = p ∨ r = q then 1
    else if ∀ s : Fin 4, s ≠ p → s ≠ q → r ≤ s then 2 else 3
  have hg_ne0 : ∀ r : Fin 4, g p q r ≠ 0 := by
    intro r; simp only [g]; split_ifs <;> decide
  have hg_valid : ∀ p' q' r₁ r₂ : Fin 4, p' ≠ q' → r₁ ≠ r₂ →
      ¬ ((r₁ = p' ∧ r₂ = q') ∨ (r₁ = q' ∧ r₂ = p')) → g p' q' r₁ ≠ g p' q' r₂ := by
    decide
  let f : V m → Fin 4
    | .inl r => if r.val % 2 = 0 then 0 else 1
    | .inr (.inl a) => if a = 0 then 2 else 3
    | .inr (.inr r) => g p q r
  apply mk_col4 f
  intro x y hxy hne
  rcases x with r₁ | (a₁ | p₁) <;> rcases y with r₂ | (a₂ | p₂)
  · simp only [HGraph, hAdj] at hxy; simp only [f]; split_ifs <;> omega
  · simp only [f]; split_ifs <;> decide
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    rcases hxy with ⟨hr1, _⟩ | ⟨hr1, _⟩
    · simp only [hr1, Nat.zero_mod, ↓reduceIte]; exact (hg_ne0 p₂).symm
    · have hev : r₁.val % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]; exact (hg_ne0 p₂).symm
  · simp only [f]; split_ifs <;> decide
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    by_cases h1 : a₁ = 0 <;> by_cases h2 : a₂ = 0
    · exact absurd (h1.trans h2.symm) hxy
    · simp [h1, h2]
    · simp [h1, h2]
    · exfalso; omega
  · exact False.elim hxy
  · simp only [HGraph, hAdj] at hxy
    simp only [f]
    rcases hxy with ⟨hr2, _⟩ | ⟨hr2, _⟩
    · simp only [hr2, Nat.zero_mod, ↓reduceIte]; exact hg_ne0 p₁
    · have hev : r₂.val % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]; exact hg_ne0 p₁
  · exact False.elim hxy
  · simp only [HGraph, hAdj] at hxy
    apply hg_valid p q p₁ p₂ huv hxy
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne (Or.inl ⟨rfl, rfl⟩)
    · exact hne (Or.inr ⟨rfl, rfl⟩)

private lemma colorable_four_of_delete_edge (m : ℕ) (hm : 1 ≤ m) {u v : V m}
    (huv : (HGraph m).Adj u v) :
    (HGraph m \ SimpleGraph.fromEdgeSet {s(u, v)}).Colorable 4 := by
  rcases u with i | (a | p) <;> rcases v with j | (b | q)
  · exact col4_del_path huv
  · exact col4_del_cross hm i b
  · exact col4_del_inl_inr huv
  · rw [Sym2.eq_swap]; exact col4_del_cross hm j a
  · exact col4_del_k2 hm huv
  · exact False.elim huv
  · rw [Sym2.eq_swap]; exact col4_del_inl_inr huv.symm
  · exact False.elim huv
  · exact col4_del_k4 huv

private lemma hGraph_critical (m : ℕ) (hm : 1 ≤ m) : Critical (HGraph m) 5 := by
  refine ⟨colorable_five m hm, not_colorable_four m, ?_, ?_⟩
  · intro v
    have hnbr : ∃ w : V m, (HGraph m).Adj v w := by
      rcases v with i | (a | p)
      · exact ⟨.inr (.inl 0), trivial⟩
      · exact ⟨.inl ⟨0, by omega⟩, trivial⟩
      · by_cases hp : p = 0
        · exact ⟨.inr (.inr 1), by simp [HGraph, hAdj, hp]⟩
        · exact ⟨.inr (.inr 0), by simp [HGraph, hAdj, hp]⟩
    obtain ⟨w, hvw⟩ := hnbr
    obtain ⟨c⟩ := colorable_four_of_delete_edge m hm hvw
    refine ⟨SimpleGraph.Coloring.mk (fun x : ↥(({v} : Set (V m))ᶜ) => c x.1) ?_⟩
    intro x y hxy
    apply c.valid
    refine ⟨hxy, ?_⟩
    rintro ⟨hmem, _⟩
    change s(x.1, y.1) ∈ ({s(v, w)} : Set (Sym2 (V m))) at hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact x.2 h1
    · exact y.2 h2
  · intro H' hlt
    have hne : H' ≠ HGraph m := ne_of_lt hlt
    have hle : H' ≤ HGraph m := le_of_lt hlt
    have hex : ∃ u v : V m, (HGraph m).Adj u v ∧ ¬ H'.Adj u v := by
      by_contra hnot
      push Not at hnot
      apply hne
      ext u v
      exact ⟨fun h => hle h, fun h => hnot u v h⟩
    obtain ⟨u, v, huv, hnuv⟩ := hex
    obtain ⟨c⟩ := colorable_four_of_delete_edge m hm huv
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro x y hxy
    apply c.valid
    refine ⟨hle hxy, ?_⟩
    rintro ⟨hmem, _⟩
    change s(x, y) ∈ ({s(u, v)} : Set (Sym2 (V m))) at hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnuv hxy
    · exact hnuv hxy.symm

private lemma between_le_36 (m : ℕ) (c : (HGraph m).Coloring (Fin 5)) :
    ∃ a b : Fin 5, a ≠ b ∧ between (HGraph m) c a b ≤ 36 := by
  let a : Fin 5 := c (.inr (.inl 0))
  let b : Fin 5 := c (.inr (.inl 1))
  have hab : a ≠ b :=
    c.valid (show (HGraph m).Adj (.inr (.inl 0)) (.inr (.inl 1)) from by simp [HGraph, hAdj])
  refine ⟨a, b, hab, ?_⟩
  unfold between
  classical
  let R : Finset (V m) := Finset.univ.image Sum.inr
  have hR_card : R.card ≤ 6 := by
    calc R.card ≤ (Finset.univ : Finset (Sum (Fin 2) (Fin 4))).card := Finset.card_image_le
      _ = 6 := by decide
  have hsub : (Finset.univ : Finset (V m × V m)).filter
      (fun p => c p.1 = a ∧ c p.2 = b ∧ (HGraph m).Adj p.1 p.2) ⊆ R ×ˢ R := by
    intro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_product]
    constructor
    · rcases x with i | r
      · exfalso
        exact c.valid (show (HGraph m).Adj (.inl i) (.inr (.inl 0)) from trivial) hp.1
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    · rcases y with j | r
      · exfalso
        exact c.valid (show (HGraph m).Adj (.inl j) (.inr (.inl 1)) from trivial) hp.2.1
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  calc ((Finset.univ : Finset (V m × V m)).filter
        (fun p => c p.1 = a ∧ c p.2 = b ∧ (HGraph m).Adj p.1 p.2)).card
      ≤ (R ×ˢ R).card := Finset.card_le_card hsub
    _ = R.card * R.card := Finset.card_product R R
    _ ≤ 6 * 6 := Nat.mul_le_mul hR_card hR_card
    _ = 36 := by norm_num

end OMA.S_mo_333362.Proof

theorem OMA.solution : type_of% @OMA.S_mo_333362.main := by
  intro h
  obtain ⟨n₀, hn₀⟩ := h 5 (by norm_num) (1 / 2) (by norm_num)
  let m : ℕ := max n₀ 200
  have hm : 1 ≤ m := by omega
  have hcard : Fintype.card (OMA.S_mo_333362.Proof.V m) = 2 * m + 7 := by
    simp only [OMA.S_mo_333362.Proof.V, Fintype.card_sum, Fintype.card_fin]
  obtain ⟨c, hc⟩ := hn₀ (OMA.S_mo_333362.Proof.V m) (OMA.S_mo_333362.Proof.HGraph m)
    (by omega) (OMA.S_mo_333362.Proof.hGraph_critical m hm)
    (OMA.S_mo_333362.Proof.compl_connected m hm)
  obtain ⟨a, b, hab, hle36⟩ := OMA.S_mo_333362.Proof.between_le_36 m c
  have hge := hc a b hab
  rw [hcard] at hge
  have h36 : (OMA.S_mo_333362.between (OMA.S_mo_333362.Proof.HGraph m) c a b : ℝ) ≤ 36 := by
    exact_mod_cast hle36
  have hm200 : (200 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right n₀ 200
  push_cast at hge
  linarith
