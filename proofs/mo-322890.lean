import OMAStatements.S_mo_322890
import Mathlib

-- Problem: mo-322890
-- Upstream: https://mathoverflow.net/questions/322890
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_322890 in
theorem OMA.finHit_iff (m d : Nat) (f : Fin (m + 1) → Fin (d + 1)) (j : Fin (d + 1)) :
    ∀ k, k ≤ m + 1 → (finHitFrom m d f j k = true ↔ ∃ i : Fin (m + 1), i.val < k ∧ (f i).val = j.val) := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · intro h; exact absurd h (by simp [finHitFrom])
    · rintro ⟨i, hi, _⟩; omega
  | succ k ih =>
    intro hk
    unfold finHitFrom
    by_cases h : k < m + 1
    · rw [dif_pos h]
      by_cases e : (f ⟨k, h⟩).val = j.val
      · have t : ((f ⟨k, h⟩).val == j.val) = true := by simp [e]
        rw [if_pos t]
        exact ⟨fun _ => ⟨⟨k, h⟩, Nat.lt_succ_self k, e⟩, fun _ => rfl⟩
      · have t : ¬ ((f ⟨k, h⟩).val == j.val) = true := by simp [e]
        rw [if_neg t, ih (by omega)]
        constructor
        · rintro ⟨i, hi, hh⟩; exact ⟨i, by omega, hh⟩
        · rintro ⟨i, hi, hh⟩
          by_cases c : i.val = k
          · exfalso
            have q : i = ⟨k, h⟩ := Fin.ext c
            rw [q] at hh
            exact e hh
          · exact ⟨i, by omega, hh⟩
    · rw [dif_neg h]
      constructor
      · intro h'; cases h'
      · rintro ⟨i, hi, _⟩; exfalso; omega

open OMA.S_mo_322890 in
theorem OMA.allHit_iff (m d : Nat) (f : Fin (m + 1) → Fin (d + 1)) :
    ∀ k, k ≤ d + 1 → (allHitBelow m d f k = false ↔
      ∃ j : Fin (d + 1), j.val < k ∧ finHitFrom m d f j (m + 1) = false) := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · intro h; exact absurd h (by simp [allHitBelow])
    · rintro ⟨j, hj, _⟩; omega
  | succ k ih =>
    intro hk
    have h : k < d + 1 := by omega
    unfold allHitBelow
    rw [dif_pos h, Bool.and_eq_false_iff, ih (by omega)]
    constructor
    · rintro (h1 | ⟨j, hj, hh⟩)
      · exact ⟨⟨k, h⟩, Nat.lt_succ_self k, h1⟩
      · exact ⟨j, by omega, hh⟩
    · rintro ⟨j, hj, hh⟩
      by_cases c : j.val = k
      · left
        have q : j = ⟨k, h⟩ := Fin.ext c
        rw [← q]; exact hh
      · right; exact ⟨j, by omega, hh⟩

open OMA.S_mo_322890 in
theorem OMA.surj_iff (d n : Nat) (α : MonoMap n d) :
    isSurjBool α = false ↔ ∃ j : Fin (d + 1), ∀ i : Fin (n + 1), α.toFun i ≠ j := by
  unfold isSurjBool
  rw [OMA.allHit_iff n d α.toFun (d + 1) (Nat.le_refl _)]
  constructor
  · rintro ⟨j, _, hh⟩
    refine ⟨j, fun i e => ?_⟩
    have t : finHitFrom n d α.toFun j (n + 1) = true :=
      (OMA.finHit_iff n d α.toFun j (n + 1) (Nat.le_refl _)).mpr ⟨i, i.isLt, by rw [e]⟩
    rw [t] at hh; cases hh
  · rintro ⟨j, hj⟩
    refine ⟨j, j.isLt, ?_⟩
    cases hb : finHitFrom n d α.toFun j (n + 1) with
    | false => rfl
    | true =>
      obtain ⟨i, _, hi⟩ := (OMA.finHit_iff n d α.toFun j (n + 1) (Nat.le_refl _)).mp hb
      exact absurd (Fin.ext hi) (hj i)

open OMA.S_mo_322890 in
theorem OMA.mono_ext {m n : Nat} (a b : MonoMap m n)
    (h : ∀ i, (a.toFun i).val = (b.toFun i).val) : a = b := by
  cases a with
  | mk fa ma =>
    cases b with
    | mk fb mb =>
      have q : fa = fb := funext fun i => Fin.ext (h i)
      subst q
      rfl

open OMA.S_mo_322890 in
theorem OMA.cone (C : OrderedSimpComplex) (t : C.V) (ht : ∀ v, C.le v t)
    (ht0 : C.IsFace (fun _ : Fin (0 + 1) => t))
    (hf : ∀ (n : Nat) (f g : Fin (n + 1) → C.V), C.IsFace f → (∀ i, g i = f i ∨ g i = t) → C.IsFace g) :
    IsSimpliciallyContractible (nerve C) := by
  refine ⟨⟨fun _ => t, fun _ _ _ => C.le_refl t, ht0⟩, ⟨{
    hom := { app := fun n p => ⟨fun i => if (p.2.toFun i).val = 0 then p.1.val i else t, ?_, ?_⟩, naturality := ?_ }
    at_zero := ?_
    at_one := ?_ }⟩⟩
  · intro i j h
    have m := p.2.monotone i j h
    show C.le (if (p.2.toFun i).val = 0 then p.1.val i else t) (if (p.2.toFun j).val = 0 then p.1.val j else t)
    by_cases a : (p.2.toFun i).val = 0
    · by_cases b : (p.2.toFun j).val = 0
      · rw [if_pos a, if_pos b]; exact p.1.property.1 i j h
      · rw [if_pos a, if_neg b]; exact ht _
    · by_cases b : (p.2.toFun j).val = 0
      · exfalso; omega
      · rw [if_neg a, if_neg b]; exact C.le_refl t
  · refine hf n p.1.val _ p.1.property.2 (fun i => ?_)
    by_cases a : (p.2.toFun i).val = 0
    · exact Or.inl (if_pos a)
    · exact Or.inr (if_neg a)
  · intro m n α x
    exact Subtype.ext rfl
  · intro n x
    exact Subtype.ext (funext fun i => (if_pos rfl : (if (0 : Nat) = 0 then x.val i else t) = x.val i))
  · intro n x
    exact Subtype.ext (funext fun i => (if_neg (Nat.succ_ne_zero 0) : (if (1 : Nat) = 0 then x.val i else t) = t))

open OMA.S_mo_322890 in
theorem OMA.coneEdge : IsSimpliciallyContractible (nerve edgeSubdivComplex) := by
  refine OMA.cone edgeSubdivComplex .vm (fun v => by cases v <;> exact Nat.le_of_ble_eq_true rfl)
    (Or.inl (fun _ => Or.inr rfl)) ?_
  intro n f g hF hg
  have hF' : (∀ i, f i = .v0 ∨ f i = .vm) ∨ (∀ i, f i = .v1 ∨ f i = .vm) := hF
  show (∀ i, g i = .v0 ∨ g i = .vm) ∨ (∀ i, g i = .v1 ∨ g i = .vm)
  rcases hF' with h | h
  · exact Or.inl (fun i => by
      rcases hg i with e | e
      · rw [e]; exact h i
      · exact Or.inr e)
  · exact Or.inr (fun i => by
      rcases hg i with e | e
      · rw [e]; exact h i
      · exact Or.inr e)

open OMA.S_mo_322890 in
theorem OMA.coneStar : IsSimpliciallyContractible (nerve star2SubdivComplex) := by
  refine OMA.cone star2SubdivComplex .vc (fun v => by cases v <;> exact Nat.le_of_ble_eq_true rfl)
    (Or.inl (fun _ q => Star2Vert.noConfusion q)) ?_
  intro n f g hF hg
  have hF' : (∀ i, f i ≠ .v2) ∨ (∀ i, f i ≠ .v1) ∨ (∀ i, f i ≠ .v0) := hF
  show (∀ i, g i ≠ .v2) ∨ (∀ i, g i ≠ .v1) ∨ (∀ i, g i ≠ .v0)
  rcases hF' with h | h | h
  · exact Or.inl (fun i => by
      rcases hg i with e | e <;> rw [e]
      · exact h i
      · intro q; cases q)
  · exact Or.inr (Or.inl (fun i => by
      rcases hg i with e | e <;> rw [e]
      · exact h i
      · intro q; cases q))
  · exact Or.inr (Or.inr (fun i => by
      rcases hg i with e | e <;> rw [e]
      · exact h i
      · intro q; cases q))

open OMA.S_mo_322890 in
theorem OMA.coneTri : IsSimpliciallyContractible (nerve edgeInTriComplex) := by
  refine OMA.cone edgeInTriComplex .v2 (fun v => by cases v <;> exact Nat.le_of_ble_eq_true rfl)
    (Or.inl (fun _ q => EdgeInTriVert.noConfusion q)) ?_
  intro n f g hF hg
  have hF' : (∀ i, f i ≠ .v1) ∨ (∀ i, f i ≠ .v0) := hF
  show (∀ i, g i ≠ .v1) ∨ (∀ i, g i ≠ .v0)
  rcases hF' with h | h
  · exact Or.inl (fun i => by
      rcases hg i with e | e <;> rw [e]
      · exact h i
      · intro q; cases q)
  · exact Or.inr (fun i => by
      rcases hg i with e | e <;> rw [e]
      · exact h i
      · intro q; cases q)

open OMA.S_mo_322890 in
theorem OMA.aux1 (v : Nat) (hv : v < 2) :
    (if edgeVertRank (if v = 0 then EdgeVert.v0 else EdgeVert.v1) = 0 then 0 else 1) = v := by
  have t : v = 0 ∨ v = 1 := by omega
  rcases t with rfl | rfl <;> rfl

open OMA.S_mo_322890 in
theorem OMA.aux2 (v : Nat) (hv : v < 3) :
    (if star2VertRank (if v = 0 then Star2Vert.v0 else if v = 1 then Star2Vert.v1 else Star2Vert.v2) = 0 then 0
      else if star2VertRank (if v = 0 then Star2Vert.v0 else if v = 1 then Star2Vert.v1 else Star2Vert.v2) = 1 then 1 else 2) = v := by
  have t : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases t with rfl | rfl | rfl <;> rfl

open OMA.S_mo_322890 in
theorem OMA.g2 (v : Nat) (hv : v < 3) :
    (v ≠ 2 → (if v = 0 then Star2Vert.v0 else if v = 1 then Star2Vert.v1 else Star2Vert.v2) ≠ .v2) ∧
    (v ≠ 1 → (if v = 0 then Star2Vert.v0 else if v = 1 then Star2Vert.v1 else Star2Vert.v2) ≠ .v1) ∧
    (v ≠ 0 → (if v = 0 then Star2Vert.v0 else if v = 1 then Star2Vert.v1 else Star2Vert.v2) ≠ .v0) := by
  have t : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases t with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> intro a <;> first | exact absurd rfl a | decide

open OMA.S_mo_322890 in
theorem OMA.g2rank (v : Nat) :
    star2VertRank (if v = 0 then Star2Vert.v0 else if v = 1 then Star2Vert.v1 else Star2Vert.v2)
      = if v = 0 then 0 else if v = 1 then 1 else 2 := by
  split
  · rfl
  · split <;> rfl

open OMA.S_mo_322890 in
theorem OMA.h2 (w : Star2Vert) :
    ((if star2VertRank w = 0 then 0 else if star2VertRank w = 1 then 1 else 2) = 2 → w = .v2 ∨ w = .vc) ∧
    ((if star2VertRank w = 0 then 0 else if star2VertRank w = 1 then 1 else 2) = 1 → w = .v1) ∧
    ((if star2VertRank w = 0 then 0 else if star2VertRank w = 1 then 1 else 2) = 0 → w = .v0) := by
  cases w <;> refine ⟨?_, ?_, ?_⟩ <;> decide

open OMA.S_mo_322890 in
theorem OMA.part2a : ∃ M₁ : SubdivModel 1,
        M₁.space = nerve edgeSubdivComplex ∧
        IsSimpliciallyContractible M₁.space ∧
        ¬ ∃ s : SSetHom (standardSimplex 1) M₁.space,
            ∀ n x, s.app n ((boundaryInclMap 1).app n x) = M₁.boundaryIncl.app n x := by
  refine ⟨{
    space := nerve edgeSubdivComplex
    boundaryIncl := { app := fun n x => ⟨fun i => if (x.val.toFun i).val = 0 then .v0 else .v1, ?m1, ?f1⟩, naturality := fun _ _ => rfl }
    approx := { app := fun n σ => ⟨fun i => ⟨if edgeVertRank (σ.val i) = 0 then 0 else 1, ?b1⟩, ?m2⟩, naturality := fun _ _ => rfl }
    approx_boundary := ?ab
    isInterior := fun n x => @decide (∃ i, x.val i = EdgeVert.vm) (Classical.propDecidable _)
    isInterior_boundary := ?ib
    toBoundary := fun n x h => ⟨⟨fun i => ⟨if edgeVertRank (x.val i) = 0 then 0 else 1, ?b2⟩, ?m3⟩, ?ns⟩
    boundaryIncl_toBoundary := ?bt
    toBoundary_boundaryIncl := ?tb }, rfl, OMA.coneEdge, ?_⟩
  case m1 =>
    intro i j h
    have m := x.val.monotone i j h
    show edgeVertRank (if (x.val.toFun i).val = 0 then .v0 else .v1) ≤ edgeVertRank (if (x.val.toFun j).val = 0 then .v0 else .v1)
    by_cases a : (x.val.toFun i).val = 0
    · by_cases b : (x.val.toFun j).val = 0
      · rw [if_pos a, if_pos b] <;> exact Nat.le_refl _
      · rw [if_pos a, if_neg b]; exact Nat.le_of_ble_eq_true rfl
    · by_cases b : (x.val.toFun j).val = 0
      · exfalso; omega
      · rw [if_neg a, if_neg b] <;> exact Nat.le_refl _
  case f1 =>
    obtain ⟨j, hj⟩ := x.property
    have jl := j.isLt
    by_cases c : j.val = 0
    · exact Or.inr (fun i => Or.inl (if_neg (fun q => hj i (Fin.ext (q.trans c.symm)))))
    · refine Or.inl (fun i => Or.inl (if_pos ?_))
      have il := (x.val.toFun i).isLt
      by_cases q : (x.val.toFun i).val = 0
      · exact q
      · exact absurd (Fin.ext (by omega)) (hj i)
  case b1 => split <;> omega
  case b2 => split <;> omega
  case m2 =>
    intro i j h
    have m : edgeVertRank (σ.val i) ≤ edgeVertRank (σ.val j) := σ.property.1 i j h
    show (if edgeVertRank (σ.val i) = 0 then 0 else 1) ≤ (if edgeVertRank (σ.val j) = 0 then 0 else 1)
    repeat' split
    all_goals omega
  case m3 =>
    intro i j h
    have m : edgeVertRank (x.val i) ≤ edgeVertRank (x.val j) := x.property.1 i j h
    show (if edgeVertRank (x.val i) = 0 then 0 else 1) ≤ (if edgeVertRank (x.val j) = 0 then 0 else 1)
    repeat' split
    all_goals omega
  case ns =>
    have nvm : ¬ ∃ i, x.val i = EdgeVert.vm := @of_decide_eq_false _ (Classical.propDecidable _) h
    have hF : (∀ i, x.val i = .v0 ∨ x.val i = .vm) ∨ (∀ i, x.val i = .v1 ∨ x.val i = .vm) := x.property.2
    rcases hF with a | a
    · refine ⟨⟨1, by omega⟩, fun i q => ?_⟩
      have q' : (if edgeVertRank (x.val i) = 0 then 0 else 1) = 1 := congrArg Fin.val q
      rcases a i with e | e
      · rw [e] at q'; exact absurd q' (by decide)
      · exact nvm ⟨i, e⟩
    · refine ⟨⟨0, by omega⟩, fun i q => ?_⟩
      have q' : (if edgeVertRank (x.val i) = 0 then 0 else 1) = 0 := congrArg Fin.val q
      rcases a i with e | e
      · rw [e] at q'; exact absurd q' (by decide)
      · exact nvm ⟨i, e⟩
  case ab =>
    intro n x
    apply OMA.mono_ext
    intro i
    exact OMA.aux1 _ (x.val.toFun i).isLt
  case ib =>
    intro n x
    refine @decide_eq_false _ (Classical.propDecidable _) ?_
    rintro ⟨i, hi⟩
    have hi' : (if (x.val.toFun i).val = 0 then EdgeVert.v0 else EdgeVert.v1) = EdgeVert.vm := hi
    by_cases c : (x.val.toFun i).val = 0
    · rw [if_pos c] at hi'; cases hi'
    · rw [if_neg c] at hi'; cases hi'
  case bt =>
    intro n x h
    have nvm : ¬ ∃ i, x.val i = EdgeVert.vm := @of_decide_eq_false _ (Classical.propDecidable _) h
    apply Subtype.ext
    funext i
    have q : x.val i ≠ EdgeVert.vm := fun e => nvm ⟨i, e⟩
    have key : ∀ w : EdgeVert, w ≠ EdgeVert.vm →
        (if (if edgeVertRank w = 0 then 0 else 1) = 0 then EdgeVert.v0 else EdgeVert.v1) = w := by
      intro w hw
      cases w <;> first | rfl | exact absurd rfl hw
    exact key (x.val i) q
  case tb =>
    intro n x
    apply Subtype.ext
    apply OMA.mono_ext
    intro i
    exact OMA.aux1 _ (x.val.toFun i).isLt
  rintro ⟨s, hs⟩
  have e0 : (s.app 1 (monoId 1)).val ⟨0, Nat.zero_lt_succ 1⟩ = EdgeVert.v0 :=
    congrArg (fun z => z.val ⟨0, Nat.zero_lt_succ 0⟩)
      ((s.naturality (⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, fun _ _ _ => Nat.le_refl 0⟩ : MonoMap 0 1) (monoId 1)).symm.trans
        (hs 0 ⟨⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, fun _ _ _ => Nat.le_refl 0⟩,
          ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, fun i q => Nat.zero_ne_one (congrArg Fin.val q)⟩⟩))
  have e1 : (s.app 1 (monoId 1)).val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = EdgeVert.v1 :=
    congrArg (fun z => z.val ⟨0, Nat.zero_lt_succ 0⟩)
      ((s.naturality (⟨fun _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, fun _ _ _ => Nat.le_refl 1⟩ : MonoMap 0 1) (monoId 1)).symm.trans
        (hs 0 ⟨⟨fun _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩, fun _ _ _ => Nat.le_refl 1⟩,
          ⟨⟨0, Nat.zero_lt_succ 1⟩, fun i q => Nat.one_ne_zero (congrArg Fin.val q)⟩⟩))
  have hF : (∀ i, (s.app 1 (monoId 1)).val i = .v0 ∨ (s.app 1 (monoId 1)).val i = .vm) ∨
      (∀ i, (s.app 1 (monoId 1)).val i = .v1 ∨ (s.app 1 (monoId 1)).val i = .vm) := (s.app 1 (monoId 1)).property.2
  rcases hF with a | a
  · have t := a ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    rw [e1] at t
    rcases t with q | q <;> cases q
  · have t := a ⟨0, Nat.zero_lt_succ 1⟩
    rw [e0] at t
    rcases t with q | q <;> cases q

open OMA.S_mo_322890 in
theorem OMA.part2b : ∃ M₂ : SubdivModel 2,
        M₂.space = nerve star2SubdivComplex ∧
        IsSimpliciallyContractible M₂.space ∧
        (¬ ∃ f : Star2Vert → Bary2Vert, ∃ g : Bary2Vert → Star2Vert,
            (∀ b, f (g b) = b)) ∧
        (∃ e01 e02 e12 : (nerve star2SubdivComplex).obj 1,
          IsNondegEdge star2SubdivComplex e01 ∧
          IsNondegEdge star2SubdivComplex e02 ∧
          IsNondegEdge star2SubdivComplex e12 ∧
          e01.val ⟨0, Nat.zero_lt_succ 1⟩ = .v0 ∧ e01.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = .v1 ∧
          e02.val ⟨0, Nat.zero_lt_succ 1⟩ = .v0 ∧ e02.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = .v2 ∧
          e12.val ⟨0, Nat.zero_lt_succ 1⟩ = .v1 ∧ e12.val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = .v2) := by
  refine ⟨{
    space := nerve star2SubdivComplex
    boundaryIncl := { app := fun n x => ⟨fun i => if (x.val.toFun i).val = 0 then .v0 else if (x.val.toFun i).val = 1 then .v1 else .v2, ?m1, ?f1⟩, naturality := fun _ _ => rfl }
    approx := { app := fun n σ => ⟨fun i => ⟨if star2VertRank (σ.val i) = 0 then 0 else if star2VertRank (σ.val i) = 1 then 1 else 2, ?b1⟩, ?m2⟩, naturality := fun _ _ => rfl }
    approx_boundary := ?ab
    isInterior := fun n x => @decide (∃ i, x.val i = Star2Vert.vc) (Classical.propDecidable _)
    isInterior_boundary := ?ib
    toBoundary := fun n x h => ⟨⟨fun i => ⟨if star2VertRank (x.val i) = 0 then 0 else if star2VertRank (x.val i) = 1 then 1 else 2, ?b2⟩, ?m3⟩, ?ns⟩
    boundaryIncl_toBoundary := ?bt
    toBoundary_boundaryIncl := ?tb }, rfl, OMA.coneStar, ?_, ?_⟩
  case m1 =>
    intro i j h
    have m := x.val.monotone i j h
    show star2VertRank (if (x.val.toFun i).val = 0 then .v0 else if (x.val.toFun i).val = 1 then .v1 else .v2) ≤
      star2VertRank (if (x.val.toFun j).val = 0 then .v0 else if (x.val.toFun j).val = 1 then .v1 else .v2)
    rw [OMA.g2rank, OMA.g2rank]
    repeat' split
    all_goals omega
  case f1 =>
    obtain ⟨j, hj⟩ := x.property
    have jl := j.isLt
    have t : j.val = 2 ∨ j.val = 1 ∨ j.val = 0 := by omega
    rcases t with c | c | c
    · exact Or.inl (fun i => (OMA.g2 _ (x.val.toFun i).isLt).1 (fun q => hj i (Fin.ext (q.trans c.symm))))
    · exact Or.inr (Or.inl (fun i => (OMA.g2 _ (x.val.toFun i).isLt).2.1 (fun q => hj i (Fin.ext (q.trans c.symm)))))
    · exact Or.inr (Or.inr (fun i => (OMA.g2 _ (x.val.toFun i).isLt).2.2 (fun q => hj i (Fin.ext (q.trans c.symm)))))
  case b1 =>
    repeat' split
    all_goals omega
  case b2 =>
    repeat' split
    all_goals omega
  case m2 =>
    intro i j h
    have m : star2VertRank (σ.val i) ≤ star2VertRank (σ.val j) := σ.property.1 i j h
    show (if star2VertRank (σ.val i) = 0 then 0 else if star2VertRank (σ.val i) = 1 then 1 else 2) ≤
      (if star2VertRank (σ.val j) = 0 then 0 else if star2VertRank (σ.val j) = 1 then 1 else 2)
    repeat' split
    all_goals omega
  case m3 =>
    intro i j h
    have m : star2VertRank (x.val i) ≤ star2VertRank (x.val j) := x.property.1 i j h
    show (if star2VertRank (x.val i) = 0 then 0 else if star2VertRank (x.val i) = 1 then 1 else 2) ≤
      (if star2VertRank (x.val j) = 0 then 0 else if star2VertRank (x.val j) = 1 then 1 else 2)
    repeat' split
    all_goals omega
  case ns =>
    have nvc : ¬ ∃ i, x.val i = Star2Vert.vc := @of_decide_eq_false _ (Classical.propDecidable _) h
    have hF : (∀ i, x.val i ≠ .v2) ∨ (∀ i, x.val i ≠ .v1) ∨ (∀ i, x.val i ≠ .v0) := x.property.2
    rcases hF with a | a | a
    · refine ⟨⟨2, by omega⟩, fun i q => ?_⟩
      have q' : (if star2VertRank (x.val i) = 0 then 0 else if star2VertRank (x.val i) = 1 then 1 else 2) = 2 := congrArg Fin.val q
      rcases (OMA.h2 _).1 q' with e | e
      · exact a i e
      · exact nvc ⟨i, e⟩
    · refine ⟨⟨1, by omega⟩, fun i q => ?_⟩
      have q' : (if star2VertRank (x.val i) = 0 then 0 else if star2VertRank (x.val i) = 1 then 1 else 2) = 1 := congrArg Fin.val q
      exact a i ((OMA.h2 _).2.1 q')
    · refine ⟨⟨0, by omega⟩, fun i q => ?_⟩
      have q' : (if star2VertRank (x.val i) = 0 then 0 else if star2VertRank (x.val i) = 1 then 1 else 2) = 0 := congrArg Fin.val q
      exact a i ((OMA.h2 _).2.2 q')
  case ab =>
    intro n x
    apply OMA.mono_ext
    intro i
    exact OMA.aux2 _ (x.val.toFun i).isLt
  case ib =>
    intro n x
    refine @decide_eq_false _ (Classical.propDecidable _) ?_
    rintro ⟨i, hi⟩
    have hi' : (if (x.val.toFun i).val = 0 then Star2Vert.v0 else if (x.val.toFun i).val = 1 then Star2Vert.v1 else Star2Vert.v2) = Star2Vert.vc := hi
    by_cases c : (x.val.toFun i).val = 0
    · rw [if_pos c] at hi'; cases hi'
    · rw [if_neg c] at hi'
      by_cases c' : (x.val.toFun i).val = 1
      · rw [if_pos c'] at hi'; cases hi'
      · rw [if_neg c'] at hi'; cases hi'
  case bt =>
    intro n x h
    have nvc : ¬ ∃ i, x.val i = Star2Vert.vc := @of_decide_eq_false _ (Classical.propDecidable _) h
    apply Subtype.ext
    funext i
    have q : x.val i ≠ Star2Vert.vc := fun e => nvc ⟨i, e⟩
    have key : ∀ w : Star2Vert, w ≠ Star2Vert.vc →
        (if (if star2VertRank w = 0 then 0 else if star2VertRank w = 1 then 1 else 2) = 0 then Star2Vert.v0
          else if (if star2VertRank w = 0 then 0 else if star2VertRank w = 1 then 1 else 2) = 1 then Star2Vert.v1 else Star2Vert.v2) = w := by
      intro w hw
      cases w <;> first | rfl | exact absurd rfl hw
    exact key (x.val i) q
  case tb =>
    intro n x
    apply Subtype.ext
    apply OMA.mono_ext
    intro i
    exact OMA.aux2 _ (x.val.toFun i).isLt
  · rintro ⟨f, g, h⟩
    obtain ⟨r, hr0, hr1, hr2, hr3, hr4⟩ : ∃ r : Bary2Vert → Nat,
        r .s0 = 0 ∧ r .s1 = 1 ∧ r .s2 = 2 ∧ r .s01 = 3 ∧ r .s02 = 4 :=
      ⟨fun x => match x with
        | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s01 => 3 | .s02 => 4 | _ => 5, rfl, rfl, rfl, rfl, rfl⟩
    have k : ∀ x, r x = r (f .v0) ∨ r x = r (f .v1) ∨ r x = r (f .v2) ∨ r x = r (f .vc) := by
      intro x
      have e := h x
      generalize g x = y at e
      rw [← e]
      cases y
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have k0 := k .s0
    have k1 := k .s1
    have k2 := k .s2
    have k3 := k .s01
    have k4 := k .s02
    rw [hr0] at k0
    rw [hr1] at k1
    rw [hr2] at k2
    rw [hr3] at k3
    rw [hr4] at k4
    omega
  · refine ⟨⟨fun i => if i.val = 0 then .v0 else .v1, ?_, Or.inl ?_⟩,
      ⟨fun i => if i.val = 0 then .v0 else .v2, ?_, Or.inr (Or.inl ?_)⟩,
      ⟨fun i => if i.val = 0 then .v1 else .v2, ?_, Or.inr (Or.inr ?_)⟩, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro i j h
      show star2VertRank (if i.val = 0 then .v0 else .v1) ≤ star2VertRank (if j.val = 0 then .v0 else .v1)
      by_cases a : i.val = 0
      · by_cases b : j.val = 0
        · rw [if_pos a, if_pos b] <;> exact Nat.le_refl _
        · rw [if_pos a, if_neg b]; exact Nat.le_of_ble_eq_true rfl
      · by_cases b : j.val = 0
        · exfalso; omega
        · rw [if_neg a, if_neg b] <;> exact Nat.le_refl _
    · intro i
      show (if i.val = 0 then Star2Vert.v0 else Star2Vert.v1) ≠ Star2Vert.v2
      split <;> decide
    · intro i j h
      show star2VertRank (if i.val = 0 then .v0 else .v2) ≤ star2VertRank (if j.val = 0 then .v0 else .v2)
      by_cases a : i.val = 0
      · by_cases b : j.val = 0
        · rw [if_pos a, if_pos b] <;> exact Nat.le_refl _
        · rw [if_pos a, if_neg b]; exact Nat.le_of_ble_eq_true rfl
      · by_cases b : j.val = 0
        · exfalso; omega
        · rw [if_neg a, if_neg b] <;> exact Nat.le_refl _
    · intro i
      show (if i.val = 0 then Star2Vert.v0 else Star2Vert.v2) ≠ Star2Vert.v1
      split <;> decide
    · intro i j h
      show star2VertRank (if i.val = 0 then .v1 else .v2) ≤ star2VertRank (if j.val = 0 then .v1 else .v2)
      by_cases a : i.val = 0
      · by_cases b : j.val = 0
        · rw [if_pos a, if_pos b] <;> exact Nat.le_refl _
        · rw [if_pos a, if_neg b]; exact Nat.le_of_ble_eq_true rfl
      · by_cases b : j.val = 0
        · exfalso; omega
        · rw [if_neg a, if_neg b] <;> exact Nat.le_refl _
    · intro i
      show (if i.val = 0 then Star2Vert.v1 else Star2Vert.v2) ≠ Star2Vert.v0
      split <;> decide
    · show (Star2Vert.v0) ≠ Star2Vert.v1
      decide
    · show (Star2Vert.v0) ≠ Star2Vert.v2
      decide
    · show (Star2Vert.v1) ≠ Star2Vert.v2
      decide

open OMA.S_mo_322890 in
theorem OMA.bd0 (n : Nat) (x : (boundarySimplex 0).obj n) : False := by
  obtain ⟨j, hj⟩ := x.property
  have a := j.isLt
  have b := (x.val.toFun ⟨0, Nat.succ_pos n⟩).isLt
  exact hj ⟨0, Nat.succ_pos n⟩ (Fin.ext (by omega))

open OMA.S_mo_322890 in
theorem OMA.step {d : Nat} (S : SubdivModel d) (hS : S.space = standardSimplex d) :
    Nonempty (LocalSubdivStep S.space S.space) := by
  have P : IsLocalSubdivPushout (boundarySimplex d) (ssetId _) S S.space S.boundaryIncl (ssetId _) :=
    ⟨fun _ _ => rfl, fun Z u v hc => ⟨v, fun n y => hc n y, fun _ _ => rfl, fun w' _ h2 n p => h2 n p⟩⟩
  exact ⟨{
    dim := d
    base := boundarySimplex d
    attach := ssetId _
    model := S
    stdModel := S
    stdModel_is_std := hS
    inlK := S.boundaryIncl
    inrK := ssetId _
    pushoutK := P
    inlL := S.boundaryIncl
    inrL := ssetId _
    pushoutL := P
    approx := ssetId _
    approx_fixes_base := fun _ _ => rfl }⟩

open OMA.S_mo_322890 in
theorem OMA.part1a : ∃ (K L : OMA.S_mo_322890.SSet), Nonempty (LocalSubdivStep K L) :=
  ⟨_, _, OMA.step (d := 0) {
    space := standardSimplex 0
    boundaryIncl := boundaryInclMap 0
    approx := ssetId _
    approx_boundary := fun _ _ => rfl
    isInterior := fun _ _ => true
    isInterior_boundary := fun n x => (OMA.bd0 n x).elim
    toBoundary := fun _ _ h => Bool.noConfusion h
    boundaryIncl_toBoundary := fun _ _ h => Bool.noConfusion h
    toBoundary_boundaryIncl := fun n x => (OMA.bd0 n x).elim } rfl⟩

open OMA.S_mo_322890 in
theorem OMA.part1d (K L : OMA.S_mo_322890.SSet) (h : IsFiner K L) : Nonempty (SSetHom K L) := by
  induction h with
  | refl L => exact ⟨ssetId L⟩
  | iso e => exact ⟨e.toHom⟩
  | step s => exact ⟨s.approx⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨f⟩ := ih1
    obtain ⟨g⟩ := ih2
    exact ⟨{ app := fun n x => g.app n (f.app n x)
             naturality := fun α x => by rw [f.naturality, g.naturality] }⟩

open OMA.S_mo_322890 in
theorem OMA.part3b : ∃ (p : CombSubdivMap edgeInTriComplex (stdComplex 2))
        (j : CombSubdivMap edgeSubdivComplex edgeInTriComplex),
        p.onVert .v0 = ⟨0, Nat.zero_lt_succ 2⟩ ∧
        p.onVert .v1 = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ∧
        p.onVert .vm = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ∧
        p.onVert .v2 = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ ∧
        j.onVert .v0 = .v0 ∧ j.onVert .v1 = .v1 ∧ j.onVert .vm = .vm := by
  refine ⟨{ onVert := fun (w : EdgeInTriVert) => ⟨if w = .v0 then 0 else if w = .v2 then 2 else 1, ?_⟩
            mono := ?_
            preserves_face := fun _ _ => trivial },
          { onVert := fun (w : EdgeVert) => if w = .v0 then EdgeInTriVert.v0 else if w = .v1 then EdgeInTriVert.v1 else EdgeInTriVert.vm
            mono := ?_
            preserves_face := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · repeat' split
    all_goals omega
  · intro u v
    cases u <;> cases v <;> first | (intro _; exact Nat.le_of_ble_eq_true rfl) | (intro q; exact absurd q (by show ¬ ((_ : Nat) ≤ _); decide))
  · intro u v
    cases u <;> cases v <;> first | (intro _; exact Nat.le_of_ble_eq_true rfl) | (intro q; exact absurd q (by show ¬ ((_ : Nat) ≤ _); decide))
  · intro n f hF
    have hF' : (∀ i, f i = .v0 ∨ f i = .vm) ∨ (∀ i, f i = .v1 ∨ f i = .vm) := hF
    have k1 : ∀ w : EdgeVert, (w = .v0 ∨ w = .vm) →
        (if w = .v0 then EdgeInTriVert.v0 else if w = .v1 then EdgeInTriVert.v1 else EdgeInTriVert.vm) ≠ EdgeInTriVert.v1 := by
      intro w hw
      rcases hw with e | e <;> rw [e] <;> decide
    have k0 : ∀ w : EdgeVert, (w = .v1 ∨ w = .vm) →
        (if w = .v0 then EdgeInTriVert.v0 else if w = .v1 then EdgeInTriVert.v1 else EdgeInTriVert.vm) ≠ EdgeInTriVert.v0 := by
      intro w hw
      rcases hw with e | e <;> rw [e] <;> decide
    rcases hF' with a | a
    · exact Or.inl (fun i => k1 (f i) (a i))
    · exact Or.inr (fun i => k0 (f i) (a i))

open OMA.S_mo_322890 in
theorem OMA.part3c : ¬ ∃ f : SSetHom (standardSimplex 2) (nerve edgeInTriComplex),
        (f.app 0 ⟨fun _ => ⟨0, Nat.zero_lt_succ 2⟩, fun _ _ _ => Nat.le_refl 0⟩).val ⟨0, Nat.zero_lt_succ 0⟩ = .v0 ∧
        (f.app 0 ⟨fun _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, fun _ _ _ => Nat.le_refl 1⟩).val ⟨0, Nat.zero_lt_succ 0⟩ = .v1 ∧
        (f.app 0 ⟨fun _ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩, fun _ _ _ => Nat.le_refl 2⟩).val ⟨0, Nat.zero_lt_succ 0⟩ = .v2 := by
  rintro ⟨f, h0, h1, _⟩
  have e0 : (f.app 2 (monoId 2)).val ⟨0, Nat.zero_lt_succ 2⟩ = EdgeInTriVert.v0 :=
    (congrArg (fun z => z.val ⟨0, Nat.zero_lt_succ 0⟩)
      (f.naturality (⟨fun _ => ⟨0, Nat.zero_lt_succ 2⟩, fun _ _ _ => Nat.le_refl 0⟩ : MonoMap 0 2) (monoId 2))).symm.trans h0
  have e1 : (f.app 2 (monoId 2)).val ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ = EdgeInTriVert.v1 :=
    (congrArg (fun z => z.val ⟨0, Nat.zero_lt_succ 0⟩)
      (f.naturality (⟨fun _ => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩, fun _ _ _ => Nat.le_refl 1⟩ : MonoMap 0 2) (monoId 2))).symm.trans h1
  have hF : (∀ i, (f.app 2 (monoId 2)).val i ≠ .v1) ∨ (∀ i, (f.app 2 (monoId 2)).val i ≠ .v0) :=
    (f.app 2 (monoId 2)).property.2
  rcases hF with a | a
  · exact a _ e1
  · exact a _ e0

open OMA.S_mo_322890 in
theorem OMA.part4a : ∃ p1 : CombSubdivMap edgeSubdivComplex (stdComplex 1),
        p1.onVert .v0 = ⟨0, Nat.zero_lt_succ 1⟩ ∧ p1.onVert .v1 = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ ∧
        ∀ σ, ((combSubdivNerve p1).app 0 σ).val ⟨0, Nat.zero_lt_succ 0⟩ = p1.onVert (σ.val ⟨0, Nat.zero_lt_succ 0⟩) := by
  refine ⟨{ onVert := fun (w : EdgeVert) => ⟨if w = .v0 then 0 else 1, ?_⟩
            mono := ?_
            preserves_face := fun _ _ => trivial }, rfl, rfl, fun _ => rfl⟩
  · split <;> omega
  · intro u v
    cases u <;> cases v <;> first | (intro _; exact Nat.le_of_ble_eq_true rfl) | (intro q; exact absurd q (by show ¬ ((_ : Nat) ≤ _); decide))

open OMA.S_mo_322890 in
theorem OMA.part4b : ∃ p2 : CombSubdivMap star2SubdivComplex (stdComplex 2),
        p2.onVert .v0 = ⟨0, Nat.zero_lt_succ 2⟩ ∧
        p2.onVert .v1 = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ∧
        p2.onVert .v2 = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ ∧
        ∀ σ, ((combSubdivNerve p2).app 0 σ).val ⟨0, Nat.zero_lt_succ 0⟩ = p2.onVert (σ.val ⟨0, Nat.zero_lt_succ 0⟩) := by
  refine ⟨{ onVert := fun (w : Star2Vert) => ⟨if w = .v0 then 0 else if w = .v1 then 1 else 2, ?_⟩
            mono := ?_
            preserves_face := fun _ _ => trivial }, rfl, rfl, rfl, fun _ => rfl⟩
  · repeat' split
    all_goals omega
  · intro u v
    cases u <;> cases v <;> first | (intro _; exact Nat.le_of_ble_eq_true rfl) | (intro q; exact absurd q (by show ¬ ((_ : Nat) ≤ _); decide))

open OMA.S_mo_322890 in
theorem OMA.part4c : ∃ pb : CombSubdivMap barycentricSd2Complex (stdComplex 2),
        pb.onVert .s0 = ⟨0, Nat.zero_lt_succ 2⟩ ∧
        pb.onVert .s1 = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ∧
        pb.onVert .s2 = ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩ ∧
        ∀ σ, ((combSubdivNerve pb).app 0 σ).val ⟨0, Nat.zero_lt_succ 0⟩ = pb.onVert (σ.val ⟨0, Nat.zero_lt_succ 0⟩) := by
  refine ⟨{ onVert := fun (w : Bary2Vert) => ⟨if w = .s0 then 0 else if w = .s1 ∨ w = .s01 then 1 else 2, ?_⟩
            mono := ?_
            preserves_face := fun _ _ => trivial }, rfl, rfl, rfl, fun _ => rfl⟩
  · repeat' split
    all_goals omega
  · intro u v
    cases u <;> cases v <;> first | (intro _; exact Nat.le_of_ble_eq_true rfl) | (intro q; exact False.elim q)

theorem OMA.solution : type_of% @OMA.S_mo_322890.main :=
  ⟨⟨fun _ _ _ _ => OMA.part1a, fun L => ⟨OMA.S_mo_322890.IsFiner.refl L⟩,
     fun _ _ _ ⟨a⟩ ⟨b⟩ => ⟨OMA.S_mo_322890.IsFiner.trans a b⟩, OMA.part1d⟩,
   ⟨OMA.part2a, OMA.part2b⟩,
   ⟨OMA.coneTri, OMA.part3b, OMA.part3c⟩,
   ⟨OMA.part4a, OMA.part4b, OMA.part4c, OMA.surj_iff⟩⟩
