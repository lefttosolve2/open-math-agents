-- Upstream: statements/mo-248538.lean (declaration OMA.S_mo_248538.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_248538
import Mathlib.Logic.Equiv.Defs
import Mathlib

namespace OMA.S_mo_248538

theorem le_refl' (p : DomCond) : domLe p p := ⟨le_refl _, fun _ => le_refl _, fun _ _ => rfl⟩

theorem le_trans' (p q r : DomCond) (h1 : domLe p q) (h2 : domLe q r) : domLe p r := by
  refine ⟨le_trans h1.1 h2.1, fun k => le_trans (h1.2.1 k) (h2.2.1 k), fun k hk => ?_⟩
  rw [h2.2.2 k (lt_of_lt_of_le hk h1.1), h1.2.2 k hk]

theorem le_antisymm' (p q : DomCond) (h1 : domLe p q) (h2 : domLe q p) : p = q := by
  obtain ⟨a, f⟩ := p
  obtain ⟨b, g⟩ := q
  have e1 : a = b := le_antisymm h1.1 h2.1
  have e2 : f = g := funext fun k => le_antisymm (h1.2.1 k) (h2.2.1 k)
  rw [e1, e2]

theorem compat_of (p q : DomCond) (h1 : p.1 ≤ q.1) (h2 : ∀ k, k < p.1 → p.2 k = q.2 k)
    (h3 : ∀ k, p.1 ≤ k → k < q.1 → p.2 k ≤ q.2 k) : domCompat p q := by
  refine ⟨(q.1, fun k => if k < q.1 then q.2 k else max (p.2 k) (q.2 k)), ?_, ?_⟩
  · refine ⟨h1, fun k => ?_, fun k hk => ?_⟩
    · dsimp only
      split_ifs with h
      · by_cases hk : k < p.1
        · rw [h2 k hk]
        · exact h3 k (by omega) h
      · exact le_max_left _ _
    · dsimp only
      rw [if_pos (lt_of_lt_of_le hk h1), h2 k hk]
  · refine ⟨le_refl _, fun k => ?_, fun k hk => ?_⟩
    · dsimp only
      split_ifs
      · exact le_refl _
      · exact le_max_right _ _
    · dsimp only
      rw [if_pos hk]

theorem compat_iff (p q : DomCond) : domCompat p q ↔
       (p.1 ≤ q.1 ∧ (∀ k, k < p.1 → p.2 k = q.2 k) ∧
         (∀ k, p.1 ≤ k → k < q.1 → p.2 k ≤ q.2 k)) ∨
       (q.1 ≤ p.1 ∧ (∀ k, k < q.1 → q.2 k = p.2 k) ∧
         (∀ k, q.1 ≤ k → k < p.1 → q.2 k ≤ p.2 k)) := by
  constructor
  · rintro ⟨r, hp, hq⟩
    rcases le_total p.1 q.1 with h | h
    · left
      refine ⟨h, fun k hk => ?_, fun k _ hk2 => ?_⟩
      · rw [← hp.2.2 k hk, ← hq.2.2 k (lt_of_lt_of_le hk h)]
      · rw [← hq.2.2 k hk2]; exact hp.2.1 k
    · right
      refine ⟨h, fun k hk => ?_, fun k _ hk2 => ?_⟩
      · rw [← hq.2.2 k hk, ← hp.2.2 k (lt_of_lt_of_le hk h)]
      · rw [← hp.2.2 k hk2]; exact hq.2.1 k
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact compat_of p q h1 h2 h3
    · obtain ⟨r, a, b⟩ := compat_of q p h1 h2 h3
      exact ⟨r, b, a⟩

theorem part1 : (∀ p : DomCond, domLe p p) ∧
     (∀ p q r : DomCond, domLe p q → domLe q r → domLe p r) ∧
     (∀ p q : DomCond, domLe p q → domLe q p → p = q) ∧
     (∀ p q : DomCond, domCompat p q ↔
       (p.1 ≤ q.1 ∧ (∀ k, k < p.1 → p.2 k = q.2 k) ∧
         (∀ k, p.1 ≤ k → k < q.1 → p.2 k ≤ q.2 k)) ∨
       (q.1 ≤ p.1 ∧ (∀ k, k < q.1 → q.2 k = p.2 k) ∧
         (∀ k, q.1 ≤ k → k < p.1 → q.2 k ≤ p.2 k))) ∧
     (∀ p q : DomCond, p.1 = q.1 → (∀ k, k < p.1 → p.2 k = q.2 k) → domCompat p q) := by
  refine ⟨le_refl', le_trans', le_antisymm', compat_iff, fun p q h1 h2 => ?_⟩
  refine ⟨(p.1, fun k => max (p.2 k) (q.2 k)), ⟨le_refl _, fun k => le_max_left _ _, fun k hk => ?_⟩,
    ⟨le_of_eq h1.symm, fun k => le_max_right _ _, fun k hk => ?_⟩⟩
  · dsimp only; rw [h2 k hk, max_self]
  · dsimp only; rw [← h1] at hk; rw [h2 k hk, max_self]

theorem part2 : (∀ a : Nat → Nat,
       domFilter a (0, fun _ => 0) ∧
       (∀ p q : DomCond, domLe p q → domFilter a q → domFilter a p) ∧
       (∀ p q : DomCond, domFilter a p → domFilter a q →
         ∃ r : DomCond, domLe p r ∧ domLe q r ∧ domFilter a r)) ∧
     (∀ h : Nat → Nat, domDense (domDomSet h)) ∧
     (∀ a h : Nat → Nat, (∃ p : DomCond, domFilter a p ∧ domDomSet h p) →
       ∃ m : Nat, ∀ k : Nat, m ≤ k → h k ≤ a k) := by
  refine ⟨fun a => ⟨⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun k => Nat.zero_le _⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro p q hpq hq
    refine ⟨fun k hk => ?_, fun k => le_trans (hpq.2.1 k) (hq.2 k)⟩
    rw [hq.1 k (lt_of_lt_of_le hk hpq.1), hpq.2.2 k hk]
  · intro p q hp hq
    refine ⟨(max p.1 q.1, a), ⟨le_max_left _ _, hp.2, fun k hk => (hp.1 k hk)⟩,
      ⟨le_max_right _ _, hq.2, fun k hk => (hq.1 k hk)⟩, fun k _ => rfl, fun k => le_refl _⟩
  · intro h p
    refine ⟨(p.1, fun k => if k < p.1 then p.2 k else p.2 k + h k), ⟨le_refl _, fun k => ?_, fun k hk => ?_⟩, ?_⟩
    · dsimp only; split_ifs <;> omega
    · dsimp only; rw [if_pos hk]
    · intro k hk
      dsimp only at hk ⊢
      rw [if_neg (by omega)]; omega
  · rintro a h ⟨p, hp, hh⟩
    exact ⟨p.1, fun k hk => le_trans (hh k hk) (hp.2 k)⟩

theorem shift_le (a : Nat → Nat) (p q : DomCond) : domLe p q ↔ domLe (domShift a p) (domShift a q) := by
  unfold domLe domShift
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun k => by have := h2 k; omega, fun k hk => by rw [h3 k hk]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun k => by have := h2 k; omega, fun k hk => by have := h3 k hk; omega⟩

theorem shift_filter (a b : Nat → Nat) (p : DomCond) :
    domFilter b p ↔ domFilter (fun k => a k + b k) (domShift a p) := by
  unfold domFilter domShift
  dsimp only
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => by rw [h1 k hk], fun k => by have := h2 k; omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k hk => by have := h1 k hk; omega, fun k => by have := h2 k; omega⟩

theorem part3 : ∀ a : Nat → Nat,
      (∀ p q : DomCond, domLe p q ↔ domLe (domShift a p) (domShift a q)) ∧
      (∀ b : Nat → Nat, ∀ p : DomCond,
        domFilter b p ↔ domFilter (fun k => a k + b k) (domShift a p)) ∧
      (∀ E : DomCond → Prop, domDense E → domDense (fun p => E (domShift a p))) ∧
      (∀ b : Nat → Nat, ∀ E : DomCond → Prop,
        (∃ p : DomCond, domFilter b p ∧ E (domShift a p)) →
        ∃ q : DomCond, domFilter (fun k => a k + b k) q ∧ E q) := by
  intro a
  refine ⟨shift_le a, shift_filter a, fun E hE p => ?_, fun b E ⟨p, hp, he⟩ =>
    ⟨domShift a p, (shift_filter a b p).mp hp, he⟩⟩
  obtain ⟨q', hq', hE'⟩ := hE (domShift a p)
  have hs : domShift a (q'.1, fun k => q'.2 k - a k) = q' := by
    obtain ⟨m, g⟩ := q'
    unfold domShift
    dsimp only
    congr 1
    funext k
    have := hq'.2.1 k
    unfold domShift at this
    dsimp only at this
    omega
  refine ⟨(q'.1, fun k => q'.2 k - a k), ?_, ?_⟩
  · rw [shift_le a, hs]; exact hq'
  · dsimp only; rw [hs]; exact hE'

theorem part4 : (∀ N c : Nat, prodDomDense (prodDiffHit N c)) ∧
     (∀ N : Nat, prodDomDense (prodLeHit N)) ∧
     (∀ a b : Nat → Nat,
       (∀ N : Nat, ∃ p : DomCond × DomCond,
         domFilter (fun k => a k + b k) p.1 ∧ domFilter b p.2 ∧ prodLeHit N p) →
       (∀ N : Nat, ∃ k : Nat, N ≤ k ∧ a k = 0) ∧
       ¬ (∃ p : DomCond, domFilter a p ∧ domDomSet (fun _ => 1) p)) ∧
     (∀ a b : Nat → Nat,
       (∀ N c : Nat, ∃ p : DomCond × DomCond,
         domFilter (fun k => a k + b k) p.1 ∧ domFilter b p.2 ∧ prodDiffHit N c p) →
       ∀ N c : Nat, ∃ k : Nat, N ≤ k ∧ a k = c) := by
  have ext : ∀ (p : DomCond) (k v : Nat), p.1 ≤ k → p.2 k ≤ v →
      domLe p (k + 1, Function.update p.2 k v) := by
    intro p k v hk hv
    refine ⟨by omega, fun j => ?_, fun j hj => ?_⟩
    · by_cases e : j = k
      · subst e; simp [hv]
      · simp [Function.update_of_ne e]
    · have e : j ≠ k := by omega
      simp [Function.update_of_ne e]
  have hit : ∀ a b : Nat → Nat, ∀ N : Nat, (∃ p : DomCond × DomCond,
         domFilter (fun k => a k + b k) p.1 ∧ domFilter b p.2 ∧ prodLeHit N p) →
       ∃ k : Nat, N ≤ k ∧ a k = 0 := by
    rintro a b N ⟨p, h1, h2, k, hN, hk1, hk2, hle⟩
    have e1 : a k + b k = p.1.2 k := h1.1 k hk1
    have e2 : b k = p.2.2 k := h2.1 k hk2
    exact ⟨k, hN, by omega⟩
  refine ⟨fun N c p => ?_, fun N p => ?_, fun a b h => ⟨fun N => hit a b N (h N), ?_⟩, ?_⟩
  · let k := max N (max p.1.1 p.2.1)
    refine ⟨((k + 1, Function.update p.1.2 k (p.1.2 k + p.2.2 k + c)),
      (k + 1, Function.update p.2.2 k (p.1.2 k + p.2.2 k))),
      ⟨ext _ _ _ (by omega) (by omega), ext _ _ _ (by omega) (by omega)⟩, k, by omega, by dsimp only; omega,
      by dsimp only; omega, by simp⟩
  · let k := max N (max p.1.1 p.2.1)
    refine ⟨((k + 1, Function.update p.1.2 k (p.1.2 k)),
      (k + 1, Function.update p.2.2 k (p.1.2 k + p.2.2 k))),
      ⟨ext _ _ _ (by omega) (by omega), ext _ _ _ (by omega) (by omega)⟩, k, by omega, by dsimp only; omega,
      by dsimp only; omega, by simp⟩
  · rintro ⟨p, hp, hd⟩
    obtain ⟨k, hk, ha⟩ := hit a b p.1 (h p.1)
    have : 1 ≤ a k := le_trans (hd k hk) (hp.2 k)
    omega
  · rintro a b h N c
    obtain ⟨p, h1, h2, k, hN, hk1, hk2, heq⟩ := h N c
    have e1 : a k + b k = p.1.2 k := h1.1 k hk1
    have e2 : b k = p.2.2 k := h2.1 k hk2
    exact ⟨k, hN, by omega⟩

theorem part5 : ∀ (P : Type) (le : P → P → Prop),
      (∀ x : P, le x x) →
      (∀ x y z : P, le x y → le y z → le x z) →
      ∀ (F G : P → Prop),
        (∀ x : P, F x → G x) →
        (∀ x y : P, G x → G y → ∃ z : P, le x z ∧ le y z ∧ G z) →
        (∀ x : P, G x → quotientPred le F x) ∧
        (∀ E : P → Prop,
          (∀ p : P, quotientPred le F p → ∃ q : P, quotientPred le F q ∧ le p q ∧ E q) →
          (∀ p : P, ∃ q : P, le p q ∧ (E q ∨ ¬ quotientPred le F q)) ∧
          ((∀ D : P → Prop, (∀ p : P, ∃ q : P, le p q ∧ D q) → ∃ p : P, G p ∧ D p) →
            ∃ p : P, G p ∧ E p)) := by
  intro P le hr _ F G hFG hdir
  have h1 : ∀ x : P, G x → quotientPred le F x := by
    intro x hx q hq
    obtain ⟨z, a, b, _⟩ := hdir x q hx (hFG q hq)
    exact ⟨z, a, b⟩
  refine ⟨h1, fun E hE => ?_⟩
  have d : ∀ p : P, ∃ q : P, le p q ∧ (E q ∨ ¬ quotientPred le F q) := by
    intro p
    by_cases hp : quotientPred le F p
    · obtain ⟨q, _, a, b⟩ := hE p hp
      exact ⟨q, a, Or.inl b⟩
    · exact ⟨p, hr p, Or.inr hp⟩
  refine ⟨d, fun hG => ?_⟩
  obtain ⟨p, hp, hd⟩ := hG _ d
  rcases hd with e | e
  · exact ⟨p, hp, e⟩
  · exact absurd (h1 p hp) e

end OMA.S_mo_248538

open OMA.S_mo_248538 in
theorem OMA.solution : type_of% @OMA.S_mo_248538.main :=
  ⟨part1, part2, part3, part4, part5⟩
