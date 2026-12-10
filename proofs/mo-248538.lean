import OMAStatements.S_mo_248538
import Mathlib

-- Problem: mo-248538
-- Upstream: https://mathoverflow.net/questions/248538
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_248538.main := by
  open OMA.S_mo_248538 in
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p; exact ⟨le_refl _, fun _ => le_refl _, fun _ _ => rfl⟩
  · rintro p q r ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    refine ⟨le_trans h1 g1, fun k => le_trans (h2 k) (g2 k), fun k hk => ?_⟩
    rw [g3 k (lt_of_lt_of_le hk h1), h3 k hk]
  · rintro ⟨m, f⟩ ⟨m', f'⟩ ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    simp only at *
    have : m = m' := le_antisymm h1 g1
    subst this
    have : f = f' := funext fun k => le_antisymm (h2 k) (g2 k)
    subst this
    rfl
  · intro p q
    constructor
    · rintro ⟨r, ⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩⟩
      rcases le_total p.1 q.1 with hpq | hpq
      · left
        refine ⟨hpq, fun k hk => ?_, fun k _ hk2 => ?_⟩
        · rw [← h3 k hk, g3 k (lt_of_lt_of_le hk hpq)]
        · rw [← g3 k hk2]; exact h2 k
      · right
        refine ⟨hpq, fun k hk => ?_, fun k _ hk2 => ?_⟩
        · rw [← g3 k hk, h3 k (lt_of_lt_of_le hk hpq)]
        · rw [← h3 k hk2]; exact g2 k
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · refine ⟨(q.1, fun k => if k < q.1 then q.2 k else max (p.2 k) (q.2 k)), ⟨h1, fun k => ?_, fun k hk => ?_⟩, ⟨le_refl _, fun k => ?_, fun k hk => ?_⟩⟩
        · simp only
          split_ifs with hk
          · by_cases hk' : k < p.1
            · rw [h2 k hk']
            · exact h3 k (not_lt.mp hk') hk
          · exact le_max_left _ _
        · simp only [if_pos (lt_of_lt_of_le hk h1)]; exact (h2 k hk).symm
        · simp only
          split_ifs
          · exact le_refl _
          · exact le_max_right _ _
        · simp only [if_pos hk]
      · refine ⟨(p.1, fun k => if k < p.1 then p.2 k else max (q.2 k) (p.2 k)), ⟨le_refl _, fun k => ?_, fun k hk => ?_⟩, ⟨h1, fun k => ?_, fun k hk => ?_⟩⟩
        · simp only
          split_ifs
          · exact le_refl _
          · exact le_max_right _ _
        · simp only [if_pos hk]
        · simp only
          split_ifs with hk
          · by_cases hk' : k < q.1
            · rw [h2 k hk']
            · exact h3 k (not_lt.mp hk') hk
          · exact le_max_left _ _
        · simp only [if_pos (lt_of_lt_of_le hk h1)]; exact (h2 k hk).symm
  · intro p q h1 h2
    refine ⟨(p.1, fun k => max (p.2 k) (q.2 k)), ⟨le_refl _, fun k => le_max_left _ _, fun k hk => ?_⟩, ⟨le_of_eq h1.symm, fun k => le_max_right _ _, fun k hk => ?_⟩⟩
    · simp only; rw [h2 k hk, max_self]
    · simp only; rw [h2 k (h1 ▸ hk), max_self]
  · intro a
    refine ⟨⟨fun k hk => absurd hk (Nat.not_lt_zero _), fun k => Nat.zero_le _⟩, ?_, ?_⟩
    · rintro p q ⟨h1, h2, h3⟩ ⟨g1, g2⟩
      refine ⟨fun k hk => ?_, fun k => le_trans (h2 k) (g2 k)⟩
      rw [g1 k (lt_of_lt_of_le hk h1), h3 k hk]
    · rintro p q ⟨h1, h2⟩ ⟨g1, g2⟩
      refine ⟨(max p.1 q.1, a), ⟨le_max_left _ _, h2, fun k hk => h1 k hk⟩, ⟨le_max_right _ _, g2, fun k hk => g1 k hk⟩, fun k _ => rfl, fun k => le_refl _⟩
  · intro h p
    refine ⟨(p.1, fun k => if k < p.1 then p.2 k else max (p.2 k) (h k)), ⟨le_refl _, fun k => ?_, fun k hk => ?_⟩, fun k hk => ?_⟩
    · simp only; split_ifs
      · exact le_refl _
      · exact le_max_left _ _
    · simp only [if_pos hk]
    · simp only [if_neg (not_lt.mpr hk)]; exact le_max_right _ _
  · rintro a h ⟨p, ⟨_, h2⟩, h3⟩
    exact ⟨p.1, fun k hk => le_trans (h3 k hk) (h2 k)⟩
  · intro a
    refine ⟨fun p q => ?_, fun b p => ?_, fun E hE p => ?_, fun b E ⟨p, hp, hE⟩ => ⟨domShift a p, ?_, hE⟩⟩
    · simp only [domLe, domShift]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, fun k => Nat.add_le_add_left (h2 k) _, fun k hk => by rw [h3 k hk]⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, fun k => Nat.le_of_add_le_add_left (h2 k), fun k hk => Nat.add_left_cancel (h3 k hk)⟩
    · simp only [domFilter, domShift]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun k hk => by rw [h1 k hk], fun k => Nat.add_le_add_left (h2 k) _⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun k hk => Nat.add_left_cancel (h1 k hk), fun k => Nat.le_of_add_le_add_left (h2 k)⟩
    · obtain ⟨q, ⟨h1, h2, h3⟩, hq⟩ := hE (domShift a p)
      refine ⟨(q.1, fun k => q.2 k - a k), ⟨h1, fun k => ?_, fun k hk => ?_⟩, ?_⟩
      · have := h2 k; simp only [domShift] at this ⊢; omega
      · have := h3 k hk; simp only [domShift] at this ⊢; omega
      · have hq' : domShift a (q.1, fun k => q.2 k - a k) = q := by
          simp only [domShift]
          ext k
          · rfl
          · have := h2 k; simp only [domShift] at this; simp only; omega
        show E (domShift a _)
        rw [hq']; exact hq
    · exact ((show ∀ p, domFilter b p ↔ domFilter (fun k => a k + b k) (domShift a p) from fun p => by
        simp only [domFilter, domShift]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun k hk => by rw [h1 k hk], fun k => Nat.add_le_add_left (h2 k) _⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun k hk => Nat.add_left_cancel (h1 k hk), fun k => Nat.le_of_add_le_add_left (h2 k)⟩) p).mp hp
  · rintro N c ⟨p1, p2⟩
    let k := max N (max p1.1 p2.1)
    have hk1 : p1.1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    have hk2 : p2.1 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have hkN : N ≤ k := le_max_left _ _
    refine ⟨((k + 1, Function.update p1.2 k (p1.2 k + p2.2 k + c)), (k + 1, Function.update p2.2 k (p1.2 k + p2.2 k))), ⟨⟨by simp only; omega, fun j => ?_, fun j hj => ?_⟩, ⟨by simp only; omega, fun j => ?_, fun j hj => ?_⟩⟩, ⟨k, hkN, by simp only; omega, by simp only; omega, ?_⟩⟩
    · simp only; by_cases hj : j = k
      · subst hj; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hj]; exact le_refl _
    · simp only at hj ⊢; rw [Function.update_of_ne (by omega)]
    · simp only; by_cases hj : j = k
      · subst hj; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hj]; exact le_refl _
    · simp only at hj ⊢; rw [Function.update_of_ne (by omega)]
    · simp only [Function.update_self]
  · rintro N ⟨p1, p2⟩
    let k := max N (max p1.1 p2.1)
    have hk1 : p1.1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    have hk2 : p2.1 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have hkN : N ≤ k := le_max_left _ _
    refine ⟨((k + 1, p1.2), (k + 1, Function.update p2.2 k (p1.2 k + p2.2 k))), ⟨⟨by simp only; omega, fun j => le_refl _, fun j hj => rfl⟩, ⟨by simp only; omega, fun j => ?_, fun j hj => ?_⟩⟩, ⟨k, hkN, by simp only; omega, by simp only; omega, ?_⟩⟩
    · simp only; by_cases hj : j = k
      · subst hj; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hj]; exact le_refl _
    · simp only at hj ⊢; rw [Function.update_of_ne (by omega)]
    · simp only [Function.update_self]; omega
  · intro a b h
    have key : ∀ N, ∃ k, N ≤ k ∧ a k = 0 := by
      intro N
      obtain ⟨⟨p1, p2⟩, ⟨f1, _⟩, ⟨f2, _⟩, k, hNk, hk1, hk2, hle⟩ := h N
      refine ⟨k, hNk, ?_⟩
      have e1 := f1 k hk1
      have e2 := f2 k hk2
      simp only at e1 e2 hle
      omega
    refine ⟨key, ?_⟩
    rintro ⟨p, ⟨_, hp2⟩, hd⟩
    obtain ⟨k, hk, hak⟩ := key p.1
    have := le_trans (hd k hk) (hp2 k)
    simp only at this
    omega
  · intro a b h N c
    obtain ⟨⟨p1, p2⟩, ⟨f1, _⟩, ⟨f2, _⟩, k, hNk, hk1, hk2, heq⟩ := h N c
    refine ⟨k, hNk, ?_⟩
    have e1 := f1 k hk1
    have e2 := f2 k hk2
    simp only at e1 e2 heq
    omega
  · intro P le hrefl _ F G hFG hdir
    have hG : ∀ x, G x → quotientPred le F x := fun x hx q hq => by
      obtain ⟨z, h1, h2, _⟩ := hdir x q hx (hFG q hq)
      exact ⟨z, h1, h2⟩
    refine ⟨hG, fun E hE => ?_⟩
    have hd : ∀ p, ∃ q, le p q ∧ (E q ∨ ¬ quotientPred le F q) := by
      intro p
      by_cases hp : quotientPred le F p
      · obtain ⟨q, _, h1, h2⟩ := hE p hp
        exact ⟨q, h1, Or.inl h2⟩
      · exact ⟨p, hrefl p, Or.inr hp⟩
    refine ⟨hd, fun hgen => ?_⟩
    obtain ⟨p, hp, hp'⟩ := hgen _ hd
    rcases hp' with h | h
    · exact ⟨p, hp, h⟩
    · exact absurd (hG p hp) h
