import OMAReductions.R_Erdos197_erdos_197_R1_H2_R1
import Mathlib

namespace OMA.Aux_Erdos197_erdos_197_R1_H2_R1_H1

/-- Enumerate one colour class in increasing order of rank. -/
lemma enum (c : ℕ → Bool) (r : ℕ → ℕ) (hr : Function.Injective r) (b : Bool)
    (hinf : ∀ N : ℕ, ∃ x ≥ N, c x = b) :
    ∃ u : ℕ → ℕ, (∀ i, c (u i) = b) ∧ (∀ i j, i < j → r (u i) < r (u j)) ∧
      (∀ x, c x = b → ∃ i, u i = x) := by
  classical
  let P : ℕ → Prop := fun m => ∃ x, c x = b ∧ r x = m
  have hPinf : (Set.ofPred P).Infinite := by
    have h1 : {x | c x = b}.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro a
      obtain ⟨x, hx, hcx⟩ := hinf (a + 1)
      exact ⟨x, hcx, by omega⟩
    have h2 : (r '' {x | c x = b}).Infinite := h1.image hr.injOn
    apply h2.mono
    rintro m ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  have hmem : ∀ i, P (Nat.nth P i) := fun i => Nat.nth_mem_of_infinite hPinf i
  have hinv : ∀ x, Function.invFun r (r x) = x := Function.leftInverse_invFun hr
  have key : ∀ i, c (Function.invFun r (Nat.nth P i)) = b ∧
      r (Function.invFun r (Nat.nth P i)) = Nat.nth P i := by
    intro i
    obtain ⟨x, hx, hrx⟩ := hmem i
    rw [← hrx, hinv]
    exact ⟨hx, rfl⟩
  refine ⟨fun i => Function.invFun r (Nat.nth P i), fun i => (key i).1, ?_, ?_⟩
  · intro i j hij
    show r (Function.invFun r (Nat.nth P i)) < r (Function.invFun r (Nat.nth P j))
    rw [(key i).2, (key j).2]
    exact Nat.nth_strictMono hPinf hij
  · intro x hx
    have hPx : P (r x) := ⟨x, hx, rfl⟩
    refine ⟨Nat.count P (r x), ?_⟩
    show Function.invFun r (Nat.nth P (Nat.count P (r x))) = x
    rw [Nat.nth_count hPx, hinv]

/-- A rank-increasing enumeration of a colour class has no three-term progression. -/
lemma noAP (c : ℕ → Bool) (r : ℕ → ℕ)
    (hrank : ∀ x d : ℕ, 1 ≤ d → c x = c (x + d) → c (x + d) = c (x + 2 * d) →
      ¬ (r x < r (x + d) ∧ r (x + d) < r (x + 2 * d)) ∧
      ¬ (r (x + 2 * d) < r (x + d) ∧ r (x + d) < r x))
    (b : Bool) (u : ℕ → ℕ) (hc : ∀ i, c (u i) = b)
    (hm : ∀ i j, i < j → r (u i) < r (u j)) :
    ∀ i j k : ℕ, i < j → j < k → u i + u k ≠ 2 * u j := by
  intro i j k hij hjk heq
  have h1 := hm i j hij
  have h2 := hm j k hjk
  have hne : u i ≠ u k := by
    intro h
    rw [h] at h1
    omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have e1 : u j = u i + (u j - u i) := by omega
    have e2 : u k = u i + 2 * (u j - u i) := by omega
    have h := (hrank (u i) (u j - u i) (by omega) (by rw [← e1, hc, hc])
      (by rw [← e1, ← e2, hc, hc])).1
    rw [← e1, ← e2] at h
    exact h ⟨h1, h2⟩
  · have e1 : u j = u k + (u j - u k) := by omega
    have e2 : u i = u k + 2 * (u j - u k) := by omega
    have h := (hrank (u k) (u j - u k) (by omega) (by rw [← e1, hc, hc])
      (by rw [← e1, ← e2, hc, hc])).2
    rw [← e1, ← e2] at h
    exact h ⟨h1, h2⟩

end OMA.Aux_Erdos197_erdos_197_R1_H2_R1_H1

open OMA.Aux_Erdos197_erdos_197_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos197_erdos_197_R1_H2_R1.H1 := by
  rintro ⟨c, r, -, hr, hinf, hrank⟩
  obtain ⟨u, huc, hum, hus⟩ := enum c r hr false (fun N => (hinf N).1)
  obtain ⟨v, hvc, hvm, hvs⟩ := enum c r hr true (fun N => (hinf N).2)
  have hinj : ∀ w : ℕ → ℕ, (∀ i j, i < j → r (w i) < r (w j)) → Function.Injective w := by
    intro w hw i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hw i j h
      rw [hij] at this
      omega
    · have := hw j i h
      rw [hij] at this
      omega
  refine ⟨u, v, hinj u hum, hinj v hvm, ?_, noAP c r hrank false u huc hum,
    noAP c r hrank true v hvc hvm⟩
  intro x
  constructor
  · rintro ⟨i, rfl⟩ ⟨j, hj⟩
    have h1 := huc i
    have h2 := hvc j
    rw [hj] at h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · intro hn
    apply hus
    cases hcx : c x with
    | false => rfl
    | true => exact absurd (hvs x hcx) hn
