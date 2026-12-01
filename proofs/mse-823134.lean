import OMAStatements.S_mse_823134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_823134.main := by
  intro B
  induction B with
  | zero =>
    intro h
    obtain ⟨p,q,_,hp,hq,_⟩ := h 3
    omega
  | succ B ih =>
    intro h
    by_cases hh : ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q-p ≤ B ∧ p.Prime ∧ q.Prime
    · obtain ⟨d,hd,hle,he,hrest⟩ := ih hh
      exact ⟨d,hd,Nat.le.step hle,he,hrest⟩
    push_neg at hh
    obtain ⟨M,hm⟩ := hh
    have pairs (N : ℕ) : ∃ p : ℕ, max N 3 ≤ p ∧ p.Prime ∧ (p+B.succ).Prime := by
      obtain ⟨p,q,hl,hpq,hb,hp,hq⟩ := h (max M (max N 3))
      have heq : p+B.succ = q := by
        by_contra hn
        have hb' : q-p ≤ B := by omega
        exact hm p q (by omega) hpq hb' hp hq
      exact ⟨p,by omega,hp,heq ▸ hq⟩
    obtain ⟨p,hl,hp,hq⟩ := pairs 3
    have ho := hp.odd_of_ne_two (by omega)
    have ho' := hq.odd_of_ne_two (by omega)
    obtain ⟨a,ha⟩ := ho
    obtain ⟨b,hb⟩ := ho'
    refine ⟨B.succ,by omega,le_rfl,⟨b-a,by omega⟩,?_⟩
    intro N
    obtain ⟨r,hr,hrp,hrq⟩ := pairs N
    exact ⟨r,by omega,hrp,hrq⟩