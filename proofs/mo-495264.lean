import OMAStatements.S_mo_495264
import Mathlib

lemma OMA.cyc_mul {A : Type} (mem : A → A → Prop) (a : A) (p k : ℕ) (hp : 1 ≤ p)
    (h : OMA.S_mo_495264.Cyc mem a p) : OMA.S_mo_495264.Cyc mem a (p * k) := by
  obtain ⟨x, h0, hpa, hstep⟩ := h
  refine ⟨fun i => x (i % p), ?_, ?_, ?_⟩
  · show x (0 % p) = a
    rw [Nat.zero_mod]; exact h0
  · show x (p * k % p) = a
    rw [Nat.mul_mod_right]; exact h0
  · intro i _
    show mem (x (i % p)) (x ((i + 1) % p))
    have hr : i % p < p := Nat.mod_lt _ (by omega)
    have hs := hstep (i % p) hr
    have hdm := Nat.div_add_mod i p
    by_cases hlt : i % p + 1 < p
    · have e : (i + 1) % p = i % p + 1 := by
        have h1 : i + 1 = i % p + 1 + p * (i / p) := by omega
        rw [h1, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hlt
      rw [e]; exact hs
    · have e : (i + 1) % p = 0 := by
        have h1 : i + 1 = p * (i / p + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h1, Nat.mul_mod_right]
      have e2 : i % p + 1 = p := by omega
      rw [e2, hpa] at hs
      rw [e, h0]; exact hs

theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  intro A mem
  refine ⟨?_, ?_⟩
  · intro hS a b
    have h := hS mem
    unfold OMA.S_mo_495264.Schema at h
    refine h ?_ a b (fun y => Iff.rfl) (fun y => Iff.rfl)
    intro c _
    exact ⟨fun _ => c, rfl, rfl, fun i hi => absurd hi (by simp)⟩
  · intro _ hS a b ⟨p, hp, hca⟩ ⟨q, hq, hcb⟩
    classical
    have hA : OMA.S_mo_495264.Cyc mem a (p * q) := OMA.cyc_mul mem a p q hp hca
    have hB : OMA.S_mo_495264.Cyc mem b (p * q) := by
      rw [Nat.mul_comm]; exact OMA.cyc_mul mem b q p hq hcb
    have hn : 1 ≤ p * q := Nat.mul_pos hp hq
    have h := hS (p * q) hn
      (fun y c => ((c = a ∨ c = b) ∧ mem y c) ∨ ((c ≠ a ∧ c ≠ b) ∧ ¬ mem y c))
    unfold OMA.S_mo_495264.Schema at h
    refine h ?_ a b ?_ ?_
    · intro c hc
      have hab : c = a ∨ c = b := by
        by_contra hne
        have hne' : c ≠ a ∧ c ≠ b := ⟨fun e => hne (Or.inl e), fun e => hne (Or.inr e)⟩
        have hcc := hc c
        by_cases hm : mem c c
        · rcases hcc.mp hm with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hne h1
          · exact h2 hm
        · exact hm (hcc.mpr (Or.inr ⟨hne', hm⟩))
      rcases hab with hab | hab
      · rw [hab]; exact hA
      · rw [hab]; exact hB
    · exact fun y => ⟨fun h => Or.inl ⟨Or.inl rfl, h⟩, fun h => by
        rcases h with ⟨_, h⟩ | ⟨⟨h1, _⟩, _⟩
        · exact h
        · exact absurd rfl h1⟩
    · exact fun y => ⟨fun h => Or.inl ⟨Or.inr rfl, h⟩, fun h => by
        rcases h with ⟨_, h⟩ | ⟨⟨_, h2⟩, _⟩
        · exact h
        · exact absurd rfl h2⟩
