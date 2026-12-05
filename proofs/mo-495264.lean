import OMAStatements.S_mo_495264

/-!
Proof of `OMA.S_mo_495264.main`:
1. When `n = 1 - 1 = 0`, `Cyc mem a 0` holds trivially for every `a`, so applying
   `Schema mem 0` to `φ y u := mem y u` forces `a = b` for all `a, b : A`.
2. When `∀ a, ∃ y, ¬ mem y a`, `Schema mem n` holds for all `n ≥ 1`, and `a, b` admit
   membership cycles of positive lengths `p` and `q`, repeating each cycle gives
   `Cyc mem a (p * q)` and `Cyc mem b (p * q)`. Applying `Schema mem (p * q)` to
   `φ y u := mem y u ∨ ¬ Cyc mem u (p * q)` yields `a = b`.
-/

namespace OMA.Proof_mo_495264

open OMA.S_mo_495264

private theorem cyc_zero {A : Type} (mem : A → A → Prop) (a : A) : Cyc mem a 0 :=
  ⟨fun _ => a, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

private theorem cyc_mul {A : Type} {mem : A → A → Prop} {a : A} {p : ℕ}
    (hp : 1 ≤ p) (hc : Cyc mem a p) (q : ℕ) : Cyc mem a (p * q) := by
  obtain ⟨x, hx0, hxp, hstep⟩ := hc
  refine ⟨fun i => x (i % p), ?_, ?_, ?_⟩
  · simp [hx0]
  · have hmod : (p * q) % p = 0 := Nat.mul_mod_right p q
    dsimp only
    rw [hmod, hx0]
  · intro i _
    have hlt : i % p < p := Nat.mod_lt i hp
    have h1 := hstep (i % p) hlt
    dsimp only
    by_cases hwrap : i % p + 1 = p
    · have hmod1 : (i + 1) % p = 0 := by
        by_cases hp1 : p = 1
        · subst hp1; simp [Nat.mod_one]
        · calc (i + 1) % p
              = (i % p + 1 % p) % p := Nat.add_mod i 1 p
            _ = (i % p + 1) % p := by rw [Nat.mod_eq_of_lt (by omega : 1 < p)]
            _ = p % p := by rw [hwrap]
            _ = 0 := Nat.mod_self p
      have h2 : x ((i + 1) % p) = x (i % p + 1) := by
        rw [hmod1, hx0, ← hxp]
        exact congrArg x hwrap.symm
      rw [h2]
      exact h1
    · have hlt1 : i % p + 1 < p := by omega
      have hmod1 : (i + 1) % p = i % p + 1 := by
        rw [Nat.add_mod]
        have : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
        rw [this, Nat.mod_eq_of_lt hlt1]
      rw [hmod1]
      exact h1

end OMA.Proof_mo_495264

theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  intro A mem
  refine ⟨?_, ?_⟩
  · intro h0 a b
    have hsch := h0 (fun y u => mem y u)
    exact hsch (fun c _ => OMA.Proof_mo_495264.cyc_zero mem c) a b
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  · intro hno hsch a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
    let n := p * q
    have hn : 1 ≤ n := Nat.mul_pos hp hq
    have han : OMA.S_mo_495264.Cyc mem a n := OMA.Proof_mo_495264.cyc_mul hp ha q
    have hbn : OMA.S_mo_495264.Cyc mem b n := by
      have : p * q = q * p := Nat.mul_comm p q
      simpa [n, this] using OMA.Proof_mo_495264.cyc_mul hq hb p
    let φ : A → A → Prop := fun y u => mem y u ∨ ¬ OMA.S_mo_495264.Cyc mem u n
    refine hsch n hn φ ?_ a b ?_ ?_
    · intro c hc
      obtain ⟨y, hy⟩ := hno c
      by_contra hnc
      exact hy ((hc y).mpr (Or.inr hnc))
    · intro y
      exact ⟨fun h => Or.inl h, fun h => h.resolve_right (fun hna => hna han)⟩
    · intro y
      exact ⟨fun h => Or.inl h, fun h => h.resolve_right (fun hnb => hnb hbn)⟩
