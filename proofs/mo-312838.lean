import OMAStatements.S_mo_312838
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312838.main := by
  classical
  intro B _ _ h
  let P := {x : B // x ≠ ⊥}
  let step (x : P) : P := ⟨(h x.1 x.2).choose, (h x.1 x.2).choose_spec.1.ne'⟩
  let f : ℕ → P := fun n => Nat.rec ⟨⊤, top_ne_bot⟩ (fun _ x => step x) n
  let b (n : ℕ) : B := (f n).1
  have hb (n : ℕ) : b (n+1) < b n := (h (f n).1 (f n).2).choose_spec.2
  let d := ⨅ n, b n
  have hd (n : ℕ) : d ≤ b n := iInf_le b n
  let a (n : ℕ) := b n ⊓ dᶜ
  have ha : StrictAnti a := by
    apply strictAnti_nat_of_succ_lt
    intro n
    apply lt_of_le_of_ne (inf_le_inf_right _ (hb n).le)
    intro he
    have he' : a (n+1) ⊔ d = a n ⊔ d := congrArg (fun x : B => x ⊔ d) he
    have restore (k : ℕ) : a k ⊔ d = b k := by
      dsimp [a]
      rw [sup_inf_right]
      simp [sup_eq_left.mpr (hd k)]
    exact (hb n).ne (by rw [← restore (n+1), ← restore n, he'])
  have hane (n : ℕ) : a n ≠ ⊥ := by
    exact (bot_le.trans_lt (ha (Nat.lt_succ_self n))).ne'
  refine ⟨a, ha, hane, ?_⟩
  intro c hc
  have hcd : c ≤ d := le_iInf fun n => (hc n).trans inf_le_left
  have hcc : c ≤ dᶜ := (hc 0).trans inf_le_right
  exact bot_unique (by simpa using le_inf hcd hcc)
