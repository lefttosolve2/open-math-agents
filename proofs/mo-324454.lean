import OMAStatements.S_mo_324454
import Mathlib

-- Part 1 by induction with left distributivity. Part 2: under associativity, u * v = one forces v = one,
-- so a sequence t (n+2) = t (n+1) * t n started at a non-identity pair never reaches one.
theorem OMA.solution : type_of% @OMA.S_mo_324454.main := by
  intro X op one hLD h1l h1r
  constructor
  · intro x p hp0 hps n
    induction n with
    | zero => rw [hps 0, hp0]
    | succ n ih => rw [hps (n + 1), ih, hLD, ← hps n, ← ih]
  · intro H ⟨a, b, hab⟩ hassoc
    have key : ∀ u v : X, op u v = one → v = one := by
      intro u v huv
      calc v = op one v := (h1l v).symm
        _ = op (op u v) v := by rw [huv]
        _ = op u (op v v) := hassoc u v v
        _ = op (op u v) (op u v) := hLD u v v
        _ = one := by rw [huv, h1l]
    obtain ⟨c, hc⟩ : ∃ c : X, c ≠ one := by
      by_cases ha : a = one
      · exact ⟨b, fun hb => hab (ha.trans hb.symm)⟩
      · exact ⟨a, ha⟩
    -- the sequence t 0 = c, t 1 = c, t (n+2) = t (n+1) * t n
    let t : ℕ → X := fun n => Nat.rec (motive := fun _ => X × X) (c, c)
      (fun _ q => (q.2, op q.2 q.1)) n |>.1
    have ht2 : ∀ n, t (n + 2) = op (t (n + 1)) (t n) := fun n => rfl
    obtain ⟨n, hn⟩ := H c c t rfl rfl ht2
    have hdesc : ∀ m, t m = one → False := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        match m, ih, hm with
        | 0, _, hm => exact hc hm
        | 1, _, hm => exact hc hm
        | k + 2, ih, hm =>
          rw [ht2 k] at hm
          exact ih k (by omega) (key _ _ hm)
    exact hdesc n hn
