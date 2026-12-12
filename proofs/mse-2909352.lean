import OMAStatements.S_mse_2909352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2909352.main := by
  intro a b hab hsub hlim
  have hmono : ∀ n, a n ≤ a (n + 1) ∧ b (n + 1) ≤ b n := fun n =>
    (Set.Icc_subset_Icc_iff (hab (n + 1)).le).mp (hsub n)
  have ham : Monotone a := monotone_nat_of_le_succ (fun n => (hmono n).1)
  have hbm : Antitone b := antitone_nat_of_succ_le (fun n => (hmono n).2)
  have hle : ∀ m n, a m ≤ b n := by
    intro m n
    calc a m ≤ a (max m n) := ham (le_max_left m n)
      _ ≤ b (max m n) := (hab _).le
      _ ≤ b n := hbm (le_max_right m n)
  have hbdd : BddAbove (Set.range a) := ⟨b 0, by rintro _ ⟨m, rfl⟩; exact hle m 0⟩
  have key : ∀ p q : ℝ, (∀ n, p ∈ Set.Icc (a n) (b n)) → (∀ n, q ∈ Set.Icc (a n) (b n)) → p ≤ q := by
    intro p q hp hq
    by_contra hcon
    push_neg at hcon
    obtain ⟨n, hn⟩ := (Filter.Tendsto.eventually_lt_const (sub_pos.mpr hcon) hlim).exists
    have hn' : b n - a n < p - q := hn
    obtain ⟨h1, h2⟩ := hp n
    obtain ⟨h3, h4⟩ := hq n
    linarith
  have hp0 : ∀ n, (⨆ m, a m) ∈ Set.Icc (a n) (b n) := fun n =>
    ⟨le_ciSup hbdd n, ciSup_le (fun m => hle m n)⟩
  exact ⟨⨆ m, a m, hp0, fun q hq => le_antisymm (key _ _ hq hp0) (key _ _ hp0 hq)⟩
