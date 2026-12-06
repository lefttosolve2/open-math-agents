import OMAStatements.S_mo_77553
import Mathlib

open CategoryTheory OMA.S_mo_77553

theorem OMA.solution : type_of% @OMA.S_mo_77553.main := by
  intro X
  refine ⟨fun F => ⟨fun ⟨a, b, c⟩ => ⟨a, fun p q h => b (homOfLE h), fun p q hp hq => (c hp hq).imp fun r ⟨hr, ⟨e⟩, ⟨f⟩⟩ => ⟨hr, leOfHom e, leOfHom f⟩⟩, fun ⟨a, b, c⟩ => ⟨a, fun p q f => b (leOfHom f), fun p q hp hq => (c hp hq).imp fun r ⟨hr, e, f⟩ => ⟨hr, ⟨homOfLE e⟩, ⟨homOfLE f⟩⟩⟩⟩, fun D => ⟨fun h p => (h p).imp fun q ⟨hq, ⟨e⟩⟩ => ⟨hq, leOfHom e⟩, fun h p => (h p).imp fun q ⟨hq, e⟩ => ⟨hq, ⟨homOfLE e⟩⟩⟩, fun D hD p => ?_⟩
  choose g hg hle using fun n q => hD n q
  let c : ℕ → Condition X := fun n => Nat.rec p (fun i q => g i q) n
  have anti : Antitone c := antitone_nat_of_succ_le fun n => leOfHom (hle n (c n)).some
  refine ⟨{q | ∃ n, c n ≤ q}, ⟨0, le_rfl⟩, ⟨⟨p, 0, le_rfl⟩, fun a b f ⟨n, h⟩ => ⟨n, h.trans (leOfHom f)⟩, fun a b ⟨i, hi⟩ ⟨j, hj⟩ => ⟨c (max i j), ⟨_, le_rfl⟩, ⟨homOfLE ((anti (le_max_left i j)).trans hi)⟩, ⟨homOfLE ((anti (le_max_right i j)).trans hj)⟩⟩⟩, ?_⟩
  rintro E ⟨n, rfl⟩
  exact ⟨c (n+1), ⟨n+1, le_rfl⟩, hg n (c n)⟩
