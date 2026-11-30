import OMAStatements.S_arxiv_2409_04735

open MulAction

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_04735.main := by
  intro G X _ _ _ _ s n h
  have hle : stabilizer G (s + n) ≤ stabilizer G s := fun g hg => (h g hg).1
  have hsub : (stabilizer G (s + n)).subgroupOf (stabilizer G s) =
      stabilizer (stabilizer G s) n := by
    ext g
    change (g : G) • (s + n) = s + n ↔ (g : G) • n = n
    constructor
    · exact fun hg => (h g hg).2
    · intro hn
      have hs : (g : G) • s = s := g.property
      rw [smul_add, hs, hn]
  have hcard : Nat.card (stabilizer (stabilizer G s) n) =
      Nat.card (stabilizer G (s + n)) := by
    rw [← hsub]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have hG : Nat.card (orbit G (s + n)) * Nat.card (stabilizer G (s + n)) = Nat.card G := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (orbitProdStabilizerEquivGroup G (s + n))
  have hS : Nat.card (orbit (stabilizer G s) n) * Nat.card (stabilizer G (s + n)) =
      Nat.card (stabilizer G s) := by
    rw [← hcard, ← Nat.card_prod]
    exact Nat.card_congr (orbitProdStabilizerEquivGroup (stabilizer G s) n)
  have hmul : Nat.card (orbit G (s + n)) * Nat.card (stabilizer G s) =
      Nat.card G * Nat.card (orbit (stabilizer G s) n) := by
    rw [← hS, mul_comm (Nat.card (orbit (stabilizer G s) n)), ← mul_assoc, hG]
  rw [← hmul, Nat.mul_div_cancel _ (Nat.card_pos (α := stabilizer G s))]
