import OMAStatements.S_oeis_a248866

/-!
Replace the supremum by exact feasibility of determinant thresholds. The finite-grid
optimum is attained, and a modular parabola gives a positive value at every prime
order. It remains to find an eventual pair of separated thresholds and to rule out
stabilization at any positive threshold.
-/

namespace OMA.R_oeis_a248866_R1

open OMA.S_oeis_a248866

private theorem bounds {n : ℕ} (hn : 3 ≤ n) :
    let S : Set ℕ := {d | ∃ points : Finset (GridPoint n), points.card = n ∧
      ∀ a ∈ points, ∀ b ∈ points, ∀ c ∈ points,
        a ≠ b → a ≠ c → b ≠ c → d ≤ twiceArea a b c}
    S.Nonempty ∧ BddAbove S := by
  classical
  dsimp only
  constructor
  · use 0
    let f : Fin n → GridPoint n := fun i => (i, i)
    refine ⟨Finset.univ.image f, ?_, fun _ _ _ _ _ _ _ _ _ => Nat.zero_le _⟩
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    exact Fintype.card_fin n
  · let area (p : GridPoint n × GridPoint n × GridPoint n) := twiceArea p.1 p.2.1 p.2.2
    refine ⟨Finset.univ.sup area, ?_⟩
    rintro d ⟨points, hcard, hpoints⟩
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < points.card)
    exact (hpoints a ha b hb c hc hab hac hbc).trans
      (Finset.le_sup (f := area) (Finset.mem_univ (a, b, c)))

theorem threshold_iff {n d : ℕ} (hn : 3 ≤ n) :
    d ≤ bestMinArea n ↔ ∃ points : Finset (GridPoint n), points.card = n ∧
      ∀ a ∈ points, ∀ b ∈ points, ∀ c ∈ points,
        a ≠ b → a ≠ c → b ≠ c → d ≤ twiceArea a b c := by
  obtain ⟨hne, hbd⟩ := bounds hn
  constructor
  · intro h
    obtain ⟨points, hcard, hs⟩ := Nat.sSup_mem hne hbd
    exact ⟨points, hcard, fun a ha b hb c hc hab hac hbc =>
      h.trans (hs a ha b hb c hc hab hac hbc)⟩
  · intro h
    exact le_csSup hbd h

/-- The representative of the modular parabola has no collinear triples in a prime grid. -/
theorem prime_positive {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : 0 < bestMinArea p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let f : Fin p → GridPoint p := fun i =>
    (i, ⟨(((i.val : ZMod p) ^ 2).val), ZMod.val_lt _⟩)
  have f_injective : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have cast_injective : Function.Injective (fun i : Fin p => (i.val : ZMod p)) := by
    intro i j h
    apply Fin.ext
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using
      congrArg ZMod.val h
  change 1 ≤ bestMinArea p
  apply (threshold_iff hp3).mpr
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ f_injective]
    exact Fintype.card_fin p
  · intro a ha b hb c hc hab hac hbc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    let x := (i.val : ZMod p)
    let y := (j.val : ZMod p)
    let z := (k.val : ZMod p)
    have hxy : y - x ≠ 0 := sub_ne_zero.mpr
      (fun h => hab (congrArg f (cast_injective h.symm)))
    have hxz : z - x ≠ 0 := sub_ne_zero.mpr
      (fun h => hac (congrArg f (cast_injective h.symm)))
    have hyz : z - y ≠ 0 := sub_ne_zero.mpr
      (fun h => hbc (congrArg f (cast_injective h.symm)))
    by_contra! h
    have hz : twiceArea (f i) (f j) (f k) = 0 := by omega
    unfold twiceArea at hz
    have hcast := congrArg (fun a : ℤ => (a : ZMod p)) (Int.natAbs_eq_zero.mp hz)
    simp only [f, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      Int.cast_zero] at hcast
    change (y - x) * (z ^ 2 - x ^ 2) - (y ^ 2 - x ^ 2) * (z - x) = 0 at hcast
    have hfactor : (y - x) * (z - x) * (z - y) = 0 := by
      calc
        _ = (y - x) * (z ^ 2 - x ^ 2) - (y ^ 2 - x ^ 2) * (z - x) := by ring
        _ = 0 := hcast
    exact (mul_ne_zero (mul_ne_zero hxy hxz) hyz) hfactor

/-- Eventual lower and upper thresholds, with a jump from the lower threshold to the upper. -/
def H1 : Prop :=
  let achieves := fun n d => ∃ points : Finset (GridPoint n), points.card = n ∧
    ∀ a ∈ points, ∀ b ∈ points, ∀ c ∈ points,
      a ≠ b → a ≠ c → b ≠ c → d ≤ twiceArea a b c
  ∃ lo hi : ℕ, lo < hi ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 3 ≤ n →
    achieves n lo ∧ ¬ achieves n (hi + 1) ∧ (achieves n (lo + 1) → achieves n hi)

/-- Each positive threshold can be escaped on arbitrarily large grids, by an obstruction or an improvement. -/
def H2 : Prop :=
  let achieves := fun n d => ∃ points : Finset (GridPoint n), points.card = n ∧
    ∀ a ∈ points, ∀ b ∈ points, ∀ c ∈ points,
      a ≠ b → a ≠ c → b ≠ c → d ≤ twiceArea a b c
  ∀ d : ℕ, 0 < d → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 3 ≤ n ∧
    (¬ achieves n d ∨ achieves n (d + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248866.main := by
  intro hthresholds hescape
  obtain ⟨lo, hi, hlt, N, hN⟩ := hthresholds
  have values (n : ℕ) (hn : N ≤ n) (h3 : 3 ≤ n) :
      bestMinArea n = lo ∨ bestMinArea n = hi := by
    obtain ⟨hlo, hhi, hjump⟩ := hN n hn h3
    have hl := (threshold_iff h3).mpr hlo
    have hu : bestMinArea n ≤ hi := by
      by_contra! h
      exact hhi ((threshold_iff h3).mp h)
    by_cases he : bestMinArea n = lo
    · exact Or.inl he
    · have h : lo + 1 ≤ bestMinArea n := by omega
      have hv := (threshold_iff h3).mpr (hjump ((threshold_iff h3).mp h))
      exact Or.inr (Nat.le_antisymm hu hv)
  have escape (d A : ℕ) : ∃ n : ℕ, A < n ∧ 3 ≤ n ∧ bestMinArea n ≠ d := by
    by_cases hd : d = 0
    · obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max 3 (A + 1))
      have hp3 := (le_max_left 3 (A + 1)).trans hp
      exact ⟨p, (le_max_right 3 (A + 1)).trans hp, hp3, hd ▸ (prime_positive hprime hp3).ne'⟩
    · obtain ⟨n, hn, h3, h⟩ := hescape d (Nat.pos_of_ne_zero hd) (A + 1)
      refine ⟨n, hn, h3, fun he => ?_⟩
      rcases h with h | h
      · exact h ((threshold_iff h3).mp he.ge)
      · have hb := (threshold_iff h3).mpr h
        omega
  have hlo : ({n : ℕ | 3 ≤ n ∧ bestMinArea n = lo} : Set ℕ).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro A
    obtain ⟨n, hn, h3, he⟩ := escape hi (max N A)
    exact ⟨n, ⟨h3, (values n ((le_max_left N A).trans hn.le) h3).resolve_right he⟩,
      (le_max_right N A).trans_lt hn⟩
  have hhi : ({n : ℕ | 3 ≤ n ∧ bestMinArea n = hi} : Set ℕ).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro A
    obtain ⟨n, hn, h3, he⟩ := escape lo (max N A)
    exact ⟨n, ⟨h3, (values n ((le_max_left N A).trans hn.le) h3).resolve_left he⟩,
      (le_max_right N A).trans_lt hn⟩
  have hset : {d : ℕ | ({n : ℕ | 3 ≤ n ∧ bestMinArea n = d} : Set ℕ).Infinite} =
      ({lo, hi} : Set ℕ) := by
    ext d
    change ({n : ℕ | 3 ≤ n ∧ bestMinArea n = d} : Set ℕ).Infinite ↔ d = lo ∨ d = hi
    constructor
    · intro hinf
      obtain ⟨n, ⟨hn, rfl⟩, hnN⟩ := hinf.exists_gt N
      exact values n hnN.le hn
    · rintro (rfl | rfl)
      · exact hlo
      · exact hhi
  rw [hset, Set.encard_pair hlt.ne]

end OMA.R_oeis_a248866_R1
