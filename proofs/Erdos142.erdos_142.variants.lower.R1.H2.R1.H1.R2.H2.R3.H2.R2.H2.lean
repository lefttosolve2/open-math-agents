import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H2_R2

/-!
# A `12 ^ k`-periodic colouring with no monochromatic 3-term progression

We build colourings `ℕ → Fin (3 ^ k)` recursively. The base case is a valid 3-colouring of
`ZMod 12` (no monochromatic non-degenerate 3-term progression modulo 12), verified by
`decide`. The inductive step pairs the previous colouring of `n / 12` with the residue
colouring of `n % 12` through `finProdFinEquiv`. A monochromatic 3-term progression then
forces the common difference to vanish modulo 12, and the induction hypothesis gives
`12 ^ k ∣ t / 12`, hence `12 ^ (k + 1) ∣ t`.
-/

namespace OMA

/-- The residue colouring `x ↦ (x.val + x.val / 6) % 3` of `ZMod 12`. -/
def omaC1 (x : ZMod 12) : Fin 3 :=
  ⟨(x.val + x.val / 6) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The residue colouring has no monochromatic non-degenerate 3-term progression. -/
theorem omaC1_good : ∀ r s : ZMod 12,
    omaC1 r = omaC1 (r + s) → omaC1 (r + s) = omaC1 (r + 2 * s) → s = 0 := by
  decide

theorem oma_coloring : ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k),
    ∀ a t : ℕ, c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro a t h1 h2
    simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun n => finProdFinEquiv (m := 3 ^ k) (n := 3)
      (c (n / 12), omaC1 ((n % 12 : ℕ) : ZMod 12)), ?_⟩
    intro a t h1 h2
    have hp1 : (c (a / 12), omaC1 ((a % 12 : ℕ) : ZMod 12)) =
        (c ((a + t) / 12), omaC1 (((a + t) % 12 : ℕ) : ZMod 12)) :=
      finProdFinEquiv.injective h1
    have hp2 : (c ((a + t) / 12), omaC1 (((a + t) % 12 : ℕ) : ZMod 12)) =
        (c ((a + 2 * t) / 12), omaC1 (((a + 2 * t) % 12 : ℕ) : ZMod 12)) :=
      finProdFinEquiv.injective h2
    have hcf1 : c (a / 12) = c ((a + t) / 12) := congrArg Prod.fst hp1
    have hcf2 : c ((a + t) / 12) = c ((a + 2 * t) / 12) := congrArg Prod.fst hp2
    have hs1 : omaC1 (a : ZMod 12) = omaC1 ((a : ZMod 12) + (t : ZMod 12)) := by
      have h := congrArg Prod.snd hp1
      simp only [ZMod.natCast_mod, Nat.cast_add] at h
      exact h
    have hs2 : omaC1 ((a : ZMod 12) + (t : ZMod 12)) =
        omaC1 ((a : ZMod 12) + 2 * (t : ZMod 12)) := by
      have h := congrArg Prod.snd hp2
      simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h
    have hzero : (t : ZMod 12) = 0 := omaC1_good (a : ZMod 12) (t : ZMod 12) hs1 hs2
    have hdvd : 12 ∣ t := (ZMod.natCast_eq_zero_iff t 12).mp hzero
    obtain ⟨u, hu⟩ := hdvd
    have e1 : (a + t) / 12 = a / 12 + u := by
      rw [hu]
      exact Nat.add_mul_div_left a u (by norm_num)
    have e2 : (a + 2 * t) / 12 = a / 12 + 2 * u := by
      have ht : 2 * t = 12 * (2 * u) := by rw [hu]; ring
      rw [ht]
      exact Nat.add_mul_div_left a (2 * u) (by norm_num)
    have h1' : c (a / 12) = c (a / 12 + u) := by
      rw [e1] at hcf1
      exact hcf1
    have h2' : c (a / 12 + u) = c (a / 12 + 2 * u) := by
      rw [e1, e2] at hcf2
      exact hcf2
    have hk : 12 ^ k ∣ u := hc (a / 12) u h1' h2'
    obtain ⟨v, hv⟩ := hk
    rw [hu, hv, Nat.pow_succ]
    exact ⟨v, by ring⟩

end OMA

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R3_H2_R2.H2 :=
  OMA.oma_coloring
