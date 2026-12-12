import OMAReductions.R_Erdos478_erdos_478_R1
open Finset

-- Credit: @Oceanswave
/-! `ZMod p` complement-counting and prime-filter bridge (`Erdos478.erdos_478.R1.H1`). -/

open Filter
open scoped Topology Classical

private lemma card_image_mod_eq_zmod (p : ℕ) [Fact p.Prime] :
    ((Ico 1 p).image (fun k => Nat.factorial k % p)).card =
    ((Ico 1 p).image (fun k => (Nat.factorial k : ZMod p))).card := by
  have hcomp :
      (Ico 1 p).image (fun k => Nat.factorial k % p) =
      ((Ico 1 p).image (fun k => (Nat.factorial k : ZMod p))).image ZMod.val := by
    rw [image_image]
    refine image_congr fun k _ => ?_
    exact (ZMod.val_natCast (n := p) (Nat.factorial k)).symm
  rw [hcomp, card_image_of_injective _ (ZMod.val_injective p)]

theorem OMA.solution : OMA.R_Erdos478_erdos_478_R1.H1 := by
  intro h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP⟩ := h2 ε hε
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop P] with p hpP hp_prime
  have : Fact p.Prime := ⟨hp_prime⟩
  have hmissed := hP p hpP
  let img : Finset (ZMod p) := (Ico 1 p).image (fun k => (Nat.factorial k : ZMod p))
  let missed : Finset (ZMod p) := (univ : Finset (ZMod p)).filter
    (fun r => ∀ k ∈ Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)
  have hmissed_eq : missed = univ \ img := by
    ext r
    simp [missed, img]
  have hsum_card : img.card + missed.card = p := by
    rw [hmissed_eq, card_sdiff_of_subset (subset_univ img)]
    have hle : img.card ≤ (univ : Finset (ZMod p)).card := card_le_univ img
    have hcard_univ : (univ : Finset (ZMod p)).card = p := by
      rw [card_univ, ZMod.card p]
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hratio : (img.card : ℝ) / (p : ℝ) = 1 - (missed.card : ℝ) / (p : ℝ) := by
    have hsum_r : (img.card : ℝ) + (missed.card : ℝ) = (p : ℝ) := by exact_mod_cast hsum_card
    field_simp
    linarith
  rw [card_image_mod_eq_zmod p]
  show dist ((img.card : ℝ) / (p : ℝ)) (1 - 1 / Real.exp 1) < ε
  rw [hratio, Real.dist_eq]
  have heq : |(1 - (missed.card : ℝ) / (p : ℝ)) - (1 - 1 / Real.exp 1)| =
      |(missed.card : ℝ) / (p : ℝ) - 1 / Real.exp 1| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [heq]
  exact hmissed
