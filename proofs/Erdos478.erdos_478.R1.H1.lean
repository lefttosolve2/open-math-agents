import OMAReductions.R_Erdos478_erdos_478_R1
import Mathlib

/-! The factorial residues `k! % p` and the omitted residues of `ZMod p` partition `ZMod p`,
so the image density is `1 -` the omitted density. -/

namespace FactRes

open Filter
open scoped Topology Classical

/-- `#{k! % p : 1 ≤ k < p} + #{r : r ≠ k! for all k} = p`. -/
lemma card_image_add (p : ℕ) [Fact p.Prime] :
    ((Finset.Ico 1 p).image (fun k => Nat.factorial k % p)).card +
      ((Finset.univ : Finset (ZMod p)).filter
        (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card = p := by
  have hp := (Fact.out : p.Prime).pos
  set S := (Finset.Ico 1 p).image (fun k => Nat.factorial k % p) with hS
  set T := (Finset.univ : Finset (ZMod p)).filter
    (fun r => ∃ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) = r) with hT
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) S := by
    intro x hx y hy hxy
    simp only [hS, Finset.coe_image, Set.mem_image] at hx hy
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, rfl⟩ := hy
    have h1 := congrArg ZMod.val hxy
    simp only at h1
    rwa [ZMod.val_cast_of_lt (Nat.mod_lt _ hp), ZMod.val_cast_of_lt (Nat.mod_lt _ hp)] at h1
  have himg : S.image (fun x : ℕ => (x : ZMod p)) = T := by
    ext r
    simp only [hS, hT, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, by rw [ZMod.natCast_mod]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨_, ⟨k, hk, rfl⟩, by rw [ZMod.natCast_mod]⟩
  have hST : S.card = T.card := by
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod p)))
    (fun r => ∃ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) = r)
  have hneg : ((Finset.univ : Finset (ZMod p)).filter
      (fun r => ¬ ∃ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) = r)).card =
      ((Finset.univ : Finset (ZMod p)).filter
        (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card := by
    congr 1
    ext r
    simp
  rw [Finset.card_univ, ZMod.card] at hsplit
  rw [hST, ← hneg]
  exact hsplit

theorem bridge : OMA.R_Erdos478_erdos_478_R1.H1 := by
  intro h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP⟩ := h ε hε
  have hmem : {p : ℕ | P ≤ p ∧ 2 ≤ p} ∩ {p : ℕ | p.Prime} ∈
      Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime} :=
    Filter.inter_mem_inf (Filter.mem_atTop_sets.mpr ⟨max P 2, fun b hb =>
      ⟨le_of_max_le_left hb, le_of_max_le_right hb⟩⟩) (Filter.mem_principal_self _)
  filter_upwards [hmem] with p hp
  obtain ⟨⟨hPp, h2⟩, hprime⟩ := hp
  have : Fact p.Prime := ⟨hprime⟩
  have hb := hP p hPp
  have hc := card_image_add p
  have hpR : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set a := ((Finset.Ico 1 p).image (fun k => Nat.factorial k % p)).card
  set o := ((Finset.univ : Finset (ZMod p)).filter
    (fun r => ∀ k ∈ Finset.Ico 1 p, (Nat.factorial k : ZMod p) ≠ r)).card
  have hcR : (a : ℝ) = p - o := by
    have : ((a + o : ℕ) : ℝ) = p := by exact_mod_cast hc
    push_cast at this; linarith
  rw [Real.dist_eq, hcR, sub_div, div_self hpR.ne']
  have : (1 : ℝ) - (o : ℝ) / p - (1 - 1 / Real.exp 1) = -((o : ℝ) / p - 1 / Real.exp 1) := by ring
  rw [this, abs_neg]
  exact hb

end FactRes

theorem OMA.solution : OMA.R_Erdos478_erdos_478_R1.H1 := FactRes.bridge
