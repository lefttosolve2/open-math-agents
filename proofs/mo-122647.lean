import OMAStatements.S_mo_122647
import Mathlib

open OMA.S_mo_122647 Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev hit (i v : Fin 7) := (v.val + 7 - i.val) % 7 < 3
private abbrev apart (i j : Fin 7) := ∀ v : Fin 7, hit i v → ¬ hit j v
private abbrev idx (t : Fin 5) : Fin 7 := ⟨t.val, by omega⟩
private noncomputable def L (t : Fin 5) (p : E) : ℝ := (2 * (t.val : ℝ) + 2) * p 0 - p 1 - (t.val : ℝ) * (t.val + 2 : ℝ) + 1/2
private def C (i : Fin 7) : Set E := {p | ∀ t : Fin 5, (i = idx t → 0 < L t p) ∧ (apart i (idx t) → L t p < 0)}
private theorem cv (i : Fin 7) : Convex ℝ (C i) := by
  intro x hx y hy a b ha hb hab t
  have he : L t (a • x + b • y) = a * L t x + b * L t y := by
    simp only [L, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination ((t.val : ℝ) * (t.val + 2 : ℝ) - 1/2) * hab
  rw [he]
  constructor
  · intro h
    have h₁ := (hx t).1 h
    have h₂ := (hy t).1 h
    rcases lt_or_eq_of_le ha with h₃ | h₃
    · nlinarith [mul_pos h₃ h₁, mul_nonneg hb h₂.le]
    · rw [← h₃, zero_add] at hab
      simpa [← h₃, hab] using h₂
  · intro h
    have h₁ := (hx t).2 h
    have h₂ := (hy t).2 h
    rcases lt_or_eq_of_le ha with h₃ | h₃
    · nlinarith [mul_neg_of_pos_of_neg h₃ h₁, mul_nonpos_of_nonneg_of_nonpos hb h₂.le]
    · rw [← h₃, zero_add] at hab
      simpa [← h₃, hab] using h₂

private def vertex (v : Fin 7) : E := WithLp.toLp 2 ![(v.val : ℝ), (v.val : ℝ)^2]
set_option maxHeartbeats 4000000 in
private theorem signV (t : Fin 5) (v : Fin 7) : (hit (idx t) v → 0 < L t (vertex v)) ∧ (¬hit (idx t) v → L t (vertex v) < 0) := by
  fin_cases t <;> fin_cases v <;> norm_num [hit,idx,L,vertex,PiLp.toLp_apply, Fin.val_zero, Fin.val_one]
private theorem meets (i v : Fin 7) (h : hit i v) : vertex v ∈ C i := by
  intro t
  exact ⟨fun e => (signV t v).1 (e ▸ h), fun e => (signV t v).2 (e v h)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cover : ∀ s : Finset (Fin 7), s.card = 6 → ∃ v w : Fin 7, ∀ i ∈ s, hit i v ∨ hit i w := by decide
private theorem pierced (s : Finset (Fin 7)) (hs : s.card = 6) : Pierceable 2 C s := by
  classical
  obtain ⟨v,w,h⟩ := cover s hs
  refine ⟨{vertex v, vertex w}, Finset.card_le_two, ?_⟩
  intro i hi
  rcases h i hi with hv | hw
  · exact ⟨_, by simp, meets i v hv⟩
  · exact ⟨_, by simp, meets i w hw⟩
private abbrev compatible (b : Fin 5 → Bool) (i : Fin 7) := ∀ t, (i = idx t → b t = true) ∧ (apart i (idx t) → b t = false)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem bound : ∀ b : Fin 5 → Bool, (Finset.univ.filter (compatible b)).card ≤ 3 := by decide
private theorem small (s : Finset (Fin 7)) (hs : Pierceable 2 C s) : s.card ≤ 6 := by
  classical
  obtain ⟨P,hP,h⟩ := hs
  let f (p : E) := Finset.univ.filter (compatible (fun t => decide (0 < L t p)))
  have sub : s ⊆ P.biUnion f := by
    intro i hi
    obtain ⟨p,hp,hpi⟩ := h i hi
    refine Finset.mem_biUnion.mpr ⟨p,hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro t
    exact ⟨fun e => decide_eq_true ((hpi t).1 e), fun e => decide_eq_false (not_lt_of_gt ((hpi t).2 e))⟩
  have h₁ := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have h₂ := Finset.sum_le_card_nsmul P (fun p => (f p).card) 3 (fun p _ => bound _)
  simp only [smul_eq_mul] at h₂
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_122647.main) := by
  classical
  rintro ⟨β,hβ⟩
  obtain ⟨ht,h⟩ := hβ 2 2 (by decide) (by decide)
  have h₁ := ht.eventually (eventually_gt_nhds (show (6/7 : ℝ) < 1 by norm_num))
  have h₂ : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a := (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have h₃ : ∀ᶠ a : ℝ in 𝓝[<] 1, a < 1 := self_mem_nhdsWithin
  obtain ⟨a,ha,hpos,hlt⟩ := (h₁.and (h₂.and h₃)).exists
  have eqc : goodSubfamilies 2 6 C = Finset.univ.powersetCard 6 := by
    apply Finset.filter_eq_self.mpr
    exact fun s hs => pierced s (Finset.mem_powersetCard.mp hs).2
  obtain ⟨s,hs,hp⟩ := (h a hpos hlt.le).2 7 (by decide) C cv (by
    change a * (Nat.choose 7 6 : ℝ) ≤ ((goodSubfamilies 2 6 C).card : ℝ)
    rw [eqc, Finset.card_powersetCard]
    simpa using mul_le_of_le_one_left (show (0:ℝ) ≤ (Nat.choose 7 6 : ℝ) by positivity) hlt.le)
  have hh : (s.card : ℝ) ≤ 6 := by exact_mod_cast small s hp
  change 6 / 7 < β a 2 2 at ha
  norm_num at hs
  linarith
