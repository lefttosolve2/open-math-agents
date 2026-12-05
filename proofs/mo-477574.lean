import OMAStatements.S_mo_477574
import Mathlib

/-!
Let G be the perfect matching v - rev v and H the perfect matching v - v + 2 on Fin 4, and let
P pick G or H with probability 1/2 each. Every vertex has degree exactly 1 in both graphs, so the
degree law of every vertex is the point mass at 1, while the Poisson law of mean 1 gives
exp (-1) < 1/2 to the value 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_477574.main := by
  have hrev : ∀ a : Fin 4, a ≠ Fin.rev a := by decide
  have h22 : ∀ a : Fin 4, a = a + 2 + 2 := by decide
  have h2 : ∀ a : Fin 4, a ≠ a + 2 := by decide
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin 4), ∀ a b, G.Adj a b ↔ b = Fin.rev a :=
    ⟨⟨fun a b => b = Fin.rev a, ⟨fun a b h => by rw [h, Fin.rev_rev]⟩,
      ⟨fun a h => hrev a h⟩⟩, fun _ _ => Iff.rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin 4), ∀ a b, H.Adj a b ↔ b = a + 2 :=
    ⟨⟨fun a b => b = a + 2, ⟨fun a b h => by rw [h]; exact h22 a⟩,
      ⟨fun a h => h2 a h⟩⟩, fun _ _ => Iff.rfl⟩
  have hGH : G ≠ H := by
    intro h
    have h1 := (hG 0 3).2 (by decide)
    rw [h, hH] at h1
    exact absurd h1 (by decide)
  have dG : ∀ v, OMA.S_mo_477574.graphDegree G v = 1 := by
    intro v
    have hs : G.neighborSet v = {Fin.rev v} := by
      ext w
      rw [SimpleGraph.mem_neighborSet, hG, Set.mem_singleton_iff]
    rw [OMA.S_mo_477574.graphDegree, hs, Nat.card_coe_set_eq, Set.ncard_singleton]
  have dH : ∀ v, OMA.S_mo_477574.graphDegree H v = 1 := by
    intro v
    have hs : H.neighborSet v = {v + 2} := by
      ext w
      rw [SimpleGraph.mem_neighborSet, hH, Set.mem_singleton_iff]
    rw [OMA.S_mo_477574.graphDegree, hs, Nat.card_coe_set_eq, Set.ncard_singleton]
  refine ⟨(PMF.uniformOfFintype Bool).map (fun b => if b then G else H),
    ⟨G, H, hGH, ?_, ?_⟩, fun v => ?_⟩
  · rw [PMF.mem_support_map_iff]
    exact ⟨true, PMF.mem_support_uniformOfFintype _, if_pos rfl⟩
  · rw [PMF.mem_support_map_iff]
    exact ⟨false, PMF.mem_support_uniformOfFintype _, if_neg (by decide)⟩
  have hm : ((PMF.uniformOfFintype Bool).map (fun b => if b then G else H)).map
      (OMA.S_mo_477574.graphDegree · v) = PMF.pure 1 := by
    rw [PMF.map_comp]
    have hc : ((OMA.S_mo_477574.graphDegree · v) ∘ fun b => if b then G else H) =
        Function.const Bool 1 := by
      funext b
      cases b
      · exact dH v
      · exact dG v
    rw [hc, PMF.map_const]
  refine ⟨hm, ?_⟩
  rw [hm, PMF.pure_apply_self, ProbabilityTheory.poissonMeasure_singleton]
  have hx : Real.exp (-((1 : NNReal) : ℝ)) * ((1 : NNReal) : ℝ) ^ 1 / ((Nat.factorial 1 : ℕ) : ℝ) =
      Real.exp (-1) := by norm_num
  rw [hx]
  have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num]
  rw [show (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_add (Real.exp_pos _).le (by norm_num), ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  linarith
