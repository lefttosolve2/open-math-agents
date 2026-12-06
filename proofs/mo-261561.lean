import OMAStatements.S_mo_261561
import Mathlib
open MeasureTheory Set OMA.S_mo_261561
private theorem valDiffBound {L : Type*} [Order.Frame L] (μ : Val L) (u v x : L) :
    μ.m (u ⊓ x) - μ.m ((u ⊓ v) ⊓ x) ≤ μ.m u - μ.m (u ⊓ v) := by
  have h := μ.modlaw (u ⊓ x) (u ⊓ v)
  have hj := μ.mono (show (u ⊓ x) ⊔ (u ⊓ v) ≤ u from sup_le inf_le_left inf_le_left)
  have he : (u ⊓ x) ⊓ (u ⊓ v) = (u ⊓ v) ⊓ x := by simp [inf_assoc, inf_left_comm, inf_comm]
  rw [he] at h
  linarith
private theorem stepCut {L : Type*} [Order.Frame L] (μ : Val L)
    (hr : ∀ u v, μ.m u = μ.m (u ⊓ v) → u ≤ v) (f g : Cuts L)
    (hf : ∀ u, Integrable (profile μ f u)) (hg : ∀ u, Integrable (profile μ g u))
    (eqm : ∀ u, mass μ f u = mass μ g u) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) : f.ray b ≤ g.ray a := by
  classical
  let u := f.ray b
  let v := g.ray a
  let d := μ.m u - μ.m (u ⊓ v)
  have hd : 0 ≤ d := sub_nonneg.mpr (μ.mono inf_le_left)
  let box (c : ℝ) := (Ioc 0 c).indicator (fun _ => d)
  have hi (c : ℝ) : Integrable (box c) := (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (hs := by simp [Real.volume_Ioc]))
  have hv (c : ℝ) (hc : 0 ≤ c) : ∫ t, box c t = c * d := by
    dsimp [box]
    rw [integral_indicator_const d measurableSet_Ioc]
    simp [Measure.real, Real.volume_Ioc, hc]
  have lower : box b ≤ fun t => profile μ f u t - profile μ f (u ⊓ v) t := by
    intro t
    by_cases ht : t ∈ Ioc 0 b
    · have h := f.anti ht.2
      have h' : u ⊓ v ≤ f.ray t := le_trans inf_le_left h
      simp [box, ht, profile, ht.1, inf_eq_left.mpr h, inf_eq_left.mpr h', u, d, inf_eq_left.mpr h]
    · simp only [box, indicator_of_notMem ht, profile]
      split_ifs <;> first | exact sub_nonneg.mpr (μ.mono (inf_le_inf_right _ inf_le_left)) | simp
  have upper : (fun t => profile μ g u t - profile μ g (u ⊓ v) t) ≤ box a := by
    intro t
    by_cases ht : t ∈ Ioc 0 a
    · simpa [box, ht, profile, ht.1, d] using valDiffBound μ u v (g.ray t)
    · simp only [box, indicator_of_notMem ht, profile]
      split_ifs with hp
      · have hat : a ≤ t := le_of_not_ge (fun h => ht ⟨hp,h⟩)
        have h : g.ray t ≤ v := g.anti hat
        rw [inf_assoc, inf_eq_right.mpr h, sub_self]
      · simp
  have hl := integral_mono (hi b) ((hf u).sub (hf _)) lower
  have hh := integral_mono ((hg u).sub (hg _)) (hi a) upper
  rw [hv b (ha.trans hab.le)] at hl
  change b * d ≤ ∫ x, profile μ f u x - profile μ f (u ⊓ v) x at hl
  change (∫ x, profile μ g u x - profile μ g (u ⊓ v) x) ≤ _ at hh
  have hif : (∫ x, profile μ f u x - profile μ f (u ⊓ v) x) =
      (∫ x, profile μ f u x) - ∫ x, profile μ f (u ⊓ v) x := by
    simpa only [Pi.sub_apply] using integral_sub (hf u) (hf _)
  have hig : (∫ x, profile μ g u x - profile μ g (u ⊓ v) x) =
      (∫ x, profile μ g u x) - ∫ x, profile μ g (u ⊓ v) x := by
    simpa only [Pi.sub_apply] using integral_sub (hg u) (hg _)
  rw [hif] at hl
  rw [hig] at hh
  rw [hv a ha] at hh
  change b * d ≤ mass μ f u - mass μ f (u ⊓ v) at hl
  rw [eqm, eqm] at hl
  change mass μ g u - mass μ g (u ⊓ v) ≤ a * d at hh
  apply hr
  change μ.m u = μ.m (u ⊓ v)
  have : d = 0 := by
    by_contra hn
    have hpos := mul_pos (sub_pos.mpr hab) (lt_of_le_of_ne hd (Ne.symm hn))
    nlinarith
  exact sub_eq_zero.mp this

theorem OMA.solution : type_of% @OMA.S_mo_261561.main := by
  intro L _ μ hr f g hf hg hn hm eqm
  have aux (p q : Cuts L) (hp : ∀ u, Integrable (profile μ p u)) (hq : ∀ u, Integrable (profile μ q u)) (he : ∀ u, mass μ p u = mass μ q u) (t : ℝ) : p.ray t ≤ q.ray t := by
    by_cases ht : t < 0
    · simp [p.neg t ht, q.neg t ht]
    · rw [p.rounded t]
      exact iSup_le fun s => stepCut μ hr p q hp hq he t s (le_of_not_gt ht) s.2
  have he : f.ray = g.ray := funext fun t => le_antisymm (aux f g hf hg eqm t) (aux g f hg hf (fun u => (eqm u).symm) t)
  cases f
  cases g
  congr
