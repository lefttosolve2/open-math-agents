import OMAStatements.S_arxiv_2009_04606
import Mathlib

open SimpleGraph OMA.S_arxiv_2009_04606
open scoped ENat SimpleGraph

namespace OMA.X_arxiv_2009_04606

private theorem embeds_turan {m r : ℕ} (hr : 0 < r) {H : SimpleGraph (Fin m)}
    (h : H.Colorable r) : H ⊑ turanGraph (m*r) r := by
  obtain ⟨c⟩ := h
  let e (v : Fin m) : Fin (m*r) := ⟨(c v).val + r*v.val,by
    calc
      (c v).val + r*v.val < r + r*v.val := Nat.add_lt_add_right (c v).isLt _
      _ = r*(v.val+1) := by ring
      _ ≤ r*m := Nat.mul_le_mul_left _ (by omega)
      _ = m*r := Nat.mul_comm _ _⟩
  have he (v : Fin m) : (e v).val % r = (c v).val := by
    change ((c v).val+r*v.val)%r = _
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (c v).isLt]
  refine ⟨⟨⟨e,?_⟩,?_⟩⟩
  · intro v w hvw
    rw [turanGraph_adj,he,he]
    exact fun hh => c.valid hvw (Fin.ext hh)
  · intro v w hvw
    change e v = e w at hvw
    have hc : (c v).val = (c w).val := by rw [← he,← he,hvw]
    have h := congrArg Fin.val hvw
    change (c v).val+r*v.val = (c w).val+r*w.val at h
    have hm : r*v.val = r*w.val := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr hm)

private theorem turan_colorable (m r : ℕ) (hr : 0 < r) : (turanGraph m r).Colorable r := by
  refine ⟨Coloring.mk (fun v => ⟨v.val%r,Nat.mod_lt _ hr⟩) ?_⟩
  intro v w h he
  exact (turanGraph_adj.mp h) (congrArg Fin.val he)

private theorem admissible_iff (F : Set FiniteGraph) (r : ℕ) (hr : 0 < r) :
    admissible F r ↔ ∀ H ∈ F, (r : ℕ∞) < H.2.chromaticNumber := by
  constructor
  · intro h H hH
    by_contra! hχ
    have hcopy := embeds_turan hr (chromaticNumber_le_iff_colorable.mp hχ)
    obtain ⟨G,hG,hF⟩ := h (H.1*r)
    exact hF H hH (hcopy.trans hG)
  · intro h m
    refine ⟨turanGraph m r,IsContained.rfl,?_⟩
    intro H hH hcopy
    obtain ⟨f⟩ := hcopy
    exact (not_le_of_gt (h H hH))
      ((chromaticNumber_mono_of_hom f.toHom).trans (turan_colorable m r hr).chromaticNumber_le)

end OMA.X_arxiv_2009_04606

open OMA.X_arxiv_2009_04606 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  let χ := sInf ((fun H : FiniteGraph => H.2.chromaticNumber) '' F)
  let A : Set ℕ∞ := {r | r=0 ∨ ∃ k : ℕ, 0<k ∧ r=k ∧ admissible F k}
  have ha (r : ℕ) (hr : 0 < r) : admissible F r ↔ (r : ℕ∞) < χ := by
    rw [admissible_iff F r hr,← ENat.natCast_add_one_le_iff]
    exact ⟨fun h => le_sInf (by
      rintro _ ⟨H,hH,rfl⟩
      exact ENat.natCast_add_one_le_iff.mpr (h H hH)),
      fun h H hH => ENat.natCast_add_one_le_iff.mp (h.trans (sInf_le ⟨H,hH,rfl⟩))⟩
  change sSup A + 1 = max χ 1
  generalize hχ : χ = c at ha ⊢
  cases c using ENat.recTopCoe with
  | top =>
    have htop : sSup A = ⊤ := by
      apply le_antisymm le_top
      rw [← ENat.iSup_natCast]
      apply iSup_le
      intro k
      apply le_sSup
      by_cases hk : 0 < k
      · exact Or.inr ⟨k,hk,rfl,(ha _ hk).mpr (ENat.natCast_lt_top _)⟩
      · have h0 : k = 0 := by omega
        exact Or.inl (by simp [h0])
    simp [htop]
  | coe k =>
    cases k with
    | zero =>
      have hzero : sSup A = 0 := by
        apply le_antisymm _ (zero_le)
        apply sSup_le
        rintro _ (rfl | ⟨r,hr,rfl,h⟩)
        · rfl
        · exact (not_lt_of_ge (zero_le) ((ha _ hr).mp h)).elim
      simp [hzero]
    | succ k =>
      have hsup : sSup A = k := by
        apply le_antisymm
        · apply sSup_le
          rintro _ (rfl | ⟨r,hr,rfl,h⟩)
          · exact zero_le
          · exact_mod_cast (Nat.le_of_lt_succ (by exact_mod_cast (ha _ hr).mp h) : r ≤ k)
        · apply le_sSup
          by_cases hk : 0 < k
          · exact Or.inr ⟨k,hk,rfl,(ha _ hk).mpr (by exact_mod_cast Nat.lt_succ_self k)⟩
          · exact Or.inl (by simp [show k = 0 by omega])
      rw [hsup,← Nat.cast_one,← Nat.cast_add]
      exact (max_eq_left (by exact_mod_cast Nat.succ_pos k)).symm
