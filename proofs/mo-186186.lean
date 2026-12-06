import OMAStatements.S_mo_186186
import Mathlib
open OMA.S_mo_186186 TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_186186.main := by
  intro X _ G Z p nat F fr fl I U cover prod z
  have aux {H : Type} [Group H] (a b c d : H) : b⁻¹ * a = d * c⁻¹ ↔ a * c = b * d := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
  refine ⟨fun ⟨g, hg⟩ => ?_, fun f hf small => ⟨fun ⟨g, hg, h⟩ => ?_, fun ⟨k, hk, hc⟩ => ?_⟩⟩
  · subst hg
    choose f hf k hk he using fun i => prod i (G.res le_top g)
    exact ⟨f, fun i => ⟨hf i, by rw [nat, he i, map_mul, show p _ (k i) = 1 from hk i, mul_one]⟩⟩
  · subst h
    refine ⟨fun i => (f i)⁻¹ * G.res le_top g, fun i => ⟨by simp [(hf i).2, nat], fun hs => mul_mem (inv_mem (hf i).1) (fr le_top (hg hs))⟩, fun i j => (aux _ _ _ _).2 ?_⟩
    rw [← G.res_mul, ← G.res_mul]
    simp [G.comp]
  obtain ⟨b, hb, -⟩ := G.glue U (fun _ => le_top) cover (fun i => f i * k i) fun i j => by simp only [G.res_mul]; exact (aux _ _ _ _).1 (hc i j)
  refine ⟨b, fun hs => fl U _ cover b fun i => by rw [hb]; exact mul_mem (hf i).1 ((hk i).2 hs), ?_⟩
  obtain ⟨w, -, uniq⟩ := Z.glue U (fun _ => le_top) cover (fun i => Z.res le_top z) fun i j => by simp only [Z.comp]
  exact (uniq _ fun i => by rw [nat, hb, map_mul, show p _ (k i) = 1 from (hk i).1, mul_one, (hf i).2]).trans (uniq _ fun _ => rfl).symm
