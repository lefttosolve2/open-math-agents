import OMAStatements.S_mo_177489
import Mathlib

open CategoryTheory OMA.S_mo_177489
open scoped InnerProductSpace ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_177489.main := by
  obtain ⟨b, bi⟩ : ∃ b : ℕ → lp (fun _ : ℕ => ℂ) 2, ∀ i j, ⟪b i, b j⟫_ℂ = if i = j then 1 else 0 :=
    ⟨fun i => lp.single 2 i 1, fun i j => by simp [lp.inner_single_left, lp.single_apply, Pi.single_apply]⟩
  have hb : ∀ i, b i ≠ 0 := fun i h => by simpa [h] using bi i i
  refine ⟨lp (fun _ : ℕ => ℂ) 2, inferInstance, inferInstance, inferInstance,
    fun x y => (innerSL ℂ y).smulRight x, fun x y z => rfl, fun T h => ?_, fun c h => ?_, ?_⟩
  · ext1 x
    simpa [bi, hb] using congrArg (fun S => S (b 0)) (h x (b 0))
  · simpa [bi, hb] using h (b 0) (b 0)
  · rintro ⟨F⟩
    let I : Submodule (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
        (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :=
      { carrier := {T | ∃ N : ℕ, ∀ n, N ≤ n → T (b n) = 0}
        add_mem' := fun ⟨N, hN⟩ ⟨M, hM⟩ => ⟨max N M, fun n hn => by
          simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun S T ⟨N, hN⟩ => ⟨N, fun n hn => by simp [hN n hn]⟩ }
    have : Module.Projective _ (_ ⧸ I) := (IsProjective.iff_projective _).mpr
      (Projective.of_iso (F.counitIso.app _) ((F.map_projective_iff _).mpr inferInstance))
    obtain ⟨s, hs⟩ := Module.projective_lifting_property I.mkQ LinearMap.id
      (Submodule.mkQ_surjective I)
    have mk1 := LinearMap.congr_fun hs (I.mkQ 1)
    obtain ⟨N, hN⟩ : 1 - s (I.mkQ 1) ∈ I :=
       (Submodule.Quotient.mk_eq_zero I).1 (by simpa [sub_eq_zero] using mk1.symm)
    have TI : (innerSL ℂ (b N)).smulRight (b N) ∈ I := ⟨N + 1, fun n hn => by
      simp [bi, show N ≠ n by omega]⟩
    have h1 : (innerSL ℂ (b N)).smulRight (b N) * s (I.mkQ 1) = 0 := by
      rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
      simp [(Submodule.Quotient.mk_eq_zero I).2 TI]
    have h2 := hN N le_rfl
    simp [sub_eq_zero] at h2
    simpa [← h2, bi, hb] using congrArg (fun S => S (b N)) h1
