import OMAStatements.S_arxiv_2009_10909
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2009_10909

open Module

variable {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module ℂ U] [Module ℂ W]

structure Intertwines (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U)
    (c : End ℂ U) (d : End ℂ W) (f : End ℂ U) (g : End ℂ W) : Prop where
  arrowA : ∀ i x, g (a i x) = a i (f x)
  arrowB : ∀ j y, f (b j y) = b j (g y)
  loopU : ∀ x, f (c x) = c (f x)
  loopW : ∀ y, g (d y) = d (g y)

lemma maps_span_of_mem {f : U →ₗ[ℂ] W} {x : U} {Q : Submodule ℂ W}
    (hx : f x ∈ Q) : ∀ v ∈ Submodule.span ℂ ({x} : Set U), f v ∈ Q := by
  intro v hv
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hv
  rw [map_smul]
  exact Q.smul_mem z hx

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
variable {a : Fin 2 → U →ₗ[ℂ] W} {b : Fin 2 → W →ₗ[ℂ] U}
variable {c : End ℂ U} {d : End ℂ W} {s t : ℝ}

lemma intertwiner_zero_of_kernel (stable : Stable a b c d s t)
    {f : End ℂ U} {g : End ℂ W} (comm : Intertwines a b c d f g)
    (kernel_nonzero : f.ker ≠ ⊥ ∨ g.ker ≠ ⊥) : f = 0 ∧ g = 0 := by
  by_contra h
  have kernel_proper : f.ker ≠ ⊤ ∨ g.ker ≠ ⊤ := by
    simpa only [Ne, LinearMap.ker_eq_top] using not_and_or.mp h
  have range_nonzero : f.range ≠ ⊥ ∨ g.range ≠ ⊥ := by
    simpa only [Ne, LinearMap.range_eq_bot] using not_and_or.mp h
  have range_proper : f.range ≠ ⊤ ∨ g.range ≠ ⊤ := by
    simpa only [Ne, ← LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rfl]
      using kernel_nonzero
  have kernel_weight := stable.2 f.ker g.ker
    (fun i x hx => by rw [LinearMap.mem_ker, comm.arrowA, LinearMap.mem_ker.mp hx, map_zero])
    (fun j y hy => by rw [LinearMap.mem_ker, comm.arrowB, LinearMap.mem_ker.mp hy, map_zero])
    (fun x hx => by rw [LinearMap.mem_ker, comm.loopU, LinearMap.mem_ker.mp hx, map_zero])
    (fun y hy => by rw [LinearMap.mem_ker, comm.loopW, LinearMap.mem_ker.mp hy, map_zero])
    kernel_nonzero kernel_proper
  have range_weight := stable.2 f.range g.range
    (by rintro i _ ⟨x, rfl⟩; exact ⟨a i x, comm.arrowA i x⟩)
    (by rintro j _ ⟨y, rfl⟩; exact ⟨b j y, comm.arrowB j y⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨c x, comm.loopU x⟩)
    (by rintro _ ⟨y, rfl⟩; exact ⟨d y, comm.loopW y⟩)
    range_nonzero range_proper
  have rankU : (finrank ℂ f.range : ℝ) + finrank ℂ f.ker = finrank ℂ U := by
    exact_mod_cast f.finrank_range_add_finrank_ker
  have rankW : (finrank ℂ g.range : ℝ) + finrank ℂ g.ker = finrank ℂ W := by
    exact_mod_cast g.finrank_range_add_finrank_ker
  have weight_sum :
      (s * finrank ℂ f.ker + t * finrank ℂ g.ker) +
        (s * finrank ℂ f.range + t * finrank ℂ g.range) = 0 := calc
    _ = s * ((finrank ℂ f.range : ℝ) + finrank ℂ f.ker) +
        t * ((finrank ℂ g.range : ℝ) + finrank ℂ g.ker) := by ring
    _ = 0 := by rw [rankU, rankW, stable.1]
  exact (ne_of_lt (add_neg kernel_weight range_weight)) weight_sum

lemma intertwiner_scalar [Nontrivial U] (stable : Stable a b c d s t)
    {f : End ℂ U} {g : End ℂ W} (comm : Intertwines a b c d f g) :
    ∃ z : ℂ, (∀ x, f x = z • x) ∧ (∀ y, g y = z • y) := by
  obtain ⟨z, hz⟩ := f.exists_eigenvalue
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  let f₀ : End ℂ U := f - z • LinearMap.id
  let g₀ : End ℂ W := g - z • LinearMap.id
  have shifted : Intertwines a b c d f₀ g₀ := by
    constructor
    · intro i v
      simp only [f₀, g₀, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul, comm.arrowA]
    · intro j v
      simp only [f₀, g₀, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul, comm.arrowB]
    · intro v
      simp only [f₀, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul, comm.loopU]
    · intro v
      simp only [g₀, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul, comm.loopW]
  have kernel_nonzero : f₀.ker ≠ ⊥ := by
    intro hbot
    have hxmem : x ∈ f₀.ker := by
      change f x - z • x = 0
      exact sub_eq_zero.mpr hx.apply_eq_smul
    exact (End.hasEigenvector_iff.mp hx).2 ((Submodule.mem_bot ℂ).mp (hbot ▸ hxmem))
  obtain ⟨hf, hg⟩ := intertwiner_zero_of_kernel stable shifted (Or.inl kernel_nonzero)
  refine ⟨z, ?_, ?_⟩
  · intro v
    have h := LinearMap.congr_fun hf v
    change f v - z • v = 0 at h
    exact sub_eq_zero.mp h
  · intro v
    have h := LinearMap.congr_fun hg v
    change g v - z • v = 0 at h
    exact sub_eq_zero.mp h

lemma zero_composites_contradict_stability [Nontrivial U] [Nontrivial W]
    (stable : Stable a b c d s t)
    (ca : ∀ i x, d (a i x) = a i (c x)) (db : ∀ j y, c (b j y) = b j (d y))
    (zeroU : ∀ i j x, b j (a i x) = 0) (zeroW : ∀ i j y, a i (b j y) = 0)
    {i j : Fin 2} (ha : a i ≠ 0) (hb : b j ≠ 0) : False := by
  have weightA := stable.2 ⊥ (a i).range
    (by
      intro k x hx
      rw [(Submodule.mem_bot ℂ).mp hx, map_zero]
      exact Submodule.zero_mem _)
    (by
      rintro k _ ⟨x, rfl⟩
      exact (Submodule.mem_bot ℂ).mpr (zeroU i k x))
    (by
      intro x hx
      rw [(Submodule.mem_bot ℂ).mp hx, map_zero]
      exact Submodule.zero_mem _)
    (by rintro _ ⟨x, rfl⟩; exact ⟨c x, (ca i x).symm⟩)
    (Or.inr (ha ∘ LinearMap.range_eq_bot.mp)) (Or.inl bot_ne_top)
  have weightB := stable.2 (b j).range ⊥
    (by
      rintro k _ ⟨y, rfl⟩
      exact (Submodule.mem_bot ℂ).mpr (zeroW k j y))
    (by
      intro k y hy
      rw [(Submodule.mem_bot ℂ).mp hy, map_zero]
      exact Submodule.zero_mem _)
    (by rintro _ ⟨y, rfl⟩; exact ⟨d y, (db j y).symm⟩)
    (by
      intro y hy
      rw [(Submodule.mem_bot ℂ).mp hy, map_zero]
      exact Submodule.zero_mem _)
    (Or.inl (hb ∘ LinearMap.range_eq_bot.mp)) (Or.inr bot_ne_top)
  have ht : t < 0 :=
    neg_of_mul_neg_left (by simpa only [finrank_bot, Nat.cast_zero, mul_zero, zero_add]
      using weightA) (Nat.cast_nonneg (finrank ℂ (a i).range))
  have hs : s < 0 :=
    neg_of_mul_neg_left (by simpa only [finrank_bot, Nat.cast_zero, mul_zero, add_zero]
      using weightB) (Nat.cast_nonneg (finrank ℂ (b j).range))
  have posU : 0 < (finrank ℂ U : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := U))
  have posW : 0 < (finrank ℂ W : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := W))
  exact (ne_of_lt (add_neg (mul_neg_of_neg_of_pos hs posU) (mul_neg_of_neg_of_pos ht posW)))
    stable.1

lemma finrank_one_of_scalar_composites (stable : Stable a b c d s t)
    {z : Fin 2 → Fin 2 → ℂ}
    (scalarU : ∀ i j x, b j (a i x) = z i j • x)
    (scalarW : ∀ i j y, a i (b j y) = z i j • y)
    (loops : ∃ r : ℂ, (∀ x, c x = r • x) ∧ (∀ y, d y = r • y))
    {i j : Fin 2} (hz : z i j ≠ 0) {x : U} (hx : x ≠ 0) :
    finrank ℂ U = 1 ∧ finrank ℂ W = 1 := by
  have injA : Function.Injective (a i) := by
    intro v w h
    apply smul_right_injective U hz
    simpa only [scalarU] using congrArg (b j) h
  have injB : Function.Injective (b j) := by
    intro v w h
    apply smul_right_injective W hz
    simpa only [scalarW] using congrArg (a i) h
  have dim_eq : finrank ℂ U = finrank ℂ W :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective injA)
      (LinearMap.finrank_le_finrank_of_injective injB)
  have nontrivialU : Nontrivial U := (nontrivial_iff_exists_ne 0).mpr ⟨x, hx⟩
  have posU : 0 < (finrank ℂ U : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := U))
  have sum_zero : s + t = 0 := by
    have weight := stable.1
    rw [← dim_eq, ← add_mul] at weight
    exact (mul_eq_zero.mp weight).resolve_right (ne_of_gt posU)
  let P := Submodule.span ℂ ({x} : Set U)
  let Q := Submodule.span ℂ ({a i x} : Set W)
  have image_nonzero : a i x ≠ 0 := fun h => hx (injA (h.trans (a i).map_zero.symm))
  have rankP : finrank ℂ P = 1 := finrank_span_singleton hx
  have rankQ : finrank ℂ Q = 1 := finrank_span_singleton image_nonzero
  have mapsA : ∀ k v, v ∈ P → a k v ∈ Q := by
    intro k
    apply maps_span_of_mem
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z k j / z i j, ?_⟩
    apply injB
    rw [map_smul, scalarU, scalarU, smul_smul, div_mul_cancel₀ _ hz]
  have mapsB : ∀ k v, v ∈ Q → b k v ∈ P := by
    intro k
    apply maps_span_of_mem
    exact Submodule.mem_span_singleton.mpr ⟨z i k, (scalarU i k x).symm⟩
  obtain ⟨r, hc, hd⟩ := loops
  have mapsC : ∀ v ∈ P, c v ∈ P := by
    intro v hv
    rw [hc]
    exact P.smul_mem r hv
  have mapsD : ∀ v ∈ Q, d v ∈ Q := by
    intro v hv
    rw [hd]
    exact Q.smul_mem r hv
  have whole : P = ⊤ ∧ Q = ⊤ := by
    by_contra h
    have nonzero : P ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at rankP
      exact Nat.zero_ne_one rankP
    have weight := stable.2 P Q mapsA mapsB mapsC mapsD (Or.inl nonzero) (not_and_or.mp h)
    rw [rankP, rankQ, Nat.cast_one, mul_one, mul_one, sum_zero] at weight
    exact (lt_irrefl 0) weight
  rw [whole.1, finrank_top] at rankP
  rw [whole.2, finrank_top] at rankQ
  exact ⟨rankP, rankQ⟩

end OMA.S_arxiv_2009_10909

open OMA.S_arxiv_2009_10909

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10909.main := by
  intro U W _ _ _ _ _ _ a b c d s t aba bab ca db stable
  classical
  by_cases ha : a = 0
  · exact Or.inr (Or.inl ha)
  by_cases hb : b = 0
  · exact Or.inr (Or.inr hb)
  left
  obtain ⟨i₀, ha₀⟩ := Function.ne_iff.mp ha
  obtain ⟨j₀, hb₀⟩ := Function.ne_iff.mp hb
  change a i₀ ≠ 0 at ha₀
  change b j₀ ≠ 0 at hb₀
  have exists_image : ∃ x, a i₀ x ≠ 0 := by
    by_contra h
    apply ha₀
    apply LinearMap.ext
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨x, hax⟩ := exists_image
  have hx : x ≠ 0 := fun h => hax (h ▸ (a i₀).map_zero)
  have nontrivialU : Nontrivial U := (nontrivial_iff_exists_ne 0).mpr ⟨x, hx⟩
  have nontrivialW : Nontrivial W := (nontrivial_iff_exists_ne 0).mpr ⟨a i₀ x, hax⟩
  have composites : ∀ i j, ∃ z : ℂ,
      (∀ x, b j (a i x) = z • x) ∧ (∀ y, a i (b j y) = z • y) := by
    intro i j
    have comm : Intertwines a b c d ((b j).comp (a i)) ((a i).comp (b j)) := by
      constructor
      · exact fun k x => aba i j k x
      · exact fun k y => bab j i k y
      · intro v
        change b j (a i (c v)) = c (b j (a i v))
        rw [← ca i v, db j (a i v)]
      · intro v
        change a i (b j (d v)) = d (a i (b j v))
        rw [← db j v, ca i (b j v)]
    exact intertwiner_scalar stable comm
  choose z scalarU scalarW using composites
  by_cases h : ∃ i j, z i j ≠ 0
  · obtain ⟨i, j, hij⟩ := h
    have loops := intertwiner_scalar stable (show Intertwines a b c d c d from
      ⟨ca, db, fun _ => rfl, fun _ => rfl⟩)
    exact finrank_one_of_scalar_composites stable scalarU scalarW loops hij hx
  · have hz : ∀ i j, z i j = 0 := fun i j => not_ne_iff.mp (fun hij => h ⟨i, j, hij⟩)
    exfalso
    apply zero_composites_contradict_stability stable ca db _ _ ha₀ hb₀
    · intro i j v
      rw [scalarU, hz, zero_smul]
    · intro i j v
      rw [scalarW, hz, zero_smul]
