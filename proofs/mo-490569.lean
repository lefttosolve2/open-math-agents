import OMAStatements.S_mo_490569
import Mathlib

/-!
# A finite computation of the coarse cotangent dimension

Reduce every element with zero augmentation modulo products using
algebra generation. Projection to the bounded degree range recovers
the intersection with the decomposable subspace. The difference of
the two column ranks follows by rank-nullity of the map to m/m².
-/

namespace OMA.P490569
open OMA.S_mo_490569 Submodule
variable {A ι : Type} [CommRing A] [Algebra ℂ A] (ε : A →ₐ[ℂ] ℂ) (g : ι → A)

lemma prodMem (x y : A) (hx : ε x = 0) (hy : ε y = 0) :
    x*y ∈ decomposable ε := subset_span ⟨x,y,hx,hy,rfl⟩

lemma spanPos (hg : ∀ i, ε (g i) = 0) : span ℂ (Set.range g) ≤ positive ε := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hg i

lemma cover (hg : ∀ i, ε (g i) = 0) (ht : Algebra.adjoin ℂ (Set.range g) = ⊤)
    (x : A) (hx : ε x = 0) : x ∈ span ℂ (Set.range g) ⊔ decomposable ε := by
  let S := span ℂ (Set.range g) ⊔ decomposable ε
  let c := algebraMap ℂ A
  have hv (y : A) : y - c (ε y) ∈ S := by
    have hy : y ∈ Algebra.adjoin ℂ (Set.range g) := by rw [ht]; trivial
    induction hy using Algebra.adjoin_induction with
    | mem y h =>
      obtain ⟨i,rfl⟩ := h
      rw [hg,map_zero,sub_zero]
      exact le_sup_left (b:=decomposable ε) (subset_span (Set.mem_range_self i))
    | algebraMap r =>
      simp [c]
    | add a b _ _ ha hb =>
      rw [map_add,map_add,add_sub_add_comm]
      exact S.add_mem ha hb
    | mul a b _ _ ha hb =>
      have h : (a-c (ε a))*(b-c (ε b)) ∈ decomposable ε :=
        prodMem ε _ _ (by simp [c]) (by simp [c])
      have h1 := S.smul_mem (ε b) ha
      have h2 := S.smul_mem (ε a) hb
      have hh := S.add_mem (S.add_mem h1 h2)
        (show (a-c (ε a))*(b-c (ε b)) ∈ S from (show decomposable ε ≤ S from le_sup_right) h)
      rw [Algebra.smul_def, Algebra.smul_def] at hh
      rw [map_mul,map_mul]
      convert hh using 1
      unfold c
      ring
  simpa [hx] using hv x

end OMA.P490569

namespace OMA.P490569
open OMA.S_mo_490569 Submodule
variable {A ι : Type} [CommRing A] [Algebra ℂ A]

lemma spanProd (g : ι → A) (low : A →ₗ[ℂ] A)
    (x y : A) (hx : x ∈ span ℂ (Set.range g)) (hy : y ∈ span ℂ (Set.range g)) :
    low (x*y) ∈ span ℂ (Set.range fun ij : ι × ι => low (g ij.1*g ij.2)) := by
  let B := span ℂ (Set.range fun ij : ι × ι => low (g ij.1*g ij.2))
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    exact subset_span ⟨(i,j),rfl⟩
  | zero_left y _ => simp
  | zero_right x _ => simp
  | add_left x y z _ _ _ h k => rw [add_mul,map_add]; exact B.add_mem h k
  | add_right x y z _ _ _ h k => rw [mul_add,map_add]; exact B.add_mem h k
  | smul_left r x y _ _ h => rw [smul_mul_assoc,map_smul]; exact B.smul_mem _ h
  | smul_right r x y _ _ h => rw [mul_smul_comm,map_smul]; exact B.smul_mem _ h

end OMA.P490569

open OMA.P490569 OMA.S_mo_490569 Module Submodule

theorem OMA.solution : type_of% @OMA.S_mo_490569.main := by
  intro A ι _ _ _ ε g low hg hgen hfix hl hp hpair W B
  have fw (x : A) (hx : x ∈ W) : low x = x := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hfix i
    | zero => exact map_zero _
    | add x y _ _ h k => rw [map_add,h,k]
    | smul r x _ h => rw [map_smul,h]
  have cut (x : A) (hx : x ∈ decomposable ε) : low x ∈ B := by
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨y,z,hy,hz,rfl⟩ := h
      rw [hp _ _ hy hz]
      exact spanProd g low _ _ (hl y hy) (hl z hz)
    | zero => rw [map_zero]; exact B.zero_mem
    | add x y _ _ h k => rw [map_add]; exact B.add_mem h k
    | smul r x _ h => rw [map_smul]; exact B.smul_mem _ h
  have he : W ⊓ decomposable ε = B := by
    apply le_antisymm
    · intro x h
      exact fw x h.1 ▸ cut x h.2
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      refine ⟨hl _ (by rw [map_mul,hg,zero_mul]),?_⟩
      change low (g i * g j) ∈ decomposable ε
      rcases hpair i j with h|h
      · rw [h]; exact prodMem ε _ _ (hg i) (hg j)
      · rw [h]; exact (decomposable ε).zero_mem
  refine ⟨he,?_⟩
  let D := (decomposable ε).comap (positive ε).subtype
  let f : W →ₗ[ℂ] ((positive ε) ⧸ D) :=
    D.mkQ.comp (Submodule.inclusion (spanPos ε g hg))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := D.mkQ_surjective y
    obtain ⟨u,hu,v,hv,heq⟩ := Submodule.mem_sup.mp (cover ε g hg hgen x.val x.property)
    refine ⟨⟨u,hu⟩,?_⟩
    change D.mkQ ⟨u,_⟩ = D.mkQ x
    rw [eq_comm,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,ker_mkQ]
    change x.val-u ∈ decomposable ε
    rwa [← heq,add_sub_cancel_left]
  have kerf : f.ker = (decomposable ε).comap W.subtype := by
    ext x
    change D.mkQ _ = 0 ↔ x.val ∈ decomposable ε
    rw [← LinearMap.mem_ker,ker_mkQ]
    rfl
  have hB : finrank ℂ B = finrank ℂ f.ker := by
    rw [kerf,← W.finrank_map_subtype_eq,map_comap_subtype,he]
  let _ : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  have hh := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top,← hB] at hh
  exact hh
