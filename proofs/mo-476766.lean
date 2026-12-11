import OMAStatements.S_mo_476766
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

open scoped BigOperators
open OMA.S_mo_476766

namespace OMA.Mo476766Helper

private theorem zeros_span {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (s : Set R) (y : R →ₐ[K] K) :
    y ∈ zeroLocus (Ideal.span s) ↔ ∀ f ∈ s, y f = 0 := by
  constructor
  · intro hy f hf
    exact hy f (Ideal.subset_span hf)
  · intro hy
    have h : Ideal.span s ≤ RingHom.ker y.toRingHom :=
      Ideal.span_le.mpr fun f hf => RingHom.mem_ker.mpr (hy f hf)
    exact fun f hf => RingHom.mem_ker.mp (h hf)

private theorem zeros_sup {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (I J : Ideal R) (y : R →ₐ[K] K) :
    y ∈ zeroLocus (I ⊔ J) ↔ y ∈ zeroLocus I ∧ y ∈ zeroLocus J := by
  change (I ⊔ J ≤ RingHom.ker y.toRingHom) ↔
    I ≤ RingHom.ker y.toRingHom ∧ J ≤ RingHom.ker y.toRingHom
  exact sup_le_iff

private theorem elimination (K G R H T : Type) [Field K] [Group G]
    [CommRing R] [Algebra K R] [CommRing H] [Algebra K H] [CommRing T] [Algebra K T]
    (A : AlgAction K G R) (x : R →ₐ[K] K)
    (psi : R →ₐ[K] H) (evalG : G → (H →ₐ[K] K))
    (ι₁ : H →ₐ[K] T) (ι₂ : R →ₐ[K] T) (μ : T →ₐ[K] H)
    (h₁ : ∀ u : H, μ (ι₁ u) = u) (h₂ : ∀ f : R, μ (ι₂ f) = psi f)
    (he : ∀ (g : G) (f : R), evalG g (psi f) = ptAct A g x f) :
    Ideal.comap ι₂.toRingHom (graphIdeal ι₁ ι₂ psi) = RingHom.ker psi.toRingHom ∧
    ((∀ u : H, (∀ g : G, evalG g u = 0) → u = 0) →
      RingHom.ker psi.toRingHom = vanishingIdeal (orbit A x) ∧
      zeroLocus (RingHom.ker psi.toRingHom) = zariskiClosure (orbit A x)) := by
  have hgraph : graphIdeal ι₁ ι₂ psi ≤ RingHom.ker μ.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    exact RingHom.mem_ker.mpr (show μ (ι₂ f - ι₁ (psi f)) = 0 by
      rw [map_sub, h₁, h₂, sub_self])
  constructor
  · ext f
    change ι₂ f ∈ graphIdeal ι₁ ι₂ psi ↔ psi f = 0
    constructor
    · intro hf
      exact (h₂ f).symm.trans (RingHom.mem_ker.mp (hgraph hf))
    · intro hf
      have hm : ι₂ f - ι₁ (psi f) ∈ graphIdeal ι₁ ι₂ psi :=
        Ideal.subset_span ⟨f, rfl⟩
      simpa [hf] using hm
  · intro hd
    have hk : RingHom.ker psi.toRingHom = vanishingIdeal (orbit A x) := by
      ext f
      change psi f = 0 ↔ ∀ y ∈ orbit A x, y f = 0
      constructor
      · rintro hf _ ⟨g, rfl⟩
        rw [← he, hf, map_zero]
      · intro hf
        exact hd _ fun g => (he g f).trans (hf _ ⟨g, rfl⟩)
    exact ⟨hk, by rw [hk]; rfl⟩

private theorem act_comp {K G R : Type*} [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (g k : G) (y : R →ₐ[K] K) :
    ptAct A g (ptAct A k y) = ptAct A (g * k) y := by
  ext f
  change y (A.act k⁻¹ (A.act g⁻¹ f)) = y (A.act (g * k)⁻¹ f)
  rw [mul_inv_rev, A.act_mul]

private theorem orbit_subset_closure {K G R : Type*}
    [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (x : R →ₐ[K] K) :
    orbit A x ⊆ zariskiClosure (orbit A x) :=
  fun _ hy _ hf => hf _ hy

private theorem boundary (K G R : Type) [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (x : R →ₐ[K] K) (h : R)
    (hn : ∃ g₀ : G, ptAct A g₀ x h ≠ 0)
    (ho : basicOpen h ∩ zariskiClosure (orbit A x) ⊆ orbit A x) :
    zeroLocus (boundaryIdeal A x h) = orbitBoundary A x ∧
    (orbit A x = zariskiClosure (orbit A x) ↔ zeroLocus (K := K) (boundaryIdeal A x h) = ∅) ∧
    ((1 : R) ∈ boundaryIdeal A x h → orbit A x = zariskiClosure (orbit A x)) := by
  obtain ⟨g₀, hg₀⟩ := hn
  have move (g : G) {y : R →ₐ[K] K} (hy : y ∈ orbit A x) : ptAct A g y ∈ orbit A x := by
    obtain ⟨k, rfl⟩ := hy
    exact ⟨g * k, (act_comp A g k x).symm⟩
  have stable (g : G) {y : R →ₐ[K] K} (hy : y ∈ zariskiClosure (orbit A x)) :
      ptAct A g y ∈ zariskiClosure (orbit A x) := by
    intro f hf
    apply hy
    intro z hz
    exact hf _ (move g hz)
  have heq : zeroLocus (boundaryIdeal A x h) = orbitBoundary A x := by
    ext y
    rw [boundaryIdeal, zeros_sup, orbitIdeal, zeros_span]
    change (y ∈ zariskiClosure (orbit A x) ∧
      ∀ f ∈ {r | ∃ g : G, r = A.act g h}, y f = 0) ↔
      y ∈ zariskiClosure (orbit A x) ∧ y ∉ orbit A x
    constructor
    · rintro ⟨hy, hz⟩
      refine ⟨hy, ?_⟩
      rintro ⟨k, rfl⟩
      have he := hz _ ⟨(g₀ * k⁻¹)⁻¹, rfl⟩
      change ptAct A (g₀ * k⁻¹) (ptAct A k x) h = 0 at he
      rw [act_comp, mul_assoc, inv_mul_cancel, mul_one] at he
      exact hg₀ he
    · rintro ⟨hy, hn⟩
      refine ⟨hy, ?_⟩
      rintro f ⟨g, rfl⟩
      by_contra hf
      have hm : ptAct A g⁻¹ y ∈ orbit A x :=
        ho ⟨by simpa [basicOpen, ptAct] using hf, stable _ hy⟩
      have hb := move g hm
      rw [act_comp, mul_inv_cancel] at hb
      have hunit : ptAct A 1 y = y := by
        ext f
        change y (A.act (1 : G)⁻¹ f) = y f
        rw [inv_one, A.act_one]
      rw [hunit] at hb
      exact hn hb
  have hc : orbit A x = zariskiClosure (orbit A x) ↔
      zeroLocus (K := K) (boundaryIdeal A x h) = ∅ := by
    rw [heq]
    constructor
    · intro hcl
      unfold orbitBoundary
      rw [← hcl, Set.diff_self]
    · intro hempty
      apply Set.Subset.antisymm (orbit_subset_closure A x)
      intro y hy
      by_contra hn
      have hm : y ∈ orbitBoundary A x := ⟨hy, hn⟩
      rw [hempty] at hm
      exact hm
  refine ⟨heq, hc, fun h1 => hc.mpr ?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact one_ne_zero ((map_one y).symm.trans (hy 1 h1))

private theorem coefficients (K G R : Type) [Field K] [Group G] [CommRing R] [Algebra K R]
    (A : AlgAction K G R) (x : R →ₐ[K] K) (h : R)
    (m : ℕ) (c : Fin m → G → K) (f : Fin m → R)
    (hn : ∃ g₀ : G, ptAct A g₀ x h ≠ 0)
    (ho : basicOpen h ∩ zariskiClosure (orbit A x) ⊆ orbit A x)
    (hli : LinIndepFun c)
    (hex : ∀ g : G, A.act g h = ∑ i : Fin m, c i g • f i) :
    orbitIdeal A h = Ideal.span (Set.range f) ∧
    coactionBoundaryIdeal (vanishingIdeal (orbit A x)) f = boundaryIdeal A x h ∧
    zeroLocus (coactionBoundaryIdeal (vanishingIdeal (orbit A x)) f) = orbitBoundary A x := by
  have heq : orbitIdeal A h = Ideal.span (Set.range f) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨g, rfl⟩
      rw [hex]
      apply Submodule.sum_mem
      intro i _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      let J := orbitIdeal A h
      let q := Ideal.Quotient.mkₐ K J
      by_contra hi
      have hqi : q (f i) ≠ 0 := fun hz => hi (Ideal.Quotient.eq_zero_iff_mem.mp hz)
      obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K hqi
      let L := l.comp q.toLinearMap
      have hz (g : G) : L (A.act g h) = 0 := by
        change l (q (A.act g h)) = 0
        have hmem : A.act g h ∈ J := Ideal.subset_span ⟨g, rfl⟩
        rw [show q (A.act g h) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
      apply hl
      apply hli (fun j => L (f j)) _ i
      intro g
      simpa [hex, map_sum, map_smul, smul_eq_mul, mul_comm] using hz g
  have hb : coactionBoundaryIdeal (vanishingIdeal (orbit A x)) f = boundaryIdeal A x h := by
    simp only [coactionBoundaryIdeal, boundaryIdeal, heq]
  exact ⟨heq, hb, hb ▸ (boundary K G R A x h hn ho).1⟩

open MvPolynomial

private theorem point_zero {K : Type} [Field K] (u v : K) :
    pt2 u v (X 0) = u := by simp [pt2]

private theorem point_one {K : Type} [Field K] (u v : K) :
    pt2 u v (X 1) = v := by simp [pt2]

private theorem point_ext {K : Type} [Field K]
    {y z : MvPolynomial (Fin 2) K →ₐ[K] K}
    (h₀ : y (X 0) = z (X 0)) (h₁ : y (X 1) = z (X 1)) : y = z := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem gm_point {K : Type} [Field K] (t : Kˣ) (u v : K) :
    ptAct (gmAct K) t (pt2 u v) = pt2 ((t : K) * u) (((t⁻¹ : Kˣ) : K) * v) := by
  apply point_ext
  · simp [ptAct, gmAct, ← MvPolynomial.algebraMap_eq, point_zero]
  · simp [ptAct, gmAct, ← MvPolynomial.algebraMap_eq, point_one]

private theorem sl_translate_zero {K : Type} [Field K] (g : SL2 K) :
    (sl2Act K).act g (X 0) = C g.d * X 0 - C g.b * X 1 := by
  simp [sl2Act]

private theorem sl_point {K : Type} [Field K] (g : SL2 K) :
    ptAct (sl2Act K) g (pt2 1 0) = pt2 g.a g.c := by
  apply point_ext
  · change pt2 (1 : K) 0 ((sl2Act K).act g⁻¹ (X 0)) = _
    rw [sl_translate_zero]
    simp [← MvPolynomial.algebraMap_eq, point_zero, point_one]
    rfl
  · change pt2 (1 : K) 0 ((sl2Act K).act g⁻¹ (X 1)) = _
    simp [sl2Act, ← MvPolynomial.algebraMap_eq, point_zero, point_one]
    change -(-g.c) = g.c
    exact neg_neg _

private theorem axis_origin {K : Type} [Field K] [Infinite K]
    (S : Set (MvPolynomial (Fin 2) K →ₐ[K] K))
    (hS : ∀ u : K, u ≠ 0 → pt2 u 0 ∈ S) :
    pt2 0 0 ∈ zariskiClosure S := by
  intro f hf
  let F : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)
  have he (u : K) : (Polynomial.aeval u).comp F = pt2 u 0 := by
    apply point_ext
    · simp [F, point_zero]
    · simp [F, point_one]
  have hev (u : K) : (F f).eval u = pt2 u 0 f := by
    have hu := AlgHom.congr_fun (he u) f
    change Polynomial.aeval u (F f) = pt2 u 0 f at hu
    rw [← hu]
    rfl
  have hall : Set.Infinite {u : K | (Polynomial.X * F f).IsRoot u} := by
    apply Set.infinite_univ.mono
    intro u _
    change (Polynomial.X * F f).eval u = 0
    rw [Polynomial.eval_mul, Polynomial.eval_X, hev]
    by_cases hu : u = 0
    · simp [hu]
    · rw [hf _ (hS u hu), mul_zero]
  have hp := Polynomial.eq_zero_of_infinite_isRoot _ hall
  have hz : F f = 0 := (mul_eq_zero.mp hp).resolve_left Polynomial.X_ne_zero
  rw [← hev, hz, Polynomial.eval_zero]

private theorem zeros_original {K : Type} [Field K] :
    zeroLocus (K := K) (Ideal.span (Set.range ![(X 0 : MvPolynomial (Fin 2) K), X 1])) =
      {pt2 0 0} := by
  ext y
  rw [zeros_span, Set.mem_singleton_iff]
  constructor
  · intro hy
    apply point_ext
    · rw [point_zero]
      exact hy _ ⟨0, by simp⟩
    · rw [point_one]
      exact hy _ ⟨1, by simp⟩
  · rintro rfl _ ⟨i, rfl⟩
    fin_cases i
    · exact point_zero _ _
    · exact point_one _ _

private theorem gm_closed (K : Type) [Field K] :
    let I_clos : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X 0 * X 1 - 1}
    let J_alg := coactionBoundaryIdeal I_clos ![X 0]
    (1 : MvPolynomial (Fin 2) K) ∈ J_alg ∧
    zeroLocus (K := K) J_alg = ∅ ∧
    orbitBoundary (gmAct K) (pt2 1 1) = ∅ ∧
    orbit (gmAct K) (pt2 1 1) = zariskiClosure (orbit (gmAct K) (pt2 1 1)) := by
  dsimp only
  let J := coactionBoundaryIdeal (Ideal.span {(X 0 * X 1 - 1 : MvPolynomial (Fin 2) K)}) ![X 0]
  have hm₀ : X 0 ∈ J := Submodule.mem_sup_right (Ideal.subset_span ⟨0, by simp⟩)
  have hm₁ : X 0 * X 1 - 1 ∈ J := Submodule.mem_sup_left (Ideal.subset_span (by simp))
  have hone : (1 : MvPolynomial (Fin 2) K) ∈ J := by
    have hm := J.sub_mem (J.mul_mem_right (X 1) hm₀) hm₁
    simpa using hm
  have hvan : X 0 * X 1 - 1 ∈ vanishingIdeal (orbit (gmAct K) (pt2 1 1)) := by
    rintro y ⟨g, rfl⟩
    rw [gm_point, map_sub, map_mul, point_zero, point_one, map_one]
    simp
  have hcl : orbit (gmAct K) (pt2 1 1) = zariskiClosure (orbit (gmAct K) (pt2 1 1)) := by
    apply Set.Subset.antisymm (orbit_subset_closure _ _)
    intro y hy
    have hm := hy _ hvan
    rw [map_sub, map_mul, map_one, sub_eq_zero] at hm
    have hn : y (X 0) ≠ 0 := by
      intro hz
      simp [hz] at hm
    refine ⟨Units.mk0 _ hn, ?_⟩
    rw [gm_point]
    apply point_ext
    · simp [point_zero]
    · rw [point_one, mul_one, Units.val_inv_eq_inv_val, Units.val_mk0]
      exact inv_eq_of_mul_eq_one_right hm
  refine ⟨hone, Set.eq_empty_iff_forall_notMem.mpr ?_, ?_, hcl⟩
  · intro y hy
    exact one_ne_zero ((map_one y).symm.trans (hy 1 hone))
  · simp [orbitBoundary, ← hcl]

private theorem gm_axis (K : Type) [Field K] [Infinite K] :
    let I_clos : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X 1}
    let J_alg := coactionBoundaryIdeal I_clos ![X 0]
    zeroLocus (K := K) J_alg = {pt2 0 0} ∧
    orbitBoundary (gmAct K) (pt2 1 0) = {pt2 0 0} ∧
    orbit (gmAct K) (pt2 1 0) ≠ zariskiClosure (orbit (gmAct K) (pt2 1 0)) := by
  dsimp only
  let S := orbit (gmAct K) (pt2 1 0)
  have hS (u : K) (hu : u ≠ 0) : pt2 u 0 ∈ S := by
    refine ⟨Units.mk0 u hu, ?_⟩
    simp [gm_point]
  have hy₀ : pt2 0 0 ∈ zariskiClosure S := axis_origin S hS
  have hn₀ : pt2 0 0 ∉ S := by
    rintro ⟨g, hg⟩
    have he := AlgHom.congr_fun hg (X 0)
    rw [gm_point, point_zero, point_zero, mul_one] at he
    exact g.ne_zero he
  have hv : X 1 ∈ vanishingIdeal S := by
    rintro y ⟨g, rfl⟩
    rw [gm_point, point_one, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · ext y
    rw [coactionBoundaryIdeal, zeros_sup, zeros_span, zeros_span, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hy₁, hy₀⟩
      apply point_ext
      · rw [point_zero]
        exact hy₀ _ ⟨0, by simp⟩
      · rw [point_one]
        exact hy₁ _ (by simp)
    · rintro rfl
      constructor
      · intro f hf
        rw [Set.mem_singleton_iff.mp hf, point_one]
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        exact point_zero _ _
  · ext y
    rw [Set.mem_singleton_iff]
    change (y ∈ zariskiClosure S ∧ y ∉ S) ↔ _
    constructor
    · rintro ⟨hy, hn⟩
      have hy₁ := hy _ hv
      have hy₀' : y (X 0) = 0 := by
        by_contra hz
        apply hn
        convert hS (y (X 0)) hz using 1
        apply point_ext
        · rw [point_zero]
        · rwa [point_one]
      exact point_ext (by rw [point_zero]; exact hy₀') (by rw [point_one]; exact hy₁)
    · rintro rfl
      exact ⟨hy₀, hn₀⟩
  · intro he
    apply hn₀
    change S = zariskiClosure S at he
    rw [he]
    exact hy₀

private theorem sl_nonzero (K : Type) [Field K] [Infinite K] :
    let x₀ := pt2 (K := K) 1 0
    let J_alg := coactionBoundaryIdeal (vanishingIdeal (orbit (sl2Act K) x₀))
      ![X 0, X 1]
    J_alg = boundaryIdeal (sl2Act K) x₀ (X 0) ∧
    zeroLocus (K := K) J_alg = {pt2 0 0} ∧
    orbitBoundary (sl2Act K) x₀ = {pt2 0 0} := by
  dsimp only
  let S := orbit (sl2Act K) (pt2 1 0)
  have horbit (u v : K) (h : u ≠ 0 ∨ v ≠ 0) : pt2 u v ∈ S := by
    by_cases hu : u = 0
    · have hv := h.resolve_left (fun hn => hn hu)
      refine ⟨⟨u, -v⁻¹, v, 0, by simp [hv]⟩, ?_⟩
      rw [sl_point]
    · refine ⟨⟨u, 0, v, u⁻¹, by simp [hu]⟩, ?_⟩
      rw [sl_point]
  have hy₀ : pt2 0 0 ∈ zariskiClosure S := axis_origin S fun u hu => horbit u 0 (Or.inl hu)
  have hn₀ : pt2 0 0 ∉ S := by
    rintro ⟨g, hg⟩
    rw [sl_point] at hg
    have ha := AlgHom.congr_fun hg (X 0)
    have hc := AlgHom.congr_fun hg (X 1)
    rw [point_zero, point_zero] at ha
    rw [point_one, point_one] at hc
    have hd := g.det_one
    simp [ha, hc] at hd
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span (Set.range ![X 0, X 1])
  have hi₀ : X 0 ∈ I := Ideal.subset_span ⟨0, by simp⟩
  have hi₁ : X 1 ∈ I := Ideal.subset_span ⟨1, by simp⟩
  have hI : I = orbitIdeal (sl2Act K) (X 0) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change X 0 ∈ orbitIdeal (sl2Act K) (X 0)
        exact Ideal.subset_span ⟨1, ((sl2Act K).act_one _).symm⟩
      · change X 1 ∈ orbitIdeal (sl2Act K) (X 0)
        let g : SL2 K := ⟨0, -1, 1, 0, by simp⟩
        apply Ideal.subset_span
        exact ⟨g, by simp [sl_translate_zero, g]⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨g, rfl⟩
      rw [sl_translate_zero]
      exact I.sub_mem (I.mul_mem_left _ hi₀) (I.mul_mem_left _ hi₁)
  refine ⟨congrArg (fun J => vanishingIdeal S ⊔ J) hI, ?_, ?_⟩
  · ext y
    rw [coactionBoundaryIdeal, zeros_sup]
    change (y ∈ zariskiClosure S ∧ y ∈ zeroLocus I) ↔ y ∈ {pt2 0 0}
    rw [show zeroLocus I = {pt2 0 0} from zeros_original, Set.mem_singleton_iff]
    exact ⟨And.right, fun hy => ⟨hy ▸ hy₀, hy⟩⟩
  · ext y
    rw [Set.mem_singleton_iff]
    change (y ∈ zariskiClosure S ∧ y ∉ S) ↔ _
    constructor
    · rintro ⟨_, hn⟩
      have he : pt2 (y (X 0)) (y (X 1)) = y := point_ext (point_zero _ _) (point_one _ _)
      have hz : ¬ (y (X 0) ≠ 0 ∨ y (X 1) ≠ 0) := fun h => hn (he ▸ horbit _ _ h)
      push Not at hz
      exact point_ext (by simpa [point_zero] using hz.1) (by simpa [point_one] using hz.2)
    · rintro rfl
      exact ⟨hy₀, hn₀⟩

end OMA.Mo476766Helper

open OMA.Mo476766Helper in
theorem OMA.solution : type_of% @OMA.S_mo_476766.main :=
  ⟨elimination, boundary, coefficients, gm_closed, gm_axis, sl_nonzero⟩
