import OMAStatements.S_mo_440616
import Mathlib.Tactic

namespace OMA.P_mo_440616

open OMA.S_mo_440616 MvPolynomial

private lemma deriv_eq_sum_pderiv {k : Type*} [CommRing k] {n : ℕ}
    (D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    (f : MvPolynomial (Fin n) k) :
    D f = ∑ i : Fin n, D (X i) * pderiv i f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    simp [MvPolynomial.algebraMap_eq]
  | add p q ihp ihq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, ihp, ihq]
  | mul_X p j ih =>
    have h1 : D (p * X j) = p * D (X j) + X j * D p := by
      simpa [smul_eq_mul, add_comm] using D.leibniz p (X j)
    rw [h1, ih, Finset.mul_sum]
    have h2 : ∀ i : Fin n, pderiv i (p * X j) = p * pderiv i (X j) + X j * pderiv i p := by
      intro i
      simpa [smul_eq_mul, add_comm] using (pderiv i).leibniz p (X j)
    simp_rw [h2, mul_add, Finset.sum_add_distrib]
    have h3 : (∑ i : Fin n, D (X i) * (p * pderiv i (X j))) = p * D (X j) := by
      rw [Finset.sum_eq_single j]
      · simp [pderiv_X]; ring
      · intro i _ hij
        simp [pderiv_X, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h3]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private lemma part1 {k : Type*} [CommRing k] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)) :
    Function.Surjective (derivationToCotangentHom k (MvPolynomial (Fin n) k) I) ↔
      ∀ φ : I.Cotangent →ₗ[MvPolynomial (Fin n) k ⧸ I] MvPolynomial (Fin n) k ⧸ I,
        ∃ v : Fin n → MvPolynomial (Fin n) k ⧸ I,
          ∀ (f : MvPolynomial (Fin n) k) (hf : f ∈ I),
            φ (I.toCotangent ⟨f, hf⟩) =
              ∑ i : Fin n, v i * Ideal.Quotient.mk I (pderiv i f) := by
  constructor
  · intro hsurj φ
    obtain ⟨D, rfl⟩ := hsurj φ
    refine ⟨fun i => Ideal.Quotient.mk I (D (X i)), fun f hf => ?_⟩
    change Ideal.Quotient.mk I (D f) = _
    rw [deriv_eq_sum_pderiv D f, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
  · intro hfac φ
    obtain ⟨v, hv⟩ := hfac φ
    choose u hu using fun i => Ideal.Quotient.mk_surjective (v i)
    let D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) :=
      ∑ i : Fin n, u i • (pderiv i : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    refine ⟨D, ?_⟩
    ext m
    obtain ⟨⟨f, hf⟩, rfl⟩ := I.toCotangent_surjective m
    change Ideal.Quotient.mk I (D f) = φ (I.toCotangent ⟨f, hf⟩)
    rw [hv f hf]
    have hDf : D f = ∑ i : Fin n, u i * pderiv i f := by
      have hsum : ∀ s : Finset (Fin n),
          (∑ i ∈ s, u i • (pderiv i : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))) f =
            ∑ i ∈ s, u i * pderiv i f := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, Derivation.coe_add, Pi.add_apply,
            Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
      exact hsum Finset.univ
    rw [hDf, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hu i]

private noncomputable def cotangentHomOfNZD {R : Type*} [CommRing R] (a : R)
    (ha : ∀ g : R, g * a = 0 → g = 0) :
    (Ideal.span {a}).Cotangent →ₗ[R ⧸ Ideal.span {a}] (R ⧸ Ideal.span {a}) := by
  let I : Ideal R := Ideal.span {a}
  let q : I → R := fun x => Classical.choose (Ideal.mem_span_singleton'.mp x.2)
  have hq : ∀ x : I, q x * a = x.1 := fun x => Classical.choose_spec (Ideal.mem_span_singleton'.mp x.2)
  have huniq : ∀ {u v : R}, u * a = v * a → u = v := by
    intro u v h
    have h0 : (u - v) * a = 0 := by rw [sub_mul, h, sub_self]
    exact sub_eq_zero.mp (ha (u - v) h0)
  let base0 : I →ₗ[R] (R ⧸ I) :=
    { toFun := fun x => Ideal.Quotient.mk I (q x)
      map_add' := fun x y => by
        have h : q (x + y) = q x + q y := huniq (by rw [hq, add_mul, hq, hq]; rfl)
        rw [h, map_add]
      map_smul' := fun r x => by
        have h : q (r • x) = r * q x := huniq (by rw [hq, mul_assoc, hq]; rfl)
        rw [h, map_mul]
        rfl }
  let base : I.Cotangent →ₗ[R] (R ⧸ I) :=
    Ideal.Cotangent.lift base0 fun x y => by
      change Ideal.Quotient.mk I (q ⟨x.1 * y.1, I.mul_mem_left x.1 y.2⟩) = 0
      have h : q ⟨x.1 * y.1, I.mul_mem_left x.1 y.2⟩ = q x * q y * a :=
        huniq (by rw [hq]; exact (calc q x * q y * a * a = (q x * a) * (q y * a) := by ring
          _ = x.1 * y.1 := by rw [hq, hq]).symm)
      rw [h, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton'.mpr ⟨q x * q y, rfl⟩
  exact
    { toFun := base
      map_add' := base.map_add'
      map_smul' := fun c m => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        change base (r • m) = r • base m
        exact base.map_smul r m }

private lemma cotangentHomOfNZD_self {R : Type*} [CommRing R] (a : R)
    (ha : ∀ g : R, g * a = 0 → g = 0) :
    cotangentHomOfNZD a ha ((Ideal.span {a}).toCotangent ⟨a, Ideal.subset_span rfl⟩) = 1 := by
  change Ideal.Quotient.mk (Ideal.span {a})
      (Classical.choose (Ideal.mem_span_singleton'.mp (Ideal.subset_span rfl : a ∈ Ideal.span {a}))) = 1
  have hspec := Classical.choose_spec (Ideal.mem_span_singleton'.mp (Ideal.subset_span rfl : a ∈ Ideal.span {a}))
  have h1 : Classical.choose (Ideal.mem_span_singleton'.mp (Ideal.subset_span rfl : a ∈ Ideal.span {a})) = 1 := by
    apply sub_eq_zero.mp
    apply ha
    rw [sub_mul, hspec, one_mul, sub_self]
  rw [h1, map_one]

private lemma part2 {k : Type*} [CommRing k] (n : ℕ) (f : MvPolynomial (Fin n) k)
    (hf_nzd : ∀ g : MvPolynomial (Fin n) k, g * f = 0 → g = 0) :
    let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {f}
    Function.Surjective (derivationToCotangentHom k (MvPolynomial (Fin n) k) I) ↔
      I ⊔ Ideal.span (Set.range (fun i : Fin n => pderiv i f)) = ⊤ := by
  intro I
  rw [part1 n I]
  constructor
  · intro hfac
    obtain ⟨v, hv⟩ := hfac (cotangentHomOfNZD f hf_nzd)
    have h1 := hv f (Ideal.subset_span rfl)
    rw [cotangentHomOfNZD_self f hf_nzd] at h1
    choose u hu using fun i => Ideal.Quotient.mk_surjective (v i)
    have hmem : (1 : MvPolynomial (Fin n) k) - ∑ i : Fin n, u i * pderiv i f ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_sum, h1]
      have hsum : (∑ i : Fin n, Ideal.Quotient.mk I (u i * pderiv i f)) =
          ∑ i : Fin n, v i * Ideal.Quotient.mk I (pderiv i f) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul, hu i]
      rw [hsum, sub_self]
    rw [eq_top_iff]
    intro x _
    have h1top : (1 : MvPolynomial (Fin n) k) ∈ I ⊔ Ideal.span (Set.range (fun i : Fin n => pderiv i f)) := by
      have hsum_mem : (∑ i : Fin n, u i * pderiv i f) ∈
          Ideal.span (Set.range (fun i : Fin n => pderiv i f)) := by
        apply Submodule.sum_mem
        intro i _
        exact Ideal.mul_mem_left _ (u i) (Ideal.subset_span ⟨i, rfl⟩)
      have hadd := Submodule.add_mem (I ⊔ Ideal.span (Set.range (fun i : Fin n => pderiv i f)))
        (Submodule.mem_sup_left hmem) (Submodule.mem_sup_right hsum_mem)
      simpa using hadd
    simpa using Ideal.mul_mem_left _ x h1top
  · intro htop φ
    have h1mem : (1 : MvPolynomial (Fin n) k) ∈ I ⊔ Ideal.span (Set.range (fun i : Fin n => pderiv i f)) := by
      rw [htop]; trivial
    rw [Submodule.mem_sup] at h1mem
    obtain ⟨q, hq, r, hr, hqr⟩ := h1mem
    have hr' : ∃ u : Fin n → MvPolynomial (Fin n) k, r = ∑ i : Fin n, u i * pderiv i f := by
      clear hqr
      induction hr using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨j, rfl⟩
        classical
        refine ⟨fun i => if i = j then 1 else 0, ?_⟩
        simp
      | zero => exact ⟨fun _ => 0, by simp⟩
      | add x y _ _ ihx ihy =>
        rcases ihx with ⟨ux, rfl⟩
        rcases ihy with ⟨uy, rfl⟩
        exact ⟨fun i => ux i + uy i, by simp [add_mul, Finset.sum_add_distrib]⟩
      | smul s x _ ihx =>
        rcases ihx with ⟨ux, rfl⟩
        exact ⟨fun i => s * ux i, by simp [smul_eq_mul, Finset.mul_sum, mul_assoc]⟩
    obtain ⟨u, rfl⟩ := hr'
    set c := φ (I.toCotangent ⟨f, Ideal.subset_span rfl⟩)
    refine ⟨fun i => c * Ideal.Quotient.mk I (u i), fun h hh => ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hh
    have hcot : I.toCotangent ⟨g * f, hh⟩ = Ideal.Quotient.mk I g • I.toCotangent ⟨f, Ideal.subset_span rfl⟩ := by
      change I.toCotangent (g • ⟨f, Ideal.subset_span rfl⟩) = g • I.toCotangent ⟨f, Ideal.subset_span rfl⟩
      exact (I.toCotangent).map_smul g ⟨f, Ideal.subset_span rfl⟩
    rw [hcot, map_smul, smul_eq_mul]
    have hmk_f : Ideal.Quotient.mk I f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hmk_sum : (∑ i : Fin n, Ideal.Quotient.mk I (u i) * Ideal.Quotient.mk I (pderiv i f)) = 1 := by
      have hmk := congrArg (Ideal.Quotient.mk I) hqr
      rw [map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add, map_sum] at hmk
      simpa [map_mul] using hmk
    have hrhs : (∑ i : Fin n, c * Ideal.Quotient.mk I (u i) * Ideal.Quotient.mk I (pderiv i (g * f))) =
        Ideal.Quotient.mk I g * c *
          (∑ i : Fin n, Ideal.Quotient.mk I (u i) * Ideal.Quotient.mk I (pderiv i f)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hleib : pderiv i (g * f) = g * pderiv i f + f * pderiv i g := by
        simpa [smul_eq_mul, add_comm] using (pderiv i).leibniz g f
      rw [hleib, map_add, map_mul, map_mul, hmk_f, zero_mul, add_zero]
      ring
    rw [hrhs, hmk_sum, mul_one]

private lemma not_surj_powerSeries (k : Type*) [CommRing k] [Algebra k (PowerSeries ℚ)] :
    ¬ Function.Surjective
        (derivationToCotangentHom k (PowerSeries ℚ) (Ideal.span {(PowerSeries.X : PowerSeries ℚ) ^ 2})) := by
  intro hsurj
  let a : PowerSeries ℚ := PowerSeries.X ^ 2
  have ha_ne : a ≠ 0 := pow_ne_zero 2 PowerSeries.X_ne_zero
  have ha_nzd : ∀ g : PowerSeries ℚ, g * a = 0 → g = 0 := fun g hg =>
    (mul_eq_zero.mp hg).resolve_right ha_ne
  obtain ⟨D, hD⟩ := hsurj (cotangentHomOfNZD a ha_nzd)
  have heval := congrArg (fun f => f ((Ideal.span {a}).toCotangent ⟨a, Ideal.subset_span rfl⟩)) hD
  rw [cotangentHomOfNZD_self a ha_nzd] at heval
  change Ideal.Quotient.mk (Ideal.span {a}) (D a) = 1 at heval
  have hDa : D a = 2 * PowerSeries.X * D PowerSeries.X := by
    have h := D.leibniz (PowerSeries.X : PowerSeries ℚ) (PowerSeries.X : PowerSeries ℚ)
    change D (PowerSeries.X ^ 2) = _
    rw [sq, h]
    simp [smul_eq_mul]
    ring
  have hmem : D a - 1 ∈ Ideal.span {a} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, heval, map_one, sub_self]
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  have hcc := congrArg (PowerSeries.constantCoeff) hr
  rw [hDa] at hcc
  simp [a, map_sub, map_mul, map_pow, map_one, PowerSeries.constantCoeff_X] at hcc

private lemma part3 :
    ∃ (R_loc : Type) (_ : CommRing R_loc) (_ : IsRegularLocalRing R_loc) (_ : Algebra ℚ R_loc)
      (a : R_loc),
      RingTheory.Sequence.IsRegular R_loc [a] ∧
        ¬ Function.Surjective (derivationToCotangentHom ℤ R_loc (Ideal.span {a})) ∧
        ¬ Function.Surjective (derivationToCotangentHom ℚ R_loc (Ideal.span {a})) := by
  refine ⟨PowerSeries ℚ, inferInstance, inferInstance, inferInstance, PowerSeries.X ^ 2, ?_,
    @not_surj_powerSeries ℤ _ (Ring.toIntAlgebra (PowerSeries ℚ)), not_surj_powerSeries ℚ⟩
  rw [RingTheory.Sequence.isRegular_iff]
  constructor
  · rw [RingTheory.Sequence.isWeaklyRegular_iff]
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    change IsSMulRegular (PowerSeries ℚ ⧸ (Ideal.ofList ([] : List (PowerSeries ℚ)) • (⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ)))) (PowerSeries.X ^ 2)
    intro x y hxy
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hsub : (PowerSeries.X : PowerSeries ℚ) ^ 2 • (u - v) ∈
        Ideal.ofList ([] : List (PowerSeries ℚ)) • (⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ)) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_sub, smul_sub, sub_eq_zero]
      exact hxy
    have hbot : Ideal.ofList ([] : List (PowerSeries ℚ)) • (⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ)) = ⊥ := by
      simp [Ideal.ofList]
    rw [hbot, Submodule.mem_bot, smul_eq_mul] at hsub
    have huv : u - v = 0 := (mul_eq_zero.mp hsub).resolve_left (pow_ne_zero 2 PowerSeries.X_ne_zero)
    rw [sub_eq_zero.mp huv]
  · intro htop
    have h1 : (1 : PowerSeries ℚ) ∈ Ideal.ofList ([PowerSeries.X ^ 2] : List (PowerSeries ℚ)) • (⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ)) := by
      rw [← htop]; trivial
    have hspan : Ideal.ofList ([PowerSeries.X ^ 2] : List (PowerSeries ℚ)) • (⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ)) =
        Ideal.span ({PowerSeries.X ^ 2} : Set (PowerSeries ℚ)) := by
      simp [Ideal.ofList]
    rw [hspan] at h1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
    have hcc := congrArg PowerSeries.constantCoeff hr
    simp [map_mul, map_pow, map_one, PowerSeries.constantCoeff_X] at hcc

private lemma part4 {k : Type*} [CommRing k] (n : ℕ) (S : Set (Fin n)) :
    let I : Ideal (MvPolynomial (Fin n) k) :=
      Ideal.span ((fun i : Fin n => MvPolynomial.X i) '' S)
    Function.Surjective (derivationToCotangentHom k (MvPolynomial (Fin n) k) I) := by
  classical
  intro I
  rw [part1 n I]
  intro φ
  let v : Fin n → MvPolynomial (Fin n) k ⧸ I := fun i =>
    if hi : i ∈ S then φ (I.toCotangent ⟨X i, Ideal.subset_span ⟨i, hi, rfl⟩⟩) else 0
  refine ⟨v, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, hj, rfl⟩
    rw [Finset.sum_eq_single j]
    · simp [v, hj, pderiv_X]
    · intro i _ hij
      simp [pderiv_X, hij]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  | zero =>
    change φ (I.toCotangent 0) = _
    simp
  | add x y hx hy ihx ihy =>
    have hcot : I.toCotangent ⟨x + y, I.add_mem hx hy⟩ =
        I.toCotangent ⟨x, hx⟩ + I.toCotangent ⟨y, hy⟩ := by
      exact (I.toCotangent).map_add ⟨x, hx⟩ ⟨y, hy⟩
    rw [hcot, map_add, ihx, ihy, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_add, map_add, mul_add]
  | smul r x hx ihx =>
    have hcot : I.toCotangent ⟨r • x, I.smul_mem r hx⟩ =
        Ideal.Quotient.mk I r • I.toCotangent ⟨x, hx⟩ := by
      change I.toCotangent (r • ⟨x, hx⟩) = r • I.toCotangent ⟨x, hx⟩
      exact (I.toCotangent).map_smul r ⟨x, hx⟩
    rw [hcot, map_smul, smul_eq_mul, ihx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hleib : pderiv i (r • x) = r * pderiv i x + x * pderiv i r := by
      simpa [smul_eq_mul, add_comm] using (pderiv i).leibniz r x
    rw [hleib, map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_mul, add_zero]
    ring

lemma main_proof : type_of% @OMA.S_mo_440616.main :=
  ⟨@part1, @part2, part3, @part4⟩

end OMA.P_mo_440616

theorem OMA.solution : type_of% @OMA.S_mo_440616.main :=
  OMA.P_mo_440616.main_proof
