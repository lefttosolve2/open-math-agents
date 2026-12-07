import OMAStatements.S_mo_377840

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace OMA_Helpers

universe u

variable {R : Type u} [CommRing R] {ι : Type u}

/- The first Cech cocycles are represented by numerators with a common denominator exponent. -/
def IsCocycle {M : Type u} [AddCommGroup M] [Module R M]
    (f : ι → R) (n : ℕ) (z : ι → ι → M) : Prop :=
  ∀ i j k, f i ^ n • z j k - f j ^ n • z i k + f k ^ n • z i j = 0

def IsCoboundary {M : Type u} [AddCommGroup M] [Module R M]
    (f : ι → R) (n : ℕ) (z : ι → ι → M) : Prop :=
  ∃ (m : ℕ) (v : ι → M), ∀ i j,
    (f i ^ m * f j ^ m) • z i j = f i ^ (n + m) • v j - f j ^ (n + m) • v i

def CechVanishes (f : ι → R) (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (n : ℕ) (z : ι → ι → M), IsCocycle f n z → IsCoboundary f n z

/- Each column represents the same partition of unity in the corresponding localization. -/
def AffineCertificate [Fintype ι] (f g : ι → R) : Prop :=
  ∃ (e : ℕ) (b : ι → ι → R),
    (∀ j, (∑ i, g i * b i j) = f j ^ e) ∧
    ∀ i j k, f k ^ e * b i j = f j ^ e * b i k

lemma cert_map [Fintype ι] {S : Type u} [CommRing S] (p : R →+* S)
    {f g : ι → R} (h : AffineCertificate f g) : AffineCertificate (p ∘ f) (p ∘ g) := by
  obtain ⟨e, b, hs, hc⟩ := h
  exact ⟨e, fun i j => p (b i j), fun j => by simpa using congrArg p (hs j),
    fun i j k => by simpa using congrArg p (hc i j k)⟩

lemma vanishes_of_cert [Fintype ι] {M : Type u} [AddCommGroup M] [Module R M]
    (f : ι → R) (h : ∀ n : ℕ, AffineCertificate f (fun i => f i ^ n)) : CechVanishes f M := by
  intro n z hz
  obtain ⟨e, b, hs, hc⟩ := h n
  refine ⟨e, fun j => ∑ i, b i j • z i j, fun j k => ?_⟩
  have he (i : ι) : f i ^ n • z j k = f j ^ n • z i k - f k ^ n • z i j := by
    have := hz i j k
    abel_nf at this ⊢
    rw [← sub_eq_zero]
    abel_nf
    exact this
  calc
    _ = (f k ^ e * (∑ i, f i ^ n * b i j)) • z j k := by rw [hs, mul_comm]
    _ = ∑ i, (f k ^ e * b i j) • (f i ^ n • z j k) := by
      simp only [Finset.mul_sum, Finset.sum_smul, smul_smul]
      congr 1
      funext i
      congr 1
      ring
    _ = _ := by
      simp only [he, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, pow_add]
      apply congrArg₂ (· - ·)
      · apply Finset.sum_congr rfl
        intro i _
        rw [hc i j k]
        congr 1
        ring
      · apply Finset.sum_congr rfl
        intro i _
        congr 1
        ring

lemma cert_of_vanishes [Fintype ι] [IsNoetherianRing R] (f : ι → R)
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], CechVanishes f M) :
    AffineCertificate f f := by
  classical
  let l : (ι → R) →ₗ[R] R := ∑ i, f i • LinearMap.proj i
  let v (i : ι) : ι → R := Pi.single i 1
  have hv (i : ι) : l (v i) = f i := by
    simp [l, v, LinearMap.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  let d (i j : ι) : LinearMap.ker l :=
    ⟨f i • v j - f j • v i, by simp [hv, smul_eq_mul, mul_comm]⟩
  have hd : IsCocycle f 1 d := by
    intro i j k
    apply Subtype.ext
    change f i ^ 1 • (f j • v k - f k • v j) -
      f j ^ 1 • (f i • v k - f k • v i) +
      f k ^ 1 • (f i • v j - f j • v i) = 0
    simp only [pow_one]
    module
  obtain ⟨m, w, hw⟩ := h (LinearMap.ker l) 1 d hd
  let s (j : ι) : ι → R := f j ^ m • v j - (w j).val
  refine ⟨1 + m, fun i j => s j i, fun j => ?_, fun i j k => ?_⟩
  · have hh : l (s j) = f j ^ (1 + m) := by
      simp [s, hv, LinearMap.mem_ker.mp (w j).property, smul_eq_mul, pow_add, mul_comm]
    simpa [l, LinearMap.sum_apply, smul_eq_mul] using hh
  · have hh := congrArg Subtype.val (hw j k)
    change (f j ^ m * f k ^ m) • (f j • v k - f k • v j) =
      f j ^ (1 + m) • (w k).val - f k ^ (1 + m) • (w j).val at hh
    have he : f k ^ (1 + m) • s j = f j ^ (1 + m) • s k := by
      simp only [s, pow_add, pow_one] at hh ⊢
      linear_combination (norm := module) -hh
    exact congrFun he i

section Modules

variable {L M N : Type u} [AddCommGroup L] [Module R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

lemma cocy_map (p : M →ₗ[R] N) {f : ι → R} {n : ℕ} {z : ι → ι → M}
    (h : IsCocycle f n z) : IsCocycle f n (fun i j => p (z i j)) := by
  intro i j k
  simpa only [map_add, map_sub, map_smul, map_zero] using congrArg p (h i j k)

lemma bound_map (p : M →ₗ[R] N) {f : ι → R} {n : ℕ} {z : ι → ι → M}
    (h : IsCoboundary f n z) : IsCoboundary f n (fun i j => p (z i j)) := by
  obtain ⟨m, v, hv⟩ := h
  refine ⟨m, p ∘ v, fun i j => ?_⟩
  simpa only [Function.comp_apply, map_smul, map_sub] using congrArg p (hv i j)

lemma vanishes_of_surjective (p : M →ₗ[R] N) (hp : Function.Surjective p)
    (j : L →ₗ[R] M) (hj : Function.Injective j) (he : LinearMap.range j = LinearMap.ker p)
    (f : ι → R) (hN : CechVanishes f N)
    (hL : ∀ n z, IsCocycle f n z → IsCoboundary f n (fun a b => j (z a b))) :
    CechVanishes f M := by
  intro n z hz
  obtain ⟨m, v, hv⟩ := hN n _ (cocy_map p hz)
  choose w hw using fun a => hp (v a)
  let c (a b : ι) := (f a ^ m * f b ^ m) • z a b -
    (f a ^ (n + m) • w b - f b ^ (n + m) • w a)
  have hc (a b : ι) : c a b ∈ LinearMap.range j := by
    rw [he, LinearMap.mem_ker]
    simp only [c, map_sub, map_smul, hw, hv, sub_self]
  choose y hy using hc
  have hyc : IsCocycle f (n + m) y := by
    intro a b d
    apply hj
    simp only [map_add, map_sub, map_smul, map_zero, hy, c]
    simp only [pow_add]
    linear_combination (norm := module) (f a ^ m * f b ^ m * f d ^ m) • hz a b d
  obtain ⟨t, x, hx⟩ := hL _ y hyc
  simp only [hy] at hx
  refine ⟨m + t, fun a => x a + f a ^ t • w a, fun a b => ?_⟩
  simp only [c, pow_add] at hx ⊢
  linear_combination (norm := module) hx a b

end Modules

lemma vanishes_subsingleton {M : Type u} [AddCommGroup M] [Module R M] [Subsingleton M]
    (f : ι → R) : CechVanishes f M :=
  fun _ _ _ => ⟨0, fun _ => 0, fun _ _ => Subsingleton.elim _ _⟩

lemma retraction_multiple {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra A B] [Module.Finite A B]
    (hinj : Function.Injective (algebraMap A B)) :
    ∃ l : B →ₗ[A] A, l 1 ≠ 0 := by
  let K := FractionRing A
  let L := FractionRing B
  have hfaith : FaithfulSMul A L :=
    (faithfulSMul_iff_algebraMap_injective A L).mpr
      ((IsFractionRing.injective B L).comp hinj)
  let : Algebra K L := FractionRing.liftAlgebra A L
  let : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  have hli : LinearIndepOn K (fun x : L => x) ({1} : Set L) :=
    LinearIndepOn.singleton one_ne_zero
  obtain ⟨p, hp⟩ := Module.exists_dual_forall_apply_eq_one hli
  have hp1 : p (1 : L) = 1 := hp 1 (by simp)
  let q : B →ₗ[A] K :=
    (p.restrictScalars A).comp (IsScalarTower.toAlgHom A B L).toLinearMap
  obtain ⟨n, w, hw⟩ := Module.Finite.exists_fin (R := A) (M := B)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors A) Finset.univ (q ∘ w)
  let a := (Algebra.linearMap A K)
  have hai : Function.Injective a := IsFractionRing.injective A K
  let v : B →ₗ[A] K := (d : A) • q
  have hv : ∀ b, v b ∈ LinearMap.range a := by
    intro b
    have hb : b ∈ Submodule.span A (Set.range w) := hw.symm ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hd i (Finset.mem_univ _)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  let l := (LinearEquiv.ofInjective a hai).symm.toLinearMap.comp (v.codRestrict _ hv)
  refine ⟨l, fun hl => ?_⟩
  have hl' : a (l 1) = v 1 :=
    congrArg Subtype.val ((LinearEquiv.ofInjective a hai).apply_symm_apply ⟨v 1, hv 1⟩)
  have hq : q 1 = 1 := by simpa [q] using hp1
  have hv1 : v 1 = a (d : A) := by simp [v, hq, Algebra.smul_def, a]
  have hzero : (d : A) = 0 := hai (by rw [← hv1, ← hl', hl, map_zero])
  exact (mem_nonZeroDivisors_iff_ne_zero.mp d.property) hzero

lemma vanishes_restrict {S : Type u} [CommRing S] [Algebra R S]
    {M : Type u} [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    (f : ι → R) (h : CechVanishes (algebraMap R S ∘ f) M) : CechVanishes f M := by
  intro n z hz
  have hh : IsCocycle (algebraMap R S ∘ f) n z := by
    intro i j k
    simpa only [Function.comp_apply, ← map_pow, algebraMap_smul] using hz i j k
  obtain ⟨m, v, hv⟩ := h n z hh
  exact ⟨m, v, fun i j => by
    simpa only [Function.comp_apply, ← map_mul, ← map_pow, algebraMap_smul] using hv i j⟩

lemma quotient_multiple {S : Type u} [CommRing S] [Algebra R S] [Module.Finite R S]
    (P : Ideal R) (Q : Ideal S) [Q.IsPrime] (hQ : Q.comap (algebraMap R S) = P) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra S B) (_ : Algebra R B),
      ∃ (_ : IsScalarTower R S B) (j : (R ⧸ P) →ₗ[R] B) (l : B →ₗ[R] R ⧸ P),
        ∃ a : R, a ∉ P ∧ ∀ x, l (j x) = a • x := by
  subst P
  let A := R ⧸ Q.comap (algebraMap R S)
  let B := S ⧸ Q
  have : (Q.comap (algebraMap R S)).IsPrime := Ideal.comap_isPrime _ _
  have : IsDomain A := inferInstance
  have : IsDomain B := inferInstance
  have : IsScalarTower R A B := inferInstance
  have : Module.Finite R B :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R Q).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite R A B
  obtain ⟨l, hl⟩ := retraction_multiple (A := A) (B := B) (Ideal.algebraMap_quotient_injective (I := Q))
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (l 1)
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom R A B).toLinearMap, l.restrictScalars R, a, ?_, ?_⟩
  · intro hm
    exact hl (ha ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  · intro x
    change l (algebraMap A B x) = a • x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ← ha]
    simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_comm]

/- Induct on the annihilator and use the prime filtration of a finite module. -/
lemma finite_vanishes {S : Type u} [CommRing S] [Algebra R S] [Module.Finite R S]
    [IsNoetherianRing R] (f : ι → R)
    (hker : RingHom.ker (algebraMap R S) ≤ nilradical R)
    (hS : ∀ (M : Type u) [AddCommGroup M] [Module S M],
      CechVanishes (algebraMap R S ∘ f) M) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M], CechVanishes f M := by
  classical
  suffices H : ∀ I : Ideal R, ∀ (M : Type u) [AddCommGroup M] [Module R M]
      [Module.Finite R M], I ≤ Module.annihilator R M → CechVanishes f M by
    intro M _ _ _
    exact H ⊥ M bot_le
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    intro M _ _ _
    refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R
      (motive := fun (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N] => I ≤ Module.annihilator R N → CechVanishes f N)
      (inferInstance : Module.Finite R M) ?_ ?_ ?_
    · intro N _ _ _ _ _
      exact vanishes_subsingleton f
    · intro N _ _ _ P e hI
      have hIP : I ≤ P.asIdeal := by
        intro a ha
        have h := (Module.mem_annihilator.mp (hI ha)) (e.symm 1)
        have he := congrArg e h
        simpa [Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq] using he
      suffices hh : CechVanishes f (R ⧸ P.asIdeal) by
        intro n z hz
        have hb := hh n _ (cocy_map e.toLinearMap hz)
        simpa using bound_map e.symm.toLinearMap hb
      rcases lt_or_eq_of_le hIP with ht | hEq
      · exact ih _ ht _ (fun a ha => Module.mem_annihilator.mpr fun x => by
          simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
            Ideal.Quotient.eq_zero_iff_mem.mpr ha])
      obtain ⟨Q, _, hQp, hQ⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal (⊥ : Ideal S) (by
          rw [← RingHom.ker_eq_comap_bot]
          exact hker.trans (nilradical_le_prime P.asIdeal))
      let : Q.IsPrime := hQp
      obtain ⟨B, _, _, _, _, j, l, a, ha, hl⟩ := quotient_multiple P.asIdeal Q hQ
      let g : (R ⧸ P.asIdeal) →ₗ[R] (R ⧸ P.asIdeal) := a • LinearMap.id
      have hg : ∀ x, g x = a • x := by
        intro x
        rfl
      have hginj : Function.Injective g := by
        intro x y he
        apply mul_left_cancel₀ (Ideal.Quotient.eq_zero_iff_mem.not.mpr ha)
        simpa [hg, Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using he
      let D := LinearMap.range g
      apply vanishes_of_surjective D.mkQ D.mkQ_surjective g hginj
        (D.ker_mkQ.symm) f
      · let J := P.asIdeal ⊔ Ideal.span {a}
        apply ih J
        · rw [hEq]
          exact lt_of_le_of_ne le_sup_left (fun h => ha (h ▸
            (le_sup_right : Ideal.span {a} ≤ J) (Ideal.subset_span (Set.mem_singleton a))))
        · intro r hr
          apply Module.mem_annihilator.mpr
          intro x
          obtain ⟨x, rfl⟩ := D.mkQ_surjective x
          rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          have hb : P.asIdeal ≤ D.colon ({x} : Set (R ⧸ P.asIdeal)) := by
            intro b hb
            rw [Submodule.mem_colon_singleton]
            simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
              Ideal.Quotient.eq_zero_iff_mem.mpr hb]
          have hc : Ideal.span {a} ≤ D.colon ({x} : Set (R ⧸ P.asIdeal)) := by
            rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_colon_singleton]
            exact ⟨x, hg x⟩
          exact Submodule.mem_colon_singleton.mp (sup_le hb hc hr)
      · intro n z hz
        have hb := vanishes_restrict (S := S) (M := B) f (hS B) n _ (cocy_map j hz)
        have hh := bound_map l hb
        simpa only [hl, hg] using hh
    · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ j p hj hp he h₁ h₃ hI
      have hleft : I ≤ Module.annihilator R N₁ := by
        intro a ha
        apply Module.mem_annihilator.mpr
        intro x
        apply hj
        rw [map_smul, map_zero]
        exact Module.mem_annihilator.mp (hI ha) _
      have hright : I ≤ Module.annihilator R N₃ := by
        intro a ha
        apply Module.mem_annihilator.mpr
        intro x
        obtain ⟨x, rfl⟩ := hp x
        rw [← map_smul, Module.mem_annihilator.mp (hI ha), map_zero]
      exact vanishes_of_surjective p hp j hj (LinearMap.exact_iff.mp he).symm f
        (h₃ hright) (fun n z hz => bound_map j (h₁ hleft n z hz))

section Geometry

open Opposite TopologicalSpace

variable {Y : Scheme.{u}}

def res {V W : Y.Opens} (h : W ≤ V) : Γ(Y, V) →+* Γ(Y, W) :=
  (Y.presheaf.map (homOfLE h).op).hom

lemma res_trans {U V W : Y.Opens} (h : V ≤ U) (h' : W ≤ V) (x : Γ(Y, U)) :
    res h' (res h x) = res (h'.trans h) x := by
  change ((Y.presheaf.map (homOfLE h).op ≫ Y.presheaf.map (homOfLE h').op).hom) x = _
  rw [← Y.presheaf.map_comp]
  rfl

lemma res_isUnit [IsAffine Y] (s : Γ(Y, ⊤)) :
    IsUnit (res (Y.basicOpen_le s) s) :=
  IsLocalization.Away.algebraMap_isUnit s

lemma res_clear [IsAffine Y] (s : Γ(Y, ⊤)) (x : Γ(Y, Y.basicOpen s)) :
    ∃ (n : ℕ) (a : Γ(Y, ⊤)), x * res (Y.basicOpen_le s) s ^ n =
      res (Y.basicOpen_le s) a :=
  IsLocalization.Away.surj s x

lemma res_kill [IsAffine Y] (s : Γ(Y, ⊤)) {a b : Γ(Y, ⊤)}
    (h : res (Y.basicOpen_le s) a = res (Y.basicOpen_le s) b) :
    ∃ n : ℕ, s ^ n * a = s ^ n * b :=
  IsLocalization.Away.exists_of_eq (S := Γ(Y, Y.basicOpen s)) s h

lemma finite_bound {α : Type*} [Finite α] (f : α → ℕ) :
    ∃ n : ℕ, ∀ i, f i ≤ n := by
  obtain ⟨n, hn⟩ := (Set.finite_range f).bddAbove
  exact ⟨n, fun i => hn (Set.mem_range_self i)⟩

lemma basic_cover_span {U : Y.Opens} (hU : IsAffineOpen U) (g : ι → Γ(Y, U))
    (h : (⨆ i, Y.basicOpen (g i)) = U) : Ideal.span (Set.range g) = ⊤ := by
  apply hU.iSup_basicOpen_eq_self_iff.mp
  refine Eq.trans ?_ h
  apply le_antisymm
  · apply iSup_le
    rintro ⟨_, i, rfl⟩
    exact le_iSup (fun i => Y.basicOpen (g i)) i
  · exact iSup_le (fun i => le_iSup (fun x : Set.range g => Y.basicOpen x.val)
      ⟨g i, Set.mem_range_self i⟩)

lemma isAffineOpen_of_cert [Fintype ι] [IsAffine Y] (f : ι → Γ(Y, ⊤))
    (h : AffineCertificate f f) : IsAffineOpen (⨆ j, Y.basicOpen (f j)) := by
  classical
  obtain ⟨e, b, hs, hc⟩ := h
  let D (j : ι) := Y.basicOpen (f j)
  let U := ⨆ j, D j
  let hDU (j : ι) : D j ≤ U := le_iSup D j
  let hD (j : ι) : D j ≤ ⊤ := le_top
  let r (j : ι) := res (hD j)
  let d (j : ι) := r j (f j) ^ e
  have hd (j : ι) : IsUnit (d j) := (res_isUnit (f j)).pow e
  let t (i j : ι) : Γ(Y, D j) := r j (b i j) /ₚ (hd j).unit
  have ht (i j : ι) : t i j * d j = r j (b i j) := by
    exact divp_mul_cancel _ (hd j).unit
  have hgl (i : ι) : ∃ c : Γ(Y, U), ∀ j, res (hDU j) c = t i j := by
    apply ExistsUnique.exists
    apply Y.sheaf.existsUnique_gluing' D U (fun j => homOfLE (hDU j)) le_rfl (t i)
    intro j k
    change res (inf_le_left : D j ⊓ D k ≤ D j) (t i j) =
      res (inf_le_right : D j ⊓ D k ≤ D k) (t i k)
    let p : Γ(Y, D j) →+* Γ(Y, D j ⊓ D k) := res inf_le_left
    let q : Γ(Y, D k) →+* Γ(Y, D j ⊓ D k) := res inf_le_right
    let w : Γ(Y, ⊤) →+* Γ(Y, D j ⊓ D k) := res le_top
    have hp (x) : p (r j x) = w x := res_trans _ _ _
    have hq (x) : q (r k x) = w x := res_trans _ _ _
    change p (t i j) = q (t i k)
    apply ((hd j).map p |>.mul_left_injective)
    apply ((hd k).map q |>.mul_left_injective)
    have h₁ := congrArg p (ht i j)
    have h₂ := congrArg q (ht i k)
    have h₃ := congrArg w (hc i j k)
    simp only [map_mul, map_pow, d, hp, hq] at h₁ h₂ h₃ ⊢
    linear_combination w (f k) ^ e * h₁ - w (f j) ^ e * h₂ + h₃
  choose c hc' using hgl
  let g : ι → Γ(Y, U) := fun j => res le_top (f j)
  have he : (∑ i, g i * c i) = 1 := by
    apply Y.sheaf.eq_of_locally_eq' D U (fun j => homOfLE (hDU j)) le_rfl
    intro j
    change res (hDU j) (∑ i, g i * c i) = res (hDU j) 1
    apply (hd j).mul_left_injective
    simp only [map_sum, map_mul, map_one, hc', g, res_trans, one_mul]
    rw [Finset.sum_mul]
    simp only [mul_assoc, ht]
    simpa only [map_sum, map_mul, map_pow, d, r, one_mul] using congrArg (r j) (hs j)
  apply isAffineOpen_of_isAffineOpen_basicOpen U (Set.range g)
  · apply (Ideal.eq_top_iff_one _).mpr
    rw [← he]
    apply Ideal.sum_mem
    intro i _
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))
  · rintro _ ⟨j, rfl⟩
    have hh : D j ≤ U := hDU j
    have hgj : Y.basicOpen (g j) = D j := by
      change Y.basicOpen (Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (f j)) = _
      rw [Y.basicOpen_res, inf_eq_right.mpr hh]
    rw [hgj]
    exact (isAffineOpen_top Y).basicOpen _

end Geometry

section Extraction

open Opposite TopologicalSpace

variable {Y : Scheme.{u}}

lemma cert_of_isAffineOpen [Fintype ι] [IsAffine Y] (f : ι → Γ(Y, ⊤))
    (h : IsAffineOpen (⨆ j, Y.basicOpen (f j))) (n : ℕ) :
    AffineCertificate f (fun i => f i ^ n) := by
  classical
  by_cases hn : n = 0
  · subst n
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      refine ⟨0, fun i _ => if i = i₀ then 1 else 0, ?_, ?_⟩ <;> simp
    · let : IsEmpty ι := not_nonempty_iff.mp hι
      exact ⟨0, fun i => isEmptyElim i, fun j => isEmptyElim j, fun i => isEmptyElim i⟩
  let D (j : ι) := Y.basicOpen (f j)
  let U := ⨆ j, D j
  let hDU (j : ι) : D j ≤ U := le_iSup D j
  let ρ : Γ(Y, ⊤) →+* Γ(Y, U) := res le_top
  let r (j : ι) : Γ(Y, ⊤) →+* Γ(Y, D j) := res le_top
  let s (j : ι) : Γ(Y, U) →+* Γ(Y, D j) := res (hDU j)
  have hrs (j : ι) (x : Γ(Y, ⊤)) : s j (ρ x) = r j x := res_trans _ _ _
  let g (i : ι) := ρ (f i ^ n)
  have hg (i : ι) : Y.basicOpen (g i) = D i := by
    change Y.basicOpen (Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (f i ^ n)) = _
    rw [Y.basicOpen_res, Y.basicOpen_pow _ (Nat.pos_of_ne_zero hn), inf_eq_right.mpr (hDU i)]
  have hs : Ideal.span (Set.range g) = ⊤ :=
    basic_cover_span h g (by simp only [hg]; rfl)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    ((Ideal.eq_top_iff_one _).mp hs)
  have hc' : (∑ i, g i * c i) = 1 := by
    simpa [smul_eq_mul, mul_comm] using hc
  choose d a ha using fun i j => res_clear (f j) (s j (c i))
  obtain ⟨N, hN⟩ := finite_bound (fun p : ι × ι => d p.1 p.2)
  let b (i j : ι) := a i j * f j ^ (N - d i j)
  have hb (i j : ι) : r j (b i j) = s j (c i) * r j (f j) ^ N := by
    change r j (a i j * f j ^ (N - d i j)) = _
    rw [map_mul, map_pow, ← ha i j, mul_assoc, ← pow_add,
      Nat.add_sub_of_le (hN (i, j))]
  have hh (j : ι) : r j (∑ i, f i ^ n * b i j) = r j (f j ^ N) := by
    have H := congrArg (s j) hc'
    simp only [map_sum, map_mul, map_one, g, hrs] at H
    rw [map_sum, map_pow, ← one_mul (r j (f j) ^ N), ← H, Finset.sum_mul]
    simp only [map_mul, hb, mul_assoc]
  choose m hm using fun j => res_kill (f j) (hh j)
  have hEq (i j k : ι) :
      ∃ t : ℕ, (f j * f k) ^ t * (f k ^ N * b i j) =
        (f j * f k) ^ t * (f j ^ N * b i k) := by
    let V := Y.basicOpen (f j * f k)
    have hV : V = D j ⊓ D k := Y.basicOpen_mul _ _
    let p : Γ(Y, D j) →+* Γ(Y, V) := res (hV.trans_le inf_le_left)
    let q : Γ(Y, D k) →+* Γ(Y, V) := res (hV.trans_le inf_le_right)
    let w : Γ(Y, ⊤) →+* Γ(Y, V) := res le_top
    have hp (x) : p (r j x) = w x := res_trans _ _ _
    have hq (x) : q (r k x) = w x := res_trans _ _ _
    have he (x) : p (s j x) = q (s k x) :=
      (res_trans _ _ x).trans (res_trans _ _ x).symm
    have h₁ := congrArg p (hb i j)
    have h₂ := congrArg q (hb i k)
    apply res_kill (f j * f k)
    change w _ = w _
    simp only [map_mul, map_pow, hp, hq] at h₁ h₂ ⊢
    rw [he] at h₁
    linear_combination w (f k) ^ N * h₁ - w (f j) ^ N * h₂
  choose t ht using hEq
  obtain ⟨M, hM⟩ := finite_bound (fun j => m j)
  obtain ⟨T, hT⟩ := finite_bound (fun p : ι × ι × ι => t p.1 p.2.1 p.2.2)
  let L := M + T
  have hmL j : m j ≤ L := (hM j).trans (Nat.le_add_right _ _)
  have htL i j k : t i j k ≤ L := (hT (i, j, k)).trans (Nat.le_add_left _ _)
  refine ⟨N + L, fun i j => b i j * f j ^ L, ?_, ?_⟩
  · intro j
    have hL : f j ^ L = f j ^ (L - m j) * f j ^ m j := by
      rw [← pow_add, Nat.sub_add_cancel (hmL j)]
    simp only [← mul_assoc, ← Finset.sum_mul, pow_add]
    rw [hL]
    linear_combination f j ^ (L - m j) * hm j
  · intro i j k
    have hLj : f j ^ L = f j ^ (L - t i j k) * f j ^ t i j k := by
      rw [← pow_add, Nat.sub_add_cancel (htL i j k)]
    have hLk : f k ^ L = f k ^ (L - t i j k) * f k ^ t i j k := by
      rw [← pow_add, Nat.sub_add_cancel (htL i j k)]
    have HH := ht i j k
    rw [mul_pow] at HH
    change f k ^ (N + L) * (b i j * f j ^ L) = f j ^ (N + L) * (b i k * f k ^ L)
    rw [pow_add (f k) N L, pow_add (f j) N L, hLj, hLk]
    linear_combination (f j ^ (L - t i j k) * f k ^ (L - t i j k)) * HH

lemma affine_open_cert_spec [Fintype ι] (A : CommRingCat.{u}) (f : ι → A)
    (h : IsAffineOpen (⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i)))) :
    ∀ n : ℕ, AffineCertificate f (fun i => f i ^ n) := by
  intro n
  have hh := cert_of_isAffineOpen _ h n
  have h' := cert_map (Scheme.ΓSpecIso A).hom.hom hh
  simpa only [Function.comp_def, map_pow, ← CommRingCat.comp_apply, Iso.inv_hom_id,
    CommRingCat.id_apply] using h'

lemma affine_open_of_cert_spec [Fintype ι] (A : CommRingCat.{u}) (f : ι → A)
    (h : AffineCertificate f f) :
    IsAffineOpen (⨆ i, (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv (f i))) :=
  isAffineOpen_of_cert _ (cert_map (Scheme.ΓSpecIso A).inv.hom h)

end Extraction

/- The certificate and its monic equations involve only finitely many coefficients. -/
lemma descend_cert [Fintype ι] {S : Type u} [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (f : ι → R)
    (hker : RingHom.ker (algebraMap R S) ≤ nilradical R)
    (h : AffineCertificate (algebraMap R S ∘ f) (algebraMap R S ∘ f)) : AffineCertificate f f := by
  classical
  obtain ⟨e, b, hs, hc⟩ := h
  choose p hp hpz using fun t : ι × ι => Algebra.IsIntegral.isIntegral (R := R) (b t.1 t.2)
  let F : Set R := Set.range f ∪ ⋃ t : ι × ι, ((p t).coeffs : Set R)
  have hF : F.Finite := (Set.finite_range f).union
    (Set.finite_iUnion (fun t => (p t).coeffs.finite_toSet))
  let A := Algebra.adjoin ℤ F
  have : IsNoetherianRing A :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨F, hF, rfl⟩)
  have : IsScalarTower A R S := inferInstance
  have hb (t : ι × ι) : IsIntegral A (b t.1 t.2) := by
    have hh : ∀ x ∈ (p t).coeffs, x ∈ A.toSubring := fun x hx =>
      Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.mpr ⟨t, hx⟩))
    let q := (p t).toSubring A.toSubring hh
    refine ⟨q, ((p t).monic_toSubring _ _).mpr (hp t), ?_⟩
    rw [IsScalarTower.algebraMap_eq A R S, ← Polynomial.eval₂_map]
    change Polynomial.eval₂ (algebraMap R S) (b t.1 t.2) _ = 0
    rw [show q.map (algebraMap A R) = p t from (p t).map_toSubring _ hh]
    exact hpz t
  let G : Set S := Set.range (fun t : ι × ι => b t.1 t.2)
  let B := Algebra.adjoin A G
  have : Module.Finite A B :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (by
      rintro x ⟨t, rfl⟩
      exact hb t)
  let g : ι → A := fun i =>
    ⟨f i, Algebra.subset_adjoin (Or.inl (Set.mem_range_self i))⟩
  let c : ι → ι → B := fun i j =>
    ⟨b i j, Algebra.subset_adjoin (Set.mem_range_self (i, j))⟩
  let gB := algebraMap A B ∘ g
  have hvg (i : ι) : B.val (gB i) = (algebraMap R S ∘ f) i := rfl
  have hvc (i j : ι) : B.val (c i j) = b i j := rfl
  have hh : AffineCertificate gB gB := by
    refine ⟨e, c, fun j => ?_, fun i j k => ?_⟩
    · apply Subtype.ext
      change B.val (∑ i, gB i * c i j) = B.val (gB j ^ e)
      rw [map_sum, map_pow]
      simpa only [map_mul, hvg, hvc] using hs j
    · apply Subtype.ext
      change B.val (gB k ^ e * c i j) = B.val (gB j ^ e * c i k)
      simpa only [map_mul, map_pow, hvg, hvc] using hc i j k
  have hB := affine_open_of_cert_spec (CommRingCat.of B) gB hh
  have hhB := affine_open_cert_spec (CommRingCat.of B) gB hB
  have hker' : RingHom.ker (algebraMap A B) ≤ nilradical A := by
    intro x hx
    have hx' : (x : R) ∈ RingHom.ker (algebraMap R S) := by
      rw [RingHom.mem_ker] at hx ⊢
      have hh := congrArg B.val hx
      exact hh
    obtain ⟨n, hn⟩ := (mem_nilradical.mp (hker hx'))
    exact mem_nilradical.mpr ⟨n, Subtype.ext hn⟩
  have hg := cert_of_vanishes g (finite_vanishes g hker' (fun M _ _ =>
    vanishes_of_cert gB (hhB)))
  exact cert_map (algebraMap A R) hg


section Descent

open TopologicalSpace

lemma affine_of_integral_pullback {X Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z]
    (j : X ⟶ Y) [IsOpenImmersion j] (q : Z ⟶ Y) [Surjective q] [IsIntegralHom q]
    [IsAffine (pullback j q)] : IsAffine X := by
  classical
  have hc : CompactSpace X := (pullback.fst j q).surjective.compactSpace
    (pullback.fst j q).continuous
  have hU : IsCompact (j.opensRange : Set Y) := isCompact_range j.continuous
  obtain ⟨Us, hUs, hfin, he⟩ := (isBasis_basicOpen Y).exists_finite_of_isCompact hU
  let : Fintype Us := hfin.fintype
  choose f hf using fun i : Us => hUs i.property
  have hcover : (⨆ i : Us, Y.basicOpen (f i)) = j.opensRange := by
    rw [he, sSup_eq_iSup']
    exact iSup_congr hf
  let j' := pullback.snd j q
  have hj' : IsAffineOpen (q ⁻¹ᵁ j.opensRange) := by
    rw [← Scheme.Hom.opensRange_pullbackSnd j q, ← j'.image_top_eq_opensRange]
    exact (isAffineOpen_top _).image_of_isOpenImmersion j'
  rw [← hcover, q.preimage_iSup] at hj'
  simp only [Scheme.preimage_basicOpen_top] at hj'
  let a := q.appTop.hom
  let : Algebra Γ(Y, ⊤) Γ(Z, ⊤) := a.toAlgebra
  have hInt : Algebra.IsIntegral Γ(Y, ⊤) Γ(Z, ⊤) :=
    ⟨q.isIntegral_app ⊤ (isAffineOpen_top Y)⟩
  have hker : RingHom.ker a ≤ nilradical Γ(Y, ⊤) := by
    intro x hx
    apply mem_nilradical.mpr
    apply (Y.isNilpotent_iff_basicOpen_eq_bot x).mpr
    have hh : q ⁻¹ᵁ Y.basicOpen x = ⊥ := by
      rw [Scheme.preimage_basicOpen_top]
      change Z.basicOpen (a x) = ⊥
      rw [RingHom.mem_ker.mp hx, Scheme.basicOpen_zero]
    ext y
    obtain ⟨z, rfl⟩ := q.surjective y
    change z ∈ q ⁻¹ᵁ Y.basicOpen x ↔ False
    rw [hh]
    rfl
  have hcert := descend_cert f hker (by
    change AffineCertificate (a ∘ f) (a ∘ f)
    simpa only [pow_one] using cert_of_isAffineOpen (a ∘ f) hj' 1)
  have hopen := isAffineOpen_of_cert f hcert
  rw [hcover, ← j.image_top_eq_opensRange, j.isAffineOpen_iff_of_isOpenImmersion] at hopen
  have : IsAffine ((⊤ : X.Opens).toScheme) := hopen
  exact IsAffine.of_isIso X.topIso.inv

lemma normalization_props (A : CommRingCat.{u}) :
    let n := (OMA.S_mo_377840.affineNormalization A).hom
    IsIntegralHom n ∧ Surjective n := by
  classical
  let K := (p : ↥(minimalPrimes A)) → FractionRing (A ⧸ p.val)
  let f : A →+* K := RingHom.pi fun p =>
    (algebraMap (A ⧸ p.val) (FractionRing (A ⧸ p.val))).comp (Ideal.Quotient.mk p.val)
  let : Algebra A K := f.toAlgebra
  let B := integralClosure A K
  let g := algebraMap A B
  change IsIntegralHom (Spec.map (CommRingCat.ofHom g)) ∧
    Surjective (Spec.map (CommRingCat.ofHom g))
  have hg : RingHom.ker g ≤ nilradical A := by
    rw [nilradical_eq_sInf]
    apply le_sInf
    intro P hP
    let : P.IsPrime := hP
    obtain ⟨p, hp, hle⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal A) ≤ P from bot_le)
    intro a ha
    apply hle
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective (A ⧸ p) (FractionRing (A ⧸ p))
    have hh := congrArg (fun b : B => b.val ⟨p, hp⟩) (RingHom.mem_ker.mp ha)
    rw [map_zero]
    exact hh
  constructor
  · rw [IsIntegralHom.SpecMap_iff]
    exact fun x => Algebra.IsIntegral.isIntegral (R := A) x
  · constructor
    change Function.Surjective (PrimeSpectrum.comap g)
    intro P
    obtain ⟨Q, _, hQ, hQP⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal (⊥ : Ideal B) (by
        rw [← RingHom.ker_eq_comap_bot]
        exact hg.trans (nilradical_le_prime P.asIdeal))
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQP⟩

end Descent

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_377840.main := by
  intro A k X j hj hY
  let n := (OMA.S_mo_377840.affineNormalization A).hom
  let g := CategoryTheory.over (AffineSpace (ULift (Fin k)) (Spec A)) (Spec A)
  obtain ⟨hi, hs⟩ := OMA_Helpers.normalization_props A
  have hn : IsIntegralHom n := hi
  have hns : Surjective n := hs
  let q := pullback.fst g n
  have hq : IsAffine (pullback g n) := isAffine_of_isAffineHom q
  have hp : IsAffine (pullback j q) :=
    IsAffine.of_isIso (pullbackRightPullbackFstIso g n j).hom
  exact OMA_Helpers.affine_of_integral_pullback j q
