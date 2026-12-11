import OMAStatements.S_mo_440090

/-
Crux. For every field extension K → F, every K-algebra A, all K-linear
endomorphisms r and t of A, and every nonzero u in F ⊗[K] A, suppose
the scalar extension of r fixes u and, for every x in A, the scalar
extension of r evaluated at 1 ⊗ x times u equals u times the scalar
extension of t evaluated at 1 ⊗ x. Then there exists a nonzero a in A
such that r a = a and, for every x in A, r x * a = a * t x.
-/

namespace OMA.S_mo_440090

open scoped TensorProduct

variable {K F A : Type*} [Field K] [Field F] [Ring A]
  [Algebra K F] [Algebra K A]

private theorem embed_injective : Function.Injective (embed K F A) :=
  Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap K F))

private theorem smul_embed (c : F) (a : A) :
    c • embed K F A a = c ⊗ₜ[K] a := by
  change c • ((1 : F) ⊗ₜ[K] a) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem baseChange_embed (r : A →ₗ[K] A) (a : A) :
    r.baseChange F (embed K F A a) = embed K F A (r a) :=
  LinearMap.baseChange_tmul r 1 a

private theorem ext_embed {r t : ScalarExtension K F A →ₗ[F] ScalarExtension K F A}
    (h : ∀ a, r (embed K F A a) = t (embed K F A a)) : r = t := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => rw [← smul_embed, map_smul, map_smul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem coeff_ne_zero {L V J : Type*} [Field L] [AddCommGroup V] [Module L V]
    (b : Module.Basis J L V) {z : V} (hz : z ≠ 0) : ∃ i, b.repr z i ≠ 0 := by
  classical
  by_contra! h
  apply hz
  apply b.repr.injective
  ext i
  simpa using h i

private noncomputable def leftCoeff {J : Type*} [DecidableEq J]
    (d : Module.Basis J K F) (i : J) : ScalarExtension K F A →ₗ[K] A :=
  (Finsupp.lapply i).comp (TensorProduct.equivFinsuppOfBasisLeft d).toLinearMap

private theorem leftCoeff_tmul {J : Type*} [DecidableEq J]
    (d : Module.Basis J K F) (i : J) (c : F) (a : A) :
    leftCoeff d i (c ⊗ₜ[K] a) = d.repr c i • a := by
  change (TensorProduct.equivFinsuppOfBasisLeft d (c ⊗ₜ[K] a)) i = _
  simp

private theorem leftCoeff_baseChange {J : Type*} [DecidableEq J]
    (d : Module.Basis J K F) (i : J) (r : A →ₗ[K] A) (z : ScalarExtension K F A) :
    leftCoeff d i (r.baseChange F z) = r (leftCoeff d i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => simp [LinearMap.baseChange_tmul, leftCoeff_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem baseChange_mulLeft (a : A) (z : ScalarExtension K F A) :
    (LinearMap.mulLeft K a).baseChange F z = embed K F A a * z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x =>
    change (LinearMap.mulLeft K a).baseChange F (c ⊗ₜ[K] x) =
      ((1 : F) ⊗ₜ[K] a) * (c ⊗ₜ[K] x)
    simp [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

private theorem baseChange_mulRight (a : A) (z : ScalarExtension K F A) :
    (LinearMap.mulRight K a).baseChange F z = z * embed K F A a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x =>
    change (LinearMap.mulRight K a).baseChange F (c ⊗ₜ[K] x) =
      (c ⊗ₜ[K] x) * ((1 : F) ⊗ₜ[K] a)
    simp [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]

private theorem fixed_intertwiner (r t : A →ₗ[K] A) (u : ScalarExtension K F A)
    (hu : u ≠ 0) (hfix : r.baseChange F u = u)
    (h : ∀ x : A, r.baseChange F (embed K F A x) * u =
      u * t.baseChange F (embed K F A x)) :
    ∃ a : A, a ≠ 0 ∧ r a = a ∧ ∀ x : A, r x * a = a * t x := by
  classical
  let d := Module.Basis.ofVectorSpace K F
  have hex : ∃ i, leftCoeff d i u ≠ 0 := by
    by_contra! hz
    apply hu
    apply (TensorProduct.equivFinsuppOfBasisLeft d).injective
    ext i
    simpa [leftCoeff] using hz i
  obtain ⟨i, hi⟩ := hex
  refine ⟨leftCoeff d i u, hi, ?_, ?_⟩
  · rw [← leftCoeff_baseChange, hfix]
  · intro x
    have hx := congrArg (leftCoeff d i) (h x)
    rw [baseChange_embed, baseChange_embed, ← baseChange_mulLeft, ← baseChange_mulRight,
      leftCoeff_baseChange, leftCoeff_baseChange] at hx
    exact hx

private theorem exists_retraction :
    ∃ p : ScalarExtension K F A →ₗ[K] A,
      (∀ a, p (embed K F A a) = a) ∧
      (∀ (r : A →ₗ[K] A) z, p (r.baseChange F z) = r (p z)) ∧
      (∀ c : F, ∃ k : K, p (algebraMap F (ScalarExtension K F A) c) = algebraMap K A k) := by
  classical
  let d := Module.Basis.ofVectorSpace K F
  obtain ⟨i, hi⟩ := coeff_ne_zero d (one_ne_zero : (1 : F) ≠ 0)
  let k := (d.repr 1 i)⁻¹
  refine ⟨k • leftCoeff d i, ?_, ?_, ?_⟩
  · intro a
    change k • leftCoeff d i ((1 : F) ⊗ₜ[K] a) = a
    rw [leftCoeff_tmul, smul_smul, inv_mul_cancel₀ hi, one_smul]
  · intro r z
    change k • leftCoeff d i (r.baseChange F z) = r (k • leftCoeff d i z)
    rw [leftCoeff_baseChange, map_smul]
  · intro c
    refine ⟨k * d.repr c i, ?_⟩
    change k • leftCoeff d i (c ⊗ₜ[K] (1 : A)) = _
    rw [leftCoeff_tmul, smul_smul, Algebra.algebraMap_eq_smul_one]

private theorem isUnit_of_embed (a : A) (h : IsUnit (embed K F A a)) : IsUnit a := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨p, hp, hcomm, _⟩ := exists_retraction (K := K) (F := F) (A := A)
  let z : ScalarExtension K F A := ↑v⁻¹
  have hl : a * p z = 1 := by
    change LinearMap.mulLeft K a (p z) = 1
    rw [← hcomm, baseChange_mulLeft, ← hv, show (v : ScalarExtension K F A) * z = 1 from v.mul_inv]
    simpa only [map_one] using hp (1 : A)
  have hr : p z * a = 1 := by
    change LinearMap.mulRight K a (p z) = 1
    rw [← hcomm, baseChange_mulRight, ← hv, show z * (v : ScalarExtension K F A) = 1 from v.inv_mul]
    simpa only [map_one] using hp (1 : A)
  exact ⟨⟨a, p z, hl, hr⟩, rfl⟩

private theorem unitary_of_baseChange (r : A →ₗ[K] A) (hs : Unitary (r.baseChange F)) :
    Unitary r := by
  have hinj := embed_injective (K := K) (F := F) (A := A)
  refine ⟨hinj ?_, ?_, ?_, ?_⟩
  · simpa only [← baseChange_embed, map_one] using hs.1
  · intro x y
    apply hinj
    simpa only [← map_mul, baseChange_embed] using hs.2.1 (embed K F A x) (embed K F A y)
  · intro x
    apply hinj
    simpa only [baseChange_embed] using hs.2.2.1 (embed K F A x)
  · intro z hc hz
    have hcomm :
        LinearMap.mulLeft F (embed K F A z) = LinearMap.mulRight F (embed K F A z) := by
      apply ext_embed
      intro x
      change embed K F A z * embed K F A x = embed K F A x * embed K F A z
      rw [← map_mul, ← map_mul, hc]
    obtain ⟨c, hc⟩ := hs.2.2.2 (embed K F A z) (LinearMap.congr_fun hcomm)
      (by rw [baseChange_embed, hz])
    obtain ⟨p, hp, _, hscalar⟩ := exists_retraction (K := K) (F := F) (A := A)
    obtain ⟨k, hk⟩ := hscalar c
    exact ⟨k, by rw [← hk, hc, hp]⟩

private theorem coord_embed {ι : Type*} (b : Module.Basis ι K A) (a : A) (i : ι) :
    coord b (embed K F A a) i = algebraMap K F (b.repr a i) := by
  change (b.baseChange F).repr ((1 : F) ⊗ₜ[K] a) i = _
  simp [Module.Basis.baseChange_repr_tmul, Algebra.smul_def]

private theorem coord_smul {ι : Type*} (b : Module.Basis ι K A) (c : F)
    (z : ScalarExtension K F A) (i : ι) :
    coord b (c • z) i = c * coord b z i := by
  simp [coord]

private theorem exists_embed_iff {ι : Type*} [Fintype ι] (b : Module.Basis ι K A)
    (z : ScalarExtension K F A) :
    (∃ a : A, embed K F A a = z) ↔ ∀ i, ∃ c : K, algebraMap K F c = coord b z i := by
  classical
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨b.repr a i, (coord_embed b a i).symm⟩
  · intro h
    choose c hc using h
    let a := b.repr.symm (Finsupp.equivFunOnFinite.symm c)
    have ha (i : ι) : b.repr a i = c i := by
      simp [a]
    refine ⟨a, (b.baseChange F).repr.injective ?_⟩
    ext i
    change coord b (embed K F A a) i = coord b z i
    rw [coord_embed, ha, hc]

private theorem descends_iff_basis {ι : Type*} (b : Module.Basis ι K A)
    (s : ScalarExtension K F A →ₗ[F] ScalarExtension K F A) (hs : Unitary s) :
    Descends s ↔ ∀ j, ∃ a : A, embed K F A a = s (embed K F A (b j)) := by
  constructor
  · rintro ⟨r, _, rfl⟩ j
    exact ⟨r (b j), (baseChange_embed r (b j)).symm⟩
  · intro h
    choose v hv using h
    let r := b.constr K v
    have he : r.baseChange F = s := (b.baseChange F).ext fun j => by
      rw [Module.Basis.baseChange_apply]
      change r.baseChange F (embed K F A (b j)) = s (embed K F A (b j))
      rw [baseChange_embed]
      simpa [r] using hv j
    exact ⟨r, unitary_of_baseChange r (he.symm ▸ hs), he⟩

private theorem extend_intertwiner (r t : A →ₗ[K] A) (a : A)
    (h : ∀ x, r x * a = a * t x) :
    ∀ z : ScalarExtension K F A,
      r.baseChange F z * embed K F A a = embed K F A a * t.baseChange F z := by
  have he : (LinearMap.mulRight F (embed K F A a)).comp (r.baseChange F) =
      (LinearMap.mulLeft F (embed K F A a)).comp (t.baseChange F) := by
    apply ext_embed
    intro x
    change r.baseChange F (embed K F A x) * embed K F A a =
      embed K F A a * t.baseChange F (embed K F A x)
    rw [baseChange_embed, baseChange_embed, ← map_mul, ← map_mul, h]
  exact LinearMap.congr_fun he

private theorem scalar_of_fixed_intertwiner
    (s T : ScalarExtension K F A →ₗ[F] ScalarExtension K F A) (hs : Unitary s)
    (u : (ScalarExtension K F A)ˣ) (hu : s u = u)
    (h : ∀ x, s x * (u : ScalarExtension K F A) = (u : ScalarExtension K F A) * T x)
    (v : ScalarExtension K F A) (hv : s v = v) (hi : ∀ x, s x * v = v * T x) :
    ∃ c : F, v = c • (u : ScalarExtension K F A) := by
  let w := v * (↑u⁻¹ : ScalarExtension K F A)
  have hwu : w * (u : ScalarExtension K F A) = v := by simp [w, mul_assoc]
  have hcomm : ∀ x, w * x = x * w := by
    intro x
    obtain ⟨y, rfl⟩ := hs.2.2.1.surjective x
    apply (u.mul_left_inj).mp
    calc
      (w * s y) * ↑u = w * (s y * ↑u) := mul_assoc _ _ _
      _ = w * (↑u * T y) := by rw [h]
      _ = v * T y := by rw [← mul_assoc, hwu]
      _ = s y * v := (hi y).symm
      _ = (s y * w) * ↑u := by rw [mul_assoc, hwu]
  have hfix : s w = w := by
    apply (u.mul_right_inj).mp
    calc
      ↑u * s w = s (w * ↑u) := by rw [hs.2.1 w (u : ScalarExtension K F A), hu]
      _ = v := by rw [hwu, hv]
      _ = ↑u * w := by rw [← hcomm, hwu]
  obtain ⟨c, hc⟩ := hs.2.2.2 w hcomm hfix
  exact ⟨c, by rw [Algebra.smul_def, hc, hwu]⟩

private theorem isUnit_smul_unit (c : Fˣ) (u : (ScalarExtension K F A)ˣ) :
    IsUnit ((c : F) • (u : ScalarExtension K F A)) := by
  rw [Algebra.smul_def]
  exact (c.isUnit.map (algebraMap F (ScalarExtension K F A))).mul u.isUnit

private theorem unit_lift_iff_ratios {ι : Type*} [Fintype ι] [Nontrivial A]
    (b : Module.Basis ι K A) (u : (ScalarExtension K F A)ˣ) :
    (∃ (v : Aˣ) (c : Fˣ), embed K F A (v : A) = (c : F) • (u : ScalarExtension K F A)) ↔
    ∃ p, coord b (u : ScalarExtension K F A) p ≠ 0 ∧
      ∀ i, ∃ c : K, algebraMap K F c =
        coord b (u : ScalarExtension K F A) i / coord b (u : ScalarExtension K F A) p := by
  let : Nontrivial (ScalarExtension K F A) :=
    (embed_injective (K := K) (F := F) (A := A)).nontrivial
  constructor
  · rintro ⟨v, c, hv⟩
    obtain ⟨p, hp⟩ := coeff_ne_zero (b.baseChange F) u.ne_zero
    change coord b (u : ScalarExtension K F A) p ≠ 0 at hp
    have hi (i : ι) : algebraMap K F (b.repr (v : A) i) =
        (c : F) * coord b (u : ScalarExtension K F A) i := by
      rw [← coord_embed, hv, coord_smul]
    refine ⟨p, hp, fun i => ⟨b.repr (v : A) i / b.repr (v : A) p, ?_⟩⟩
    rw [map_div₀, hi, hi]
    field_simp [c.ne_zero, hp]
  · rintro ⟨p, hp, h⟩
    let c := Units.mk0 (coord b (u : ScalarExtension K F A) p)⁻¹ (inv_ne_zero hp)
    obtain ⟨a, ha⟩ := (exists_embed_iff b ((c : F) • (u : ScalarExtension K F A))).2
      (fun i => by
        obtain ⟨k, hk⟩ := h i
        exact ⟨k, by rw [coord_smul, hk, div_eq_mul_inv, mul_comm]; rfl⟩)
    have hau : IsUnit (embed K F A a) := by
      rw [ha]
      exact isUnit_smul_unit c u
    obtain ⟨v, rfl⟩ := isUnit_of_embed a hau
    exact ⟨v, c, ha⟩

end OMA.S_mo_440090

open OMA.S_mo_440090

theorem OMA.solution : type_of% @OMA.S_mo_440090.main := by
  intro K F A _ _ _ _ _ ι _ _ b s hs
  have hb := descends_iff_basis b s hs
  constructor
  · exact ⟨fun h i j => (exists_embed_iff b _).1 (hb.1 h j) i,
      fun h => hb.2 (fun j => (exists_embed_iff b _).2 (fun i => h i j))⟩
  · intro t _ u hu h
    have huv : Descends s ↔
        ∃ (v : Aˣ) (c : Fˣ), embed K F A (v : A) = (c : F) • (u : ScalarExtension K F A) := by
      constructor
      · rintro ⟨r, _, hr⟩
        have hus : s u = u := by
          apply (u.mul_left_inj).mp
          rw [h, hu]
        let : Nontrivial (ScalarExtension K F A) :=
          (embed_injective (K := K) (F := F) (A := A)).nontrivial
        obtain ⟨a, ha, hfix, hi⟩ := fixed_intertwiner r t (u : ScalarExtension K F A)
          u.ne_zero (by rw [hr, hus]) (by simpa only [hr] using fun x : A => h (embed K F A x))
        have hfixF : s (embed K F A a) = embed K F A a := by
          rw [← hr, baseChange_embed, hfix]
        have hiF := extend_intertwiner (F := F) r t a hi
        rw [hr] at hiF
        obtain ⟨c, hc⟩ := scalar_of_fixed_intertwiner s (t.baseChange F) hs u hus h
          (embed K F A a) hfixF hiF
        have hc0 : c ≠ 0 := by
          intro hzero
          apply ha
          apply embed_injective (K := K) (F := F)
          simpa [hzero] using hc
        let cu := Units.mk0 c hc0
        have hunit : IsUnit (embed K F A a) := by
          rw [hc]
          exact isUnit_smul_unit cu u
        obtain ⟨v, hv⟩ := isUnit_of_embed a hunit
        exact ⟨v, cu, by rw [hv]; exact hc⟩
      · rintro ⟨v, c, hv⟩
        have ha (x : A) : s (embed K F A x) * embed K F A (v : A) =
            embed K F A (v : A) * t.baseChange F (embed K F A x) := by
          rw [hv, mul_smul_comm, smul_mul_assoc, h]
        apply hb.2
        intro j
        let w := Units.map (embed K F A).toMonoidHom v
        refine ⟨(v : A) * t (b j) * (↑v⁻¹ : A), (w.mul_left_inj).mp ?_⟩
        change embed K F A ((v : A) * t (b j) * (↑v⁻¹ : A)) * embed K F A (v : A) =
          s (embed K F A (b j)) * embed K F A (v : A)
        rw [← map_mul, mul_assoc ((v : A) * t (b j)), Units.inv_mul, mul_one, map_mul,
          ← baseChange_embed, ← ha]
    exact ⟨huv, huv.trans (unit_lift_iff_ratios b u)⟩
