import OMAStatements.S_mo_440090
import Mathlib

-- Problem: mo-440090
-- Upstream: https://mathoverflow.net/questions/440090
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_440090

open OMA.S_mo_440090
open scoped TensorProduct

variable {K F A : Type*} [Field K] [Field F] [Ring A]
  [Algebra K F] [Algebra K A]
variable {ι : Type*}

lemma embed_tmul (a : A) : embed K F A a = (1 : F) ⊗ₜ[K] a := rfl

lemma baseChange_embed (t : A →ₗ[K] A) (a : A) :
    t.baseChange F (embed K F A a) = embed K F A (t a) :=
  LinearMap.baseChange_tmul t 1 a

lemma coord_embed (b : Module.Basis ι K A) (a : A) (i : ι) :
    coord b (embed K F A a) i = algebraMap K F (b.repr a i) := by
  rw [coord, embed_tmul, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

lemma exists_embed_eq (b : Module.Basis ι K A) (z : ScalarExtension K F A)
    (h : ∀ i, ∃ c : K, algebraMap K F c = coord b z i) :
    ∃ a : A, embed K F A a = z := by
  classical
  choose c hc using h
  let d : ι →₀ K := Finsupp.onFinset ((b.baseChange F).repr z).support c (by
    intro i hci
    rw [Finsupp.mem_support_iff]
    intro hi
    apply hci
    exact (algebraMap K F).injective ((hc i).trans (hi.trans (map_zero _).symm)))
  refine ⟨b.repr.symm d, (b.baseChange F).repr.injective ?_⟩
  ext i
  change coord b (embed K F A (b.repr.symm d)) i = coord b z i
  rw [coord_embed, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]
  exact hc i

lemma coord_nonzero (b : Module.Basis ι K A) {z : ScalarExtension K F A}
    (hz : z ≠ 0) : ∃ i, coord b z i ≠ 0 := by
  classical
  by_contra! h
  apply hz
  apply (b.baseChange F).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  exact h i

noncomputable def contract (e : F →ₗ[K] K) : ScalarExtension K F A →ₗ[K] A :=
  (TensorProduct.lid K A).toLinearMap.comp (TensorProduct.map e LinearMap.id)

lemma contract_tmul (e : F →ₗ[K] K) (f : F) (a : A) :
    contract e (f ⊗ₜ[K] a) = e f • a := by
  simp [contract]

lemma contract_embed (e : F →ₗ[K] K) (a : A) :
    contract e (embed K F A a) = e 1 • a :=
  contract_tmul e 1 a

lemma contract_mul_embed (e : F →ₗ[K] K) (a : A) (z : ScalarExtension K F A) :
    contract e (z * embed K F A a) = contract e z * a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    rw [embed_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      contract_tmul, contract_tmul, smul_mul_assoc]
  | add x y hx hy => simp [add_mul, hx, hy]

lemma contract_embed_mul (e : F →ₗ[K] K) (a : A) (z : ScalarExtension K F A) :
    contract e (embed K F A a * z) = a * contract e z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    rw [embed_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      contract_tmul, contract_tmul, mul_smul_comm]
  | add x y hx hy => simp [mul_add, hx, hy]

lemma contract_baseChange (e : F →ₗ[K] K) (t : A →ₗ[K] A) (z : ScalarExtension K F A) :
    contract e (t.baseChange F z) = t (contract e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f a => simp [LinearMap.baseChange_tmul, contract_tmul]
  | add x y hx hy => simp [hx, hy]

lemma coord_contract (e : F →ₗ[K] K) (b : Module.Basis ι K A)
    (z : ScalarExtension K F A) (i : ι) :
    b.repr (contract e z) i = e (coord b z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [coord]
  | tmul f a =>
    simp [coord, contract_tmul, smul_eq_mul, mul_comm]
  | add x y hx hy =>
    simp only [coord] at hx hy ⊢
    simp [hx, hy]

lemma embed_injective : Function.Injective (embed K F A) :=
  Algebra.TensorProduct.includeRight_injective (algebraMap K F).injective

lemma isUnit_of_embed {a : A} (ha : IsUnit (embed K F A a)) : IsUnit a := by
  obtain ⟨e, he⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : F) ≠ 0)
  obtain ⟨v, hv⟩ := ha
  have hl : a * contract e (↑v⁻¹ : ScalarExtension K F A) = 1 := by
    rw [← contract_embed_mul, ← hv, Units.mul_inv, ← map_one (embed K F A),
      contract_embed, he, one_smul]
  have hr : contract e (↑v⁻¹ : ScalarExtension K F A) * a = 1 := by
    rw [← contract_mul_embed, ← hv, Units.inv_mul, ← map_one (embed K F A),
      contract_embed, he, one_smul]
  exact ⟨⟨a, _, hl, hr⟩, rfl⟩

lemma eq_baseChange {s : ScalarExtension K F A →ₗ[F] ScalarExtension K F A}
    {t : A →ₗ[K] A} (h : ∀ a, s (embed K F A a) = embed K F A (t a)) :
    t.baseChange F = s := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro f a
  have hf : f • embed K F A a = f ⊗ₜ[K] a := by
    rw [embed_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← hf, map_smul, map_smul, baseChange_embed, h]

lemma unitary_of_baseChange {s : ScalarExtension K F A →ₗ[F] ScalarExtension K F A}
    (hs : Unitary s) {t : A →ₗ[K] A} (h : t.baseChange F = s) : Unitary t := by
  have ht (a : A) : s (embed K F A a) = embed K F A (t a) :=
    h ▸ baseChange_embed t a
  refine ⟨embed_injective (K := K) (F := F) (by rw [← ht, map_one, hs.1]), ?_, ?_, ?_⟩
  · intro x y
    apply embed_injective (K := K) (F := F)
    rw [← ht, map_mul, hs.2.1, map_mul, ht, ht]
  · intro x
    apply embed_injective (K := K) (F := F)
    rw [← ht, ← ht, hs.2.2.1 (embed K F A x)]
  · intro z hz htz
    have hc (x : ScalarExtension K F A) : embed K F A z * x = x * embed K F A z := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul f a => simp [embed_tmul, Algebra.TensorProduct.tmul_mul_tmul, hz a]
      | add x y hx hy => simp [mul_add, add_mul, hx, hy]
    obtain ⟨c, hc⟩ := hs.2.2.2 _ hc (by rw [ht, htz])
    obtain ⟨e, he⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : F) ≠ 0)
    refine ⟨e c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    have hc' := congrArg (contract (A := A) e) hc
    rw [Algebra.TensorProduct.algebraMap_apply, contract_tmul, contract_embed, he, one_smul] at hc'
    exact hc'

lemma descends_iff_coordinates
    (b : Module.Basis ι K A)
    (s : ScalarExtension K F A →ₗ[F] ScalarExtension K F A) (hs : Unitary s) :
    Descends s ↔
      ∀ i j, ∃ c : K, algebraMap K F c = coord b (s (embed K F A (b j))) i := by
  classical
  constructor
  · rintro ⟨t, _, rfl⟩ i j
    rw [baseChange_embed, coord_embed]
    exact ⟨_, rfl⟩
  · intro h
    choose a ha using fun j => exists_embed_eq b _ (fun i => h i j)
    let t := b.constr K a
    have hb : ∀ x, s (embed K F A x) = embed K F A (t x) := by
      let g := (s.restrictScalars K).comp (embed K F A).toLinearMap
      have he : g = (embed K F A).toLinearMap.comp t := by
        apply b.ext
        intro j
        change s (embed K F A (b j)) = embed K F A (t (b j))
        rw [Module.Basis.constr_basis]
        exact (ha j).symm
      exact fun x => DFunLike.congr_fun he x
    have he := eq_baseChange hb
    exact ⟨t, unitary_of_baseChange hs he, he⟩

lemma symmetric_intertwiner_scalar {k C : Type*} [Field k] [Ring C] [Algebra k C]
    {s t : C →ₗ[k] C} (hs : Unitary s) (u : Cˣ) (hu : t u = u)
    (h : ∀ x, s x * (u : C) = (u : C) * t x)
    {w : C} (hw : t w = w) (hw' : ∀ x, s x * w = w * t x) :
    ∃ c : k, w = c • (u : C) := by
  let z : C := w * (↑u⁻¹ : C)
  have hz : z * (u : C) = w := by simp [z, mul_assoc]
  have hc' (x : C) : s x * z = z * s x := by
    apply u.isUnit.mul_left_injective
    change (s x * z) * (u : C) = (z * s x) * (u : C)
    rw [mul_assoc, hz, mul_assoc, h, ← mul_assoc, hz, hw']
  have hc (x : C) : z * x = x * z := by
    simpa only [hs.2.2.1 x] using (hc' (s x)).symm
  have hsu : s u = u := by
    apply u.isUnit.mul_left_injective
    change s (u : C) * (u : C) = (u : C) * (u : C)
    rw [h, hu]
  have hsz : s z = z := by
    apply u.isUnit.mul_right_injective
    change (u : C) * s z = (u : C) * z
    calc
      (u : C) * s z = s w := by rw [← hsu, ← hs.2.1, hz]
      _ = (u : C) * z := by
        apply u.isUnit.mul_left_injective
        change s w * (u : C) = ((u : C) * z) * (u : C)
        rw [h, hw, mul_assoc, hz]
  obtain ⟨c, hc⟩ := hs.2.2.2 z hc hsz
  exact ⟨c, by rw [Algebra.smul_def, hc, hz]⟩

lemma descends_iff_twist
    (b : Module.Basis ι K A) [Nontrivial A]
    (s : ScalarExtension K F A →ₗ[F] ScalarExtension K F A) (hs : Unitary s)
    (t : A →ₗ[K] A) (u : (ScalarExtension K F A)ˣ)
    (hu : t.baseChange F (u : ScalarExtension K F A) = u)
    (h : ∀ x, s x * (u : ScalarExtension K F A) = (u : ScalarExtension K F A) *
        t.baseChange F x) :
    Descends s ↔ ∃ (v : Aˣ) (c : Fˣ), embed K F A (v : A) = (c : F) •
      (u : ScalarExtension K F A) := by
  let : Nontrivial (ScalarExtension K F A) :=
    Function.Injective.nontrivial (embed_injective (K := K) (F := F) (A := A))
  constructor
  · rintro ⟨r, _, rfl⟩
    obtain ⟨i, hi⟩ := coord_nonzero b u.ne_zero
    obtain ⟨e, he⟩ := Module.Projective.exists_dual_eq_one K hi
    let a : A := contract e (u : ScalarExtension K F A)
    have ha : a ≠ 0 := by
      intro ha
      have hh := coord_contract e b (u : ScalarExtension K F A) i
      change b.repr a i = _ at hh
      rw [he, ha] at hh
      simp at hh
    have hat : t a = a := by
      change t (contract e (u : ScalarExtension K F A)) = contract e (u : ScalarExtension K F A)
      rw [← contract_baseChange, hu]
    have har (x : A) : r x * a = a * t x := by
      have hh := congrArg (contract (A := A) e) (h (embed K F A x))
      rw [baseChange_embed, baseChange_embed, contract_embed_mul, contract_mul_embed] at hh
      exact hh
    have hae (x : ScalarExtension K F A) :
        r.baseChange F x * embed K F A a = embed K F A a * t.baseChange F x := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul f x =>
        simp only [LinearMap.baseChange_tmul, embed_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul, har]
      | add x y hx hy => simp [add_mul, mul_add, hx, hy]
    obtain ⟨c, hc⟩ := symmetric_intertwiner_scalar hs u hu h
      (by rw [baseChange_embed, hat]) hae
    have hcn : c ≠ 0 := by
      intro hzero
      apply ha
      apply embed_injective (K := K) (F := F)
      simp [hc, hzero]
    have hau : IsUnit (embed K F A a) := by
      rw [hc, Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.mpr hcn).map (algebraMap F _)).mul u.isUnit
    obtain ⟨v, hv⟩ := isUnit_of_embed hau
    exact ⟨v, Units.mk0 c hcn, hv ▸ hc⟩
  · rintro ⟨v, c, hv⟩
    let r : A →ₗ[K] A := (LinearMap.mulRight K (↑v⁻¹ : A)).comp
      ((LinearMap.mulLeft K (v : A)).comp t)
    have he (x : A) : s (embed K F A x) = embed K F A (r x) := by
      apply ((v.isUnit.map (embed K F A)).mul_left_injective)
      change s (embed K F A x) * embed K F A (v : A) =
        embed K F A (r x) * embed K F A (v : A)
      have hr : r x * (v : A) = (v : A) * t x := by
        change ((v : A) * t x) * (↑v⁻¹ : A) * (v : A) = _
        simp [mul_assoc]
      rw [← map_mul, hr, map_mul, hv, mul_smul_comm, smul_mul_assoc, h, baseChange_embed]
    have hr := eq_baseChange he
    exact ⟨r, unitary_of_baseChange hs hr, hr⟩

lemma twist_iff_projective (b : Module.Basis ι K A) [Nontrivial A]
    (u : (ScalarExtension K F A)ˣ) :
    (∃ (v : Aˣ) (c : Fˣ), embed K F A (v : A) = (c : F) • (u : ScalarExtension K F A)) ↔
    (∃ p, coord b (u : ScalarExtension K F A) p ≠ 0 ∧
        ∀ i, ∃ c : K, algebraMap K F c = coord b (u : ScalarExtension K F A) i /
          coord b (u : ScalarExtension K F A) p) := by
  let : Nontrivial (ScalarExtension K F A) :=
    Function.Injective.nontrivial (embed_injective (K := K) (F := F) (A := A))
  have hsmul (c : F) (i : ι) :
      coord b (c • (u : ScalarExtension K F A)) i = c * coord b (u : ScalarExtension K F A) i := by
    simp [coord, smul_eq_mul]
  constructor
  · rintro ⟨v, c, hv⟩
    obtain ⟨p, hp⟩ := coord_nonzero b u.ne_zero
    have hh (i : ι) :
        algebraMap K F (b.repr (v : A) i) = (c : F) * coord b (u : ScalarExtension K F A) i := by
      rw [← coord_embed (F := F), hv, hsmul]
    refine ⟨p, hp, fun i => ⟨b.repr (v : A) i / b.repr (v : A) p, ?_⟩⟩
    rw [map_div₀, hh, hh, mul_div_mul_left _ _ c.ne_zero]
  · rintro ⟨p, hp, h⟩
    let c : Fˣ := Units.mk0 _ (inv_ne_zero hp)
    obtain ⟨a, ha⟩ := exists_embed_eq b ((c : F) • (u : ScalarExtension K F A)) (by
      intro i
      rw [hsmul, show (c : F) = (coord b (u : ScalarExtension K F A) p)⁻¹ from rfl,
        mul_comm, ← div_eq_mul_inv]
      exact h i)
    have hau : IsUnit (embed K F A a) := by
      rw [ha, Algebra.smul_def]
      exact (c.isUnit.map (algebraMap F _)).mul u.isUnit
    obtain ⟨v, hv⟩ := isUnit_of_embed hau
    exact ⟨v, c, hv ▸ ha⟩

end OMA.Aux_mo_440090

theorem OMA.solution : type_of% @OMA.S_mo_440090.main := by
  intro K F A _ _ _ _ _ ι _ _ b s hs
  refine ⟨OMA.Aux_mo_440090.descends_iff_coordinates b s hs, ?_⟩
  intro t _ u hu h
  have ht := OMA.Aux_mo_440090.descends_iff_twist b s hs t u hu h
  exact ⟨ht, ht.trans (OMA.Aux_mo_440090.twist_iff_projective b u)⟩
