import OMAStatements.S_mo_249668
import Mathlib

open Matrix

/-!
A finite-index subgroup contains a positive power of each upper unipotent matrix.
Two independent integral coordinates give two such powers that satisfy no nontrivial
power relation. Their ambient unipotent subgroup is abelian, so its intersection with
a free subgroup would be both free and cyclic, which forces a power relation.
-/

namespace FiniteIndexTransvections

private theorem cyclic_of_commuting_free (G : Type*) [Group G] [IsFreeGroup G]
    (hcomm : ∀ x y : G, x * y = y * x) : IsCyclic G := by
  classical
  obtain ⟨ι, ⟨b⟩⟩ := IsFreeGroup.nonempty_basis (G := G)
  have hsub : Subsingleton ι := ⟨fun i j => by
    have he := congrArg b.repr (hcomm (b.repr.symm (FreeGroup.of i)) (b.repr.symm (FreeGroup.of j)))
    simp only [map_mul, MulEquiv.apply_symm_apply, FreeGroup.of, FreeGroup.mul_mk, List.singleton_append] at he
    obtain ⟨w, hi, hj⟩ := FreeGroup.Red.exact.mp he
    have hwi := (FreeGroup.IsReduced.red_iff_eq (by simp : FreeGroup.IsReduced [(i, true), (j, true)])).mp hi
    have hwj := (FreeGroup.IsReduced.red_iff_eq (by simp : FreeGroup.IsReduced [(j, true), (i, true)])).mp hj
    exact congrArg (fun l : List (ι × Bool) => l.head?.map Prod.fst) (hwi.symm.trans hwj) |> Option.some.inj⟩
  let := hsub
  rcases isEmpty_or_nonempty ι with hι | hι
  · let := hι
    exact b.repr.isCyclic.mpr isCyclic_of_subsingleton
  · let := hι
    let : Unique ι := uniqueOfSubsingleton (Classical.choice hι)
    exact b.repr.isCyclic.mpr inferInstance

private theorem zero_ne_one_fin : (0 : Fin 2) ≠ 1 := by decide

private def upperUnipotent (R : Type*) [CommRing R] :
    Multiplicative R →* SpecialLinearGroup (Fin 2) R where
  toFun a := SpecialLinearGroup.transvection zero_ne_one_fin a.toAdd
  map_one' := SpecialLinearGroup.transvection_coeff_zero zero_ne_one_fin
  map_mul' a b := SpecialLinearGroup.transvection_add zero_ne_one_fin a.toAdd b.toAdd

private theorem upperUnipotent_injective (R : Type*) [CommRing R] :
    Function.Injective (upperUnipotent R) := by
  intro a b h
  have hentry := congrArg (fun A : SpecialLinearGroup (Fin 2) R => A 0 1) h
  change (SpecialLinearGroup.transvection zero_ne_one_fin a.toAdd) 0 1 =
    (SpecialLinearGroup.transvection zero_ne_one_fin b.toAdd) 0 1 at hentry
  simpa [SpecialLinearGroup.transvection_coe, zero_ne_one_fin] using hentry

private theorem not_virtually_free {R : Type*} [CommRing R] {x y : R}
    (hxy : ∀ a b : ℤ, a • x = b • y → a = 0 ∧ b = 0) :
    ¬ ∃ H : Subgroup (SpecialLinearGroup (Fin 2) R), H.FiniteIndex ∧ IsFreeGroup H := by
  rintro ⟨H, hfinite, hfree⟩
  let := hfinite
  let := hfree
  let u := upperUnipotent R
  let P := u.range.comap H.subtype
  have hcomm (a b : P) : a * b = b * a := by
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨a', ha⟩ := a.property
    obtain ⟨b', hb⟩ := b.property
    change H.subtype (a : H) * H.subtype (b : H) = H.subtype (b : H) * H.subtype (a : H)
    simpa only [map_mul, ha, hb] using congrArg u (mul_comm a' b')
  let : IsCyclic P := cyclic_of_commuting_free P hcomm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := P)
  obtain ⟨p, hp, _, hpx⟩ := H.exists_pow_mem_of_index_ne_zero
    Subgroup.FiniteIndex.index_ne_zero (u (Multiplicative.ofAdd x))
  obtain ⟨q, hq, _, hqy⟩ := H.exists_pow_mem_of_index_ne_zero
    Subgroup.FiniteIndex.index_ne_zero (u (Multiplicative.ofAdd y))
  let X : P := ⟨⟨u (Multiplicative.ofAdd x) ^ p, hpx⟩, ⟨(Multiplicative.ofAdd x) ^ p, map_pow _ _ _⟩⟩
  let Y : P := ⟨⟨u (Multiplicative.ofAdd y) ^ q, hqy⟩, ⟨(Multiplicative.ofAdd y) ^ q, map_pow _ _ _⟩⟩
  obtain ⟨a, ha⟩ := hg X
  obtain ⟨b, hb⟩ := hg Y
  change g ^ a = X at ha
  change g ^ b = Y at hb
  have hpow : X ^ b = Y ^ a := by
    rw [← ha, ← hb, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm a b]
  have hpow' := congrArg (fun z : P => ((z : H) : SpecialLinearGroup (Fin 2) R)) hpow
  change (u (Multiplicative.ofAdd x) ^ p) ^ b = (u (Multiplicative.ofAdd y) ^ q) ^ a at hpow'
  have hr : ((Multiplicative.ofAdd x) ^ p) ^ b = ((Multiplicative.ofAdd y) ^ q) ^ a :=
    (upperUnipotent_injective R) (by simpa only [map_zpow, map_pow] using hpow')
  have hrel := congrArg Multiplicative.toAdd hr
  change b • (p • x) = a • (q • y) at hrel
  simp only [← natCast_zsmul, ← mul_smul] at hrel
  have ha0 : a = 0 := (mul_eq_zero.mp (hxy _ _ hrel).2).resolve_right (by exact_mod_cast hq.ne')
  have hX : X = 1 := by simpa [ha0] using ha.symm
  have hX' := congrArg (fun z : P => ((z : H) : SpecialLinearGroup (Fin 2) R)) hX
  change u (Multiplicative.ofAdd x) ^ p = 1 at hX'
  have hx0 : (p : ℤ) • x = 0 := by
    have h := (upperUnipotent_injective R) (show u ((Multiplicative.ofAdd x) ^ p) = u 1 by
      simpa using hX')
    have hx : p • x = 0 := congrArg Multiplicative.toAdd h
    simpa only [natCast_zsmul] using hx
  have : (p : ℤ) = 0 := (hxy p 0 (by simpa using hx0)).1
  exact hp.ne' (by exact_mod_cast this)

private theorem gaussian_pair :
    ∃ x y : GaussianInt, ∀ a b : ℤ, a • x = b • y → a = 0 ∧ b = 0 := by
  refine ⟨1, ⟨0, 1⟩, fun a b h => ⟨?_, ?_⟩⟩
  · simpa [zsmul_eq_mul] using congrArg Zsqrtd.re h
  · simpa [zsmul_eq_mul] using (congrArg Zsqrtd.im h).symm

private theorem number_field_pair (K : Type*) [Field K] [NumberField K]
    (hK : 2 ≤ Module.finrank ℚ K) :
    ∃ x y : NumberField.RingOfIntegers K, ∀ a b : ℤ, a • x = b • y → a = 0 ∧ b = 0 := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)
  let b := NumberField.RingOfIntegers.basis K
  have hc : Module.finrank ℚ K = Fintype.card ι := Module.finrank_eq_card_basis (NumberField.integralBasis K)
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card ι by omega)
  refine ⟨b i, b j, fun a c h => ⟨?_, ?_⟩⟩
  · have hi := congrArg (fun z => b.repr z i) h
    change (b.repr (a • b i)) i = (b.repr (c • b j)) i at hi
    rw [map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self] at hi
    simpa [Finsupp.single_apply, hij, Ne.symm hij] using hi
  · have hj := congrArg (fun z => b.repr z j) h
    change (b.repr (a • b i)) j = (b.repr (c • b j)) j at hj
    rw [map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self] at hj
    simpa [Finsupp.single_apply, hij, Ne.symm hij] using hj.symm

end FiniteIndexTransvections

open FiniteIndexTransvections

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249668.main) := by
  rintro (h | ⟨K, _, _, hK, h⟩)
  · obtain ⟨x, y, hxy⟩ := gaussian_pair
    exact not_virtually_free hxy h
  · obtain ⟨x, y, hxy⟩ := number_field_pair K hK
    exact not_virtually_free hxy h

