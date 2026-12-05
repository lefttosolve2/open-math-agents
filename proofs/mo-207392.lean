import OMAStatements.S_mo_207392
import Mathlib
open scoped nonZeroDivisors
private theorem fracmem {L : Type*} [Field L] (W : ValuationSubring L) {a s x : L}
    (ha : a ∈ W) (hs : s ∈ W) (hu : IsUnit (⟨s,hs⟩ : W)) (he : x*s=a) : x ∈ W := by
  obtain ⟨u,hu⟩ := hu
  have hh : s * ((↑(u⁻¹) : W) : L) = 1 := by
    change ((⟨s,hs⟩ : W) * (↑(u⁻¹) : W) : W).val = 1
    rw [← hu]; simp
  have e : x = a * ((↑(u⁻¹) : W) : L) := by rw [← he, mul_assoc, hh, mul_one]
  rw [e]; exact W.toSubring.mul_mem ha (↑(u⁻¹) : W).property

theorem OMA.solution : type_of% @OMA.S_mo_207392.main := by
  classical
  intro L _ A B h _ _ _ hi W hW hA
  letI : Algebra A W := (Subring.inclusion hA).toAlgebra
  haveI : IsScalarTower A W L := IsScalarTower.of_algebraMap_eq' rfl
  have hB : B ≤ W.toSubring := by
    intro b hb
    obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((hi ⟨b,hb⟩).tower_top (A := W))
    change (y : L) = b at hy
    rw [← hy]; exact y.property
  let g : B →+* W := Subring.inclusion hB
  let P := (IsLocalRing.maximalIdeal W).comap g
  haveI hp : P.IsPrime := Ideal.comap_isPrime _ _
  have unitcrit (s : B) : s ∉ P ↔ IsUnit (g s) := by simp [P, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hn : P ≠ ⊥ := by
    intro hz
    obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible W
    obtain ⟨a,s,hs,he⟩ := IsFractionRing.div_surjective B (π : L)⁻¹
    have hs0 : (s:L) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero hs)
    have hm : (π : L)⁻¹ * (s:L) = a := (eq_div_iff hs0).mp he.symm
    have hx := fracmem W (hB a.property) (hB s.property) ((unitcrit s).mp (by simpa [hz] using nonZeroDivisors.ne_zero hs)) hm
    apply hπ.not_isUnit
    apply IsUnit.of_mul_eq_one (⟨_,hx⟩ : W)
    ext; exact mul_inv_cancel₀ (by exact_mod_cast hπ.ne_zero)
  haveI hmax := hp.isMaximal hn
  letI : Algebra A B := (Subring.inclusion h).toAlgebra
  haveI : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsIntegral A B := ⟨fun b => (isIntegral_algebraMap_iff (IsFractionRing.injective B L)).mp (hi b)⟩
  refine ⟨P,hmax,IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under A P),?_⟩
  intro x
  constructor
  · intro hx
    let R := Localization.AtPrime P
    let hu (s : P.primeCompl) : IsUnit (g s) := (unitcrit s).mp s.property
    let F : R →+* W := IsLocalization.lift hu
    have hF (a : B) : F (algebraMap B R a) = g a := IsLocalization.lift_eq hu a
    obtain ⟨a,s,hs,he⟩ := IsFractionRing.div_surjective B x
    have hs0 : (s:L) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero hs)
    have hm : x * (s:L) = a := (eq_div_iff hs0).mp he.symm
    have casesD : algebraMap B R s ∣ algebraMap B R a ∨ algebraMap B R a ∣ algebraMap B R s := by
      haveI : Fact (P ≠ ⊥) := ⟨hn⟩
      haveI : ValuationRing R := inferInstanceAs (ValuationRing (Localization.AtPrime P))
      obtain ⟨c,hc | hc⟩ := ValuationRing.cond (algebraMap B R s) (algebraMap B R a)
      · exact Or.inl ⟨c,hc.symm⟩
      · exact Or.inr ⟨c,hc.symm⟩ 
    rcases casesD with ⟨t,ht⟩ | ⟨t,ht⟩
    · obtain ⟨⟨b,d⟩,hd⟩ := IsLocalization.surj P.primeCompl t
      refine ⟨b,d,d.property,?_⟩
      have e := congrArg F ht
      have v := congrArg F hd
      simp only [map_mul,hF] at e v
      have e' : (a:L) = (s:L) * (F t : L) := congrArg Subtype.val e
      have v' : (F t : L) * (d.val:L) = b := congrArg Subtype.val v
      have hh : x = (F t : L) := by apply mul_right_cancel₀ hs0; rw [hm,e',mul_comm]
      rwa [hh]
    · obtain ⟨⟨b,d⟩,hd⟩ := IsLocalization.surj P.primeCompl t
      have e := congrArg F ht
      have v := congrArg F hd
      simp only [map_mul,hF] at e v
      have e' : (s:L) = (a:L) * (F t : L) := congrArg Subtype.val e
      have v' : (F t : L) * (d.val:L) = b := congrArg Subtype.val v
      have eq1 : x * (F t : L) = 1 := by apply mul_left_cancel₀ hs0; calc
        (s:L) * (x * (F t : L)) = (x * s) * (F t : L) := by ring
        _ = _ := by rw [hm,← e',mul_one]
      have u : IsUnit (F t) := IsUnit.of_mul_eq_one (⟨x,hx⟩ : W) (Subtype.ext (by change (F t:L)*x=1; rwa [mul_comm]))
      refine ⟨d,b,(unitcrit b).mpr (v ▸ u.mul (hu d)),?_⟩
      rw [← v',← mul_assoc,eq1,one_mul]
  · rintro ⟨a,s,hs,he⟩
    exact fracmem W (hB a.property) (hB s.property) ((unitcrit s).mp hs) he
