import OMAStatements.S_mo_294657
import Mathlib

open OMA.S_mo_294657

namespace OMA.P_mo_294657

lemma torsionFree {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (hn : 0 < n) {v : V} (hv : n • v = 0) : v = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hv
  exact (smul_eq_zero.mp hv).resolve_left (by exact_mod_cast (Nat.ne_of_gt hn))

lemma embed {H V : Type} [AddCommGroup H] [AddCommGroup V]
    (S : AddSubgroup H) (f : H →+ V) (hf : ∀ h, h ∈ S ↔ f h = 0) :
    ∃ g : (H ⧸ S) →+ V, Function.Injective g := by
  have he : S = f.ker := by
    ext h
    exact hf h
  refine ⟨QuotientAddGroup.lift S f he.le, ?_⟩
  exact (QuotientAddGroup.injective_lift_iff S f he.le).mpr he

lemma obstruction (A H : Type) [AddCommGroup A] [AddCommGroup H]
    (c : A →+ H) (hc : ∃ (h : H) (n : ℕ), 0 < n ∧ n • h = 0 ∧ h ∉ c.range)
    (V : Type) [AddCommGroup V] [Module ℂ V] (φ : (H ⧸ c.range) →+ V) :
    ¬ Function.Injective φ := by
  rintro hinj
  obtain ⟨h,n,hn,hzero,hout⟩ := hc
  have hx : n • (QuotientAddGroup.mk' c.range h) = 0 := by
    rw [← map_nsmul, hzero, map_zero]
  have hy : n • φ (QuotientAddGroup.mk' c.range h) = 0 := by
    rw [← map_nsmul, hx, map_zero]
  have hz : QuotientAddGroup.mk' c.range h = 0 :=
    hinj (by rw [map_zero]; exact torsionFree hn hy)
  exact hout ((QuotientAddGroup.eq_zero_iff h).mp hz)

lemma witness : ∃ h : ℤ × (ℤ ⧸ mulTwoHom.range),
        (2 : ℕ) • h = 0 ∧ h ∉ torsionWitnessMap.range := by
  let q := QuotientAddGroup.mk' mulTwoHom.range
  have h1 : q 1 ≠ 0 := by
    intro hz
    have hm : (1 : ℤ) ∈ mulTwoHom.range := (QuotientAddGroup.eq_zero_iff 1).mp hz
    obtain ⟨k,hk⟩ := hm
    change 2 * k = 1 at hk
    omega
  have h2 : (2 : ℕ) • q 1 = 0 := by
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨1, by norm_num [mulTwoHom]⟩
  refine ⟨(0,q 1), ?_, ?_⟩
  · exact Prod.ext (by simp) h2
  · rintro ⟨k,hk⟩
    exact h1 (congrArg Prod.snd hk).symm

lemma deligne_iff {r : ℕ} {dim : Fin (2*r+1) → ℕ}
    {hsym : ∀ p, dim (oppIndex p) = dim p} {v : HodgeSpace r dim}
    (hv : IsRealHodgeClass hsym v) :
    IsHodgeRRClass v ↔ projDeligne v = 0 := by
  constructor
  · intro h
    funext p
    exact h ⟨p.val, by have := p.isLt; omega⟩ (Nat.ne_of_lt p.isLt)
  · intro h p hp
    have low (k : Fin (2*r+1)) (hk : k.val < r) : v k = 0 := by
      have he := congrFun h (⟨k.val,hk⟩ : Fin r)
      exact he
    by_cases hl : p.val < r
    · exact low p hl
    · have ho : (oppIndex p).val < r := by
        change 2*r - p.val < r
        have := p.isLt
        omega
      have he := low (oppIndex p) ho
      funext j
      have hj := hv p j
      rw [he] at hj
      change (0 : ℂ) = star (v p j) at hj
      exact star_eq_zero.mp hj.symm

lemma larger (r : ℕ) (hr : 2 ≤ r) :
    ∃ (dim : Fin (2*r+1) → ℕ)
      (hsym : ∀ p : Fin (2*r+1), dim (oppIndex p) = dim p)
      (v : HodgeSpace r dim),
      dim ⟨0,Nat.zero_lt_succ (2*r)⟩ = 0 ∧ IsRealHodgeClass hsym v ∧
      projH02r v = 0 ∧ ¬ IsHodgeRRClass v ∧ projDeligne v ≠ 0 := by
  let dim : Fin (2*r+1) → ℕ := fun p => if 0 < p.val ∧ p.val < 2*r then 1 else 0
  have hsym (p : Fin (2*r+1)) : dim (oppIndex p) = dim p := by
    have := p.isLt
    change (if 0 < 2*r - p.val ∧ 2*r - p.val < 2*r then 1 else 0) =
      (if 0 < p.val ∧ p.val < 2*r then 1 else 0)
    have he : (0 < 2*r - p.val ∧ 2*r - p.val < 2*r) ↔
        (0 < p.val ∧ p.val < 2*r) := by omega
    by_cases h : 0 < p.val ∧ p.val < 2*r
    · rw [if_pos (he.mpr h), if_pos h]
    · rw [if_neg (fun hh => h (he.mp hh)), if_neg h]
  let v : HodgeSpace r dim := fun _ _ => 1
  have h0 : dim ⟨0,Nat.zero_lt_succ (2*r)⟩ = 0 := by simp [dim]
  have hv : IsRealHodgeClass hsym v := by
    intro p j
    change (1 : ℂ) = starRingEnd ℂ 1
    simp
  have hn : ¬ IsHodgeRRClass v := by
    intro h
    let p : Fin (2*r+1) := ⟨1,by omega⟩
    have hd : dim p = 1 := by
      change (if 0 < 1 ∧ 1 < 2*r then 1 else 0) = 1
      rw [if_pos (by omega)]
    let j : Fin (dim p) := ⟨0,by omega⟩
    have hbad : (1 : ℂ) = 0 := congrFun (h p (by change 1 ≠ r; omega)) j
    exact one_ne_zero hbad
  refine ⟨dim,hsym,v,h0,hv,?_,hn,?_⟩
  · funext j
    exact False.elim (by have := j.isLt; omega)
  · intro h
    exact hn ((deligne_iff hv).mpr h)

end OMA.P_mo_294657

open OMA.P_mo_294657

theorem OMA.solution : type_of% @OMA.S_mo_294657.main := by
  refine ⟨?_,⟨obstruction,witness,?_⟩,⟨?_,larger⟩,?_⟩
  · intro A H V _ _ _ _ c α hex
    obtain ⟨φ,hφ⟩ := embed c.range α hex
    refine ⟨⟨φ,hφ⟩,?_,?_⟩
    · intro n hn x hx
      apply hφ
      rw [map_zero]
      apply torsionFree hn
      rw [← map_nsmul,hx,map_zero]
    · intro n hn h hh
      apply (hex h).mpr
      apply torsionFree hn
      rw [← map_nsmul,hh,map_zero]
  · exact obstruction _ _ torsionWitnessMap (by obtain ⟨h,hh,hout⟩ := witness; exact ⟨h,2,by omega,hh,hout⟩)
  · intro dim hsym v hv
    rw [deligne_iff hv]
    constructor
    · intro h
      exact congrFun h (0 : Fin 1)
    · intro h
      funext p
      have hp : p = 0 := Subsingleton.elim _ _
      subst p
      exact h
  · intro r dim hsym H _ iota hi
    let f : H →+ ((p : Fin r) → Fin (dim ⟨p.val, by have := p.isLt; omega⟩) → ℂ) :=
      { toFun := fun h => projDeligne (iota h)
        map_zero' := by funext p j; simp [projDeligne]
        map_add' := by intro a b; funext p j; simp [projDeligne] }
    have he (h : H) : h ∈ hodgeSubgroup iota ↔ projDeligne (iota h) = 0 :=
      deligne_iff (hi h)
    exact ⟨he,embed (hodgeSubgroup iota) f he⟩
