import OMAStatements.S_mo_429742
import Mathlib

namespace D8PolyDegree
open OMA.S_mo_429742
variable {X : Type} [CommGroup X]
lemma rep_power {f : X → X} {n : ℕ} (hf : IsRep f n) : ∃ c : X, ∀ x, f x=c*x^n := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a 0*(∏ i : Fin n,a i.succ),?_⟩
  intro x
  rw [ha x,List.prod_ofFn,Finset.prod_mul_distrib,Finset.prod_const]
  simp only [Finset.card_univ,Fintype.card_fin]
  ac_rfl
lemma power_rep (c : X) (n : ℕ) : IsRep (fun x : X => c*x^n) n := by
  refine ⟨fun i => if i=0 then c else 1,?_⟩
  intro x
  simp [List.prod_ofFn]
lemma exponent_pos [Finite X] : 0<Monoid.exponent X :=
  Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
lemma bound [Finite X] (f : X → X) (hf : IsPoly f) : deg f≤Monoid.exponent X := by
  obtain ⟨n,hn,hrep⟩ := hf
  obtain ⟨c,hc⟩ := rep_power hrep
  let e := Monoid.exponent X
  have he : 0<e := exponent_pos
  let k := if n%e=0 then e else n%e
  have hkpos : 1≤k := by
    dsimp [k]
    split_ifs with h
    · omega
    · omega
  have hkle : k≤e := by
    dsimp [k]
    split_ifs with h
    · rfl
    · exact (Nat.mod_lt n he).le
  have hp (x : X) : x^n=x^k := by
    rw [Monoid.pow_eq_mod_exponent]
    dsimp [k,e]
    split_ifs with h
    · rw [h,pow_zero,Monoid.pow_exponent_eq_one]
    · rfl
  have hfk : f=(fun x : X => c*x^k) := by funext x; rw [hc,hp]
  have hm : k ∈ {m : ℕ | 1 ≤ m ∧ IsRep f m} := ⟨hkpos,by rw [hfk]; exact power_rep c k⟩
  exact (Nat.sInf_le hm).trans hkle
lemma one_degree [Finite X] : deg (fun _ : X => (1 : X))=Monoid.exponent X := by
  have hrep : IsRep (fun _ : X => (1 : X)) (Monoid.exponent X) := by
    have hh := power_rep (1 : X) (Monoid.exponent X)
    simpa only [Monoid.pow_exponent_eq_one,one_mul] using hh
  have hf : IsPoly (fun _ : X => (1 : X)) := ⟨Monoid.exponent X,exponent_pos,hrep⟩
  apply le_antisymm (bound _ hf)
  have hnon : {n : ℕ | 1 ≤ n ∧ IsRep (fun _ : X => (1 : X)) n}.Nonempty := hf
  have hd := Nat.sInf_mem hnon
  change 1 ≤ deg (fun _ : X => (1 : X)) ∧ IsRep (fun _ : X => (1 : X)) (deg (fun _ : X => (1 : X))) at hd
  obtain ⟨c,hc⟩ := rep_power hd.2
  have hc1 : c=1 := by simpa using (hc (1 : X)).symm
  have hpow (x : X) : x^deg (fun _ : X => (1 : X))=1 := by
    simpa [hc1] using (hc x).symm
  exact Nat.le_of_dvd hd.1 (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)
lemma full : type_of% @OMA.S_mo_429742.main := by
  intro X _ _
  exact ⟨bound,one_degree⟩
end D8PolyDegree


theorem OMA.solution : type_of% @OMA.S_mo_429742.main := D8PolyDegree.full
