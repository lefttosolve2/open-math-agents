import OMAStatements.S_mo_168241
import Mathlib

/-!
# Counting homogeneous trace-orthogonal permutations

For each admissible function take its set of ordered collisions. The
alternating sum over all subsets of that set is exactly the indicator
of injectivity. For prescribed collisions, the admissible functions form
the kernel of the displayed linear map. Rank-nullity then evaluates the
number of functions in every term.
-/

namespace CollisionCount
open Finset OMA.S_mo_168241
noncomputable section

private theorem sieve {α β : Type*} [DecidableEq β] (d : Finset α) (b : Finset β)
    (c : α → Finset β) (sub : ∀ x ∈ d, c x ⊆ b) :
    ((d.filter (fun x => c x = ∅)).card : ℤ) =
      ∑ s ∈ b.powerset, (-1 : ℤ)^s.card * ((d.filter (fun x => s ⊆ c x)).card : ℤ) := by
  classical
  calc
    _ = ∑ x ∈ d, (if c x = ∅ then (1 : ℤ) else 0) := by simp
    _ = ∑ x ∈ d, ∑ s ∈ b.powerset, (if s ⊆ c x then (-1 : ℤ)^s.card else 0) := by
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter, ← sum_powerset_neg_one_pow_card]
      congr 1
      ext s
      simp only [mem_filter, mem_powerset]
      exact ⟨fun hs => ⟨hs.trans (sub x hx),hs⟩,And.right⟩
    _ = ∑ s ∈ b.powerset, ∑ x ∈ d, (if s ⊆ c x then (-1 : ℤ)^s.card else 0) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro s _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

variable (F K : Type*) [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [DecidableEq K]

private def admissible (f : K → K) : Prop :=
  (∀ a : F, ∀ x, f (a • x) = a • f x) ∧ ∀ x, Algebra.trace F K (x * f x) = 0

private def pairs : Finset (K × K) := univ.filter fun p => p.1 ≠ p.2

private def collisions (f : K → K) : Finset (K × K) :=
  (pairs K).filter fun p => f p.1 = f p.2

omit [Field K] in
private theorem empty_iff (f : K → K) : collisions K f = ∅ ↔ Function.Bijective f := by
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro emp x y eqv
    by_contra ne
    have member : (x,y) ∈ collisions K f := by simp [collisions,pairs,ne,eqv]
    simp [emp] at member
  · intro inj
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    simp only [collisions,pairs,mem_filter,mem_univ,true_and] at hp
    exact hp.1 (inj hp.2)

omit [Fintype F] in
private theorem kernel_iff (s : Finset (K × K)) (hs : s ⊆ pairs K) (f : K → K) :
    f ∈ (equations F K s).ker ↔ admissible F K f ∧ s ⊆ collisions K f := by
  rw [LinearMap.mem_ker]
  change (_,_,_) = (0,0,0) ↔ _
  simp only [Prod.mk.injEq, funext_iff, Pi.zero_apply, sub_eq_zero]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨⟨fun a x => h₁ (a,x),h₂⟩,?_⟩
    intro p hp
    exact mem_filter.mpr ⟨hs hp,h₃ ⟨p,hp⟩⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨fun p => h₁ p.1 p.2,h₂,fun p => (mem_filter.mp (h₃ p.property)).2⟩

theorem count (dim : Module.finrank F K = 3) :
    (Nat.card {f : K → K // Function.Bijective f ∧ admissible F K f} : ℤ) =
    ∑ s ∈ (pairs K).powerset, (-1 : ℤ)^s.card *
      (Fintype.card F : ℤ)^(3 * Fintype.card K - Module.finrank F (equations F K s).range) := by
  classical
  let d := (univ : Finset (K → K)).filter (admissible F K)
  have a (f : K → K) : f ∈ d ↔ admissible F K f := by simp [d]
  have e : {f : K → K // Function.Bijective f ∧ admissible F K f} ≃
      ↥(d.filter (fun f => collisions K f = ∅)) :=
    Equiv.subtypeEquivRight fun f => by simp [a,empty_iff,and_comm]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [sieve d (pairs K) (collisions K) (fun _ _ => filter_subset _ _)]
  apply sum_congr rfl
  intro s hs
  have ek : ↥(d.filter (fun f => s ⊆ collisions K f)) ≃ ↥(equations F K s).ker :=
    Equiv.subtypeEquivRight fun f => by rw [kernel_iff F K s (mem_powerset.mp hs)]; simp [a]
  have k := Module.card_eq_pow_finrank (K := F) (V := (equations F K s).ker)
  have r := (equations F K s).finrank_range_add_finrank_ker
  have dimall : Module.finrank F (K → K) = 3 * Fintype.card K := by
    rw [Module.finrank_pi_fintype]; simp [dim, mul_comm]
  rw [dimall] at r
  have q : Module.finrank F (equations F K s).ker =
      3 * Fintype.card K - Module.finrank F (equations F K s).range := by omega
  have num : (d.filter (fun f => s ⊆ collisions K f)).card =
      (Fintype.card F) ^ (3*Fintype.card K - Module.finrank F (equations F K s).range) := by
    simpa only [Fintype.card_coe, k, q] using Fintype.card_congr ek
  rw [num, Nat.cast_pow]

end
end CollisionCount

theorem OMA.solution : type_of% @OMA.S_mo_168241.main := CollisionCount.count
