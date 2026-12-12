import OMAStatements.S_mo_330263
import Mathlib

/-!
# Orthogonality on the lift fibers

A shift by a vector with nonzero pairing kills the inner sum. Summing
a second time over the full dual space retains only the zero tangent
vector in each fiber. This gives the exact first moment of the majorant
even for arbitrary, varying tangent dimensions. Finally group the
remaining terms by tangent dimension to obtain the stratification bound.

The additive character normalization agrees with the one in this
repository's Erdős 142 lower-bound fourth-moment calculation
(Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H1.R1.H2.R3.H3.R1.H1).
-/

namespace PrimeSquare
open OMA.S_mo_330263 Finset
open scoped Classical
noncomputable section
variable {p n : ℕ} [Fact p.Prime]

/-- Translation by a direction with nonzero pairing forces cancellation. -/
lemma cancel {G : Type} [AddCommGroup G] [Fintype G]
    (u : G → ZMod p) (h : ∀ x y, u (x+y)=u x+u y)
    (a : G) (ha : u a ≠ 0) : ∑ x, ZMod.stdAddChar (u x) = 0 := by
  have t := Equiv.sum_comp (Equiv.addLeft a) (fun x => ZMod.stdAddChar (u x))
  change ∑ x, ZMod.stdAddChar (u (a+x)) = _ at t
  simp_rw [h,AddChar.map_add_eq_mul,←mul_sum] at t
  have nz : ZMod.stdAddChar (u a) - 1 ≠ 0 := by
    rw [sub_ne_zero,← (ZMod.stdAddChar (N:=p)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne ha
  exact (mul_eq_zero.mp (show (ZMod.stdAddChar (u a)-1)*
    (∑ x, ZMod.stdAddChar (u x))=0 by rw [sub_mul,one_mul,t,sub_self])).resolve_left nz

lemma local_sum (W : Space p n) (h : V p n) :
    (∑ t : W, ZMod.stdAddChar (pairing h t.val)) = (cost W h:ℂ) := by
  by_cases u : ann W h
  · unfold ann at u
    have k : Fintype.card W = p^(rk W) := by
      rw [Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card];rfl
    simp [u,AddChar.map_zero_eq_one,cost,show ann W h from u,k]
  · rw [cost,if_neg u,Nat.cast_zero]
    unfold ann at u
    push Not at u
    obtain ⟨a,ha⟩ := u
    exact cancel (fun t : W => pairing h t.val)
      (by intro i j;simp [pairing,mul_add,sum_add_distrib]) a ha

lemma all_sum (t : V p n) :
    ∑ h : V p n, ZMod.stdAddChar (pairing h t) = if t = 0 then (p:ℂ)^n else 0 := by
  by_cases u : t = 0
  · subst t
    simp [pairing,AddChar.map_zero_eq_one,V,ZMod.card]
  rw [if_neg u]
  obtain ⟨i,w⟩ : ∃ i, t i ≠ 0 := by
    by_contra! h
    exact u (funext h)
  have e : pairing (Pi.single i 1) t = t i := by simp [pairing,Pi.single_apply,ite_mul]
  exact cancel (fun h => pairing h t)
    (by intro i j;simp [pairing,add_mul,sum_add_distrib]) (Pi.single i 1) (e.symm ▸ w)

lemma row (W : Space p n) : ∑ h : V p n, cost W h = p^n := by
  apply Nat.cast_injective (R:=ℂ)
  rw [Nat.cast_sum,Nat.cast_pow]
  simp_rw [←local_sum]
  rw [sum_comm]
  simp_rw [all_sum]
  have e (x : W) : x.val = 0 ↔ x = 0 := by exact Submodule.coe_eq_zero
  simp [e]
end
end PrimeSquare

namespace PrimeSquare
open OMA.S_mo_330263 Finset
open scoped Classical
noncomputable section
variable {p n : ℕ} [Fact p.Prime] (A : Finset (V p n)) (T : V p n → Space p n)

lemma mass : ∑ h, budget A T h = A.card*p^n := by
  unfold budget
  rw [sum_comm]
  simp only [row,sum_const,smul_eq_mul]

lemma tail (L : ℕ) : (univ.filter fun h => L ≤ budget A T h).card * L ≤ A.card * p^n := by
  let S := univ.filter fun h => L ≤ budget A T h
  calc
    _ = ∑ _h ∈ S, L := by simp [S]
    _ ≤ ∑ h ∈ S, budget A T h := sum_le_sum fun h u => (mem_filter.mp u).2
    _ ≤ _ := by rw [←mass A T];exact sum_le_sum_of_subset (subset_univ S)

lemma bound (h : V p n) (w : V p n → ℂ) (hw : ∀ x ∈ A, ‖w x‖ ≤ 1) :
    ‖exponential A T h w‖ ≤ (budget A T h:ℝ) := by
  unfold budget exponential
  rw [Nat.cast_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro x hx
  rw [←mul_sum,local_sum,norm_mul,Complex.norm_natCast]
  exact mul_le_of_le_one_left (by positivity) (hw x hx)

lemma breakdown (h : V p n) :
    budget A T h = ∑ e ∈ range (n+1), (fiber A T h e).card * p^e := by
  have small (x : V p n) (_ : x ∈ A) : rk (T x) ∈ range (n+1) := by
    rw [mem_range,Nat.lt_succ_iff]
    have b := (T x).finrank_le
    simpa [rk,V,Module.finrank_pi] using b
  rw [budget,←sum_fiberwise_of_maps_to (g:=fun x => rk (T x)) small]
  apply sum_congr rfl
  intro e _
  let F := A.filter fun x => rk (T x) = e
  have q : fiber A T h e = F.filter fun x => ann (T x) h := by
    simp [F,fiber,filter_filter]
  calc
    _ = ∑ x ∈ F, if ann (T x) h then p^e else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [cost,(mem_filter.mp hx).2]
    _ = _ := by rw [←sum_filter,q,sum_const,smul_eq_mul]

end
end PrimeSquare
open OMA.S_mo_330263 Finset
open scoped Classical
theorem OMA.solution : type_of% @OMA.S_mo_330263.main := by
  intro p n _ A T
  refine ⟨PrimeSquare.mass A T,PrimeSquare.tail A T,?_⟩
  intro h w hw
  have u := PrimeSquare.bound A T h w hw
  have v := PrimeSquare.breakdown A T h
  refine ⟨u,v,?_⟩
  intro d j C b
  apply u.trans
  rw [v,Nat.cast_le]
  refine (sum_le_sum (fun e he => b e (Nat.lt_succ_iff.mp (mem_range.mp he)))).trans_eq ?_
  rw [sum_const,card_range,smul_eq_mul,mul_assoc]
