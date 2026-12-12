import FormalConjectures.ErdosProblems.«647»

/-! Count possible long-shift failures on the multiples Mt by the second
divisor moment on reduced residue classes. The factor from primes shared
with M is the reciprocal lcm sum over its divisor pairs. A surplus of
short-shift successes then yields an original witness. -/
namespace OMA.R_Erdos647_erdos_647_R8
open Finset ArithmeticFunction.sigma

def H1 : Prop := ∀ M T K : ℕ, 0 < M → M^3 ≤ T → 0 < K →
  ((((Ioc K (M*T)).biUnion (fun k => (Icc 1 T).filter (fun t => k+2 < σ 0 (M*t-k))))).card : ℝ) ≤ 32*(T:ℝ)*(1+Real.log T)^3*(∑ a∈M.divisors, ∑ b∈M.divisors, (a.lcm b:ℝ)⁻¹)/(K:ℝ)

def H2 : Prop := ∃ (M T K : ℕ) (S : Finset ℕ), 0 < M ∧ M^3 ≤ T ∧ 0 < K ∧
  (∀ t∈S, 0 < t ∧ t ≤ T ∧ 24 < M*t ∧ ∀ k : ℕ, 0 < k → k ≤ K → k ≤ M*t → σ 0 (M*t-k) ≤ k+2) ∧
  32*(T:ℝ)*(1+Real.log T)^3*(∑ a∈M.divisors, ∑ b∈M.divisors, (a.lcm b:ℝ)⁻¹)/(K:ℝ) < S.card

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647 := by
  classical
  rintro bound ⟨M,T,K,S,mp,ht,kp,good,margin⟩
  let blocked := ((Ioc K (M*T)).biUnion (fun k => (Icc 1 T).filter (fun t => k+2 < σ 0 (M*t-k))))
  have fewer : (blocked).card < S.card := by
    exact_mod_cast (bound M T K mp ht kp).trans_lt margin
  have ns : ¬S ⊆ blocked := fun sub => fewer.not_ge (card_le_card sub)
  obtain ⟨t,tm,avoid⟩ := Finset.not_subset.mp ns
  obtain ⟨tp,tb,lo,pre⟩ := good t tm
  letI : Nonempty (Fin (M*t)) := ⟨⟨0,by omega⟩⟩
  refine ⟨M*t,lo,ciSup_le ?_⟩
  intro m
  change m.val + σ 0 m.val ≤ M*t+2
  let k:=M*t-m.val
  have back : M*t-k=m.val := by have:=m.isLt;omega
  have pos : 0 < k := by have:=m.isLt;omega
  have kn : k ≤ M*t := by omega
  by_contra! excess
  have bad : k+2 < σ 0 (M*t-k) := by rw [back];omega
  have long : K < k := by
    by_contra! le
    exact bad.not_ge (pre k pos le kn)
  exact avoid (mem_biUnion.mpr ⟨k,mem_Ioc.mpr ⟨long,kn.trans (Nat.mul_le_mul_left _ tb)⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨tp,tb⟩,bad⟩⟩)
end OMA.R_Erdos647_erdos_647_R8
