import OMAStatements.S_mo_368016
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

open OMA.S_mo_368016

namespace OMA.P_mo_368016

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
variable (s : Module.End E V)

lemma telescope (n : ℕ) : normOp s n * (s - 1) = s ^ n - 1 := by
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    rw [normOp, add_mul, ih, mul_sub, mul_one, pow_succ s n]
    abel

lemma commute_norm (n : ℕ) : Commute (s - 1) (normOp s n) := by
  induction n with
  | zero => exact Commute.zero_right _
  | succ n ih =>
    exact ih.add_right (((Commute.refl s).pow_right n).sub_left (Commute.one_left _))

lemma zero_products (m : ℕ) (hm : s ^ m = 1) :
    (s - 1) * normOp s m = 0 ∧ normOp s m * (s - 1) = 0 := by
  have hz : normOp s m * (s - 1) = 0 := by rw [telescope, hm, sub_self]
  exact ⟨(commute_norm s m).eq.trans hz, hz⟩

lemma fixed_pow {v : V} (hv : s v = v) (n : ℕ) : (s ^ n) v = v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, hv, ih]

lemma fixed_norm {v : V} (hv : s v = v) (n : ℕ) :
    normOp s n v = (n : E) • v := by
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    simp [normOp, LinearMap.add_apply, ih, fixed_pow s hv, Nat.cast_succ, add_smul]

lemma quotient_norm (v : V) (n : ℕ) :
    (LinearMap.range (s - 1)).mkQ (normOp s n v) =
      (n : E) • (LinearMap.range (s - 1)).mkQ v := by
  let Q := (LinearMap.range (s - 1)).mkQ
  change Q (normOp s n v) = (n : E) • Q v
  have hstep (x : V) : Q (s x) = Q x := by
    have hx : (s - 1) x ∈ LinearMap.ker Q := by
      change (s - 1) x ∈ LinearMap.ker (LinearMap.range (s - 1)).mkQ
      rw [Submodule.ker_mkQ]
      exact ⟨x, rfl⟩
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      map_sub, sub_eq_zero] using hx
  have hp (j : ℕ) : Q ((s ^ j) v) = Q v := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, hstep, ih]
  induction n with
  | zero => simp [normOp]
  | succ n ih =>
    simp [normOp, LinearMap.add_apply, map_add, ih, hp, Nat.cast_succ, add_smul]

lemma exact_pair (m : ℕ) (hm : s ^ m = 1) (hc : (m : E) ≠ 0) :
    LinearMap.ker (s - 1) = LinearMap.range (normOp s m) ∧
    LinearMap.ker (normOp s m) = LinearMap.range (s - 1) := by
  obtain ⟨hleft, hright⟩ := zero_products s m hm
  constructor
  · ext v
    constructor
    · intro hv
      have hf : s v = v := by
        simpa only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
          sub_eq_zero] using hv
      refine ⟨(m : E)⁻¹ • v, ?_⟩
      rw [map_smul, fixed_norm s hf, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · rintro ⟨x, rfl⟩
      exact congrArg (fun f : Module.End E V => f x) hleft
  · ext v
    constructor
    · intro hv
      have hz := quotient_norm s v m
      rw [LinearMap.mem_ker.mp hv, map_zero] at hz
      rw [← Submodule.ker_mkQ (LinearMap.range (s - 1)), LinearMap.mem_ker]
      exact (smul_eq_zero.mp hz.symm).resolve_left hc
    · rintro ⟨x, rfl⟩
      exact congrArg (fun f : Module.End E V => f x) hright

lemma split_pair (m : ℕ) (hm : s ^ m = 1) (hc : (m : E) ≠ 0) :
    IsCompl (LinearMap.ker (s - 1)) (LinearMap.range (s - 1)) := by
  obtain ⟨ha, hb⟩ := exact_pair s m hm hc
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro v hv hw
    have hf : s v = v := by
      simpa only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
        sub_eq_zero] using hv
    rw [← hb, LinearMap.mem_ker, fixed_norm s hf] at hw
    exact (smul_eq_zero.mp hw).resolve_left hc
  · apply top_unique
    intro v _
    let u := (m : E)⁻¹ • normOp s m v
    have hu : u ∈ LinearMap.ker (s - 1) := by
      rw [ha]
      exact ⟨(m : E)⁻¹ • v, map_smul _ _ _⟩
    have hf : s u = u := by
      simpa only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
        sub_eq_zero] using hu
    have hv : v - u ∈ LinearMap.range (s - 1) := by
      rw [← hb, LinearMap.mem_ker, map_sub, fixed_norm s hf]
      simp [u, smul_smul, mul_inv_cancel₀ hc]
    have hmem : u + (v - u) ∈ LinearMap.ker (s - 1) ⊔ LinearMap.range (s - 1) :=
      Submodule.add_mem_sup hu hv
    simpa [add_comm u (v - u)] using hmem

end OMA.P_mo_368016

open OMA.P_mo_368016

theorem OMA.solution : type_of% @OMA.S_mo_368016.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E V _ _ _ s m hm hc
    have h := split_pair s m hm hc
    refine ⟨h, (Submodule.quotientEquivOfIsCompl _ _ h.symm).symm.bijective, ?_⟩
    intro F q hF
    change s * F = F * s ^ q at hF
    constructor
    · change (s - 1) * F = (F * normOp s q) * (s - 1)
      rw [mul_assoc, telescope, sub_mul, one_mul, mul_sub, mul_one, hF]
    · intro v hv
      have hf : s v = v := by
        simpa only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
          sub_eq_zero] using hv
      have hfF : s (F v) = F ((s ^ q) v) :=
        congrArg (fun f : Module.End E V => f v) hF
      rw [fixed_pow s hf] at hfF
      exact ⟨by simp [LinearMap.mem_ker, LinearMap.sub_apply, hfF],
        by simp [LinearMap.comp_apply, fixed_norm s hf]⟩
  · intro E V _ _ _ s m hm
    obtain ⟨hl, hr⟩ := zero_products s m hm
    constructor
    · intro k
      by_cases hk : k % 2 = 0
      · have hnext : (k + 1) % 2 ≠ 0 := by omega
        simpa only [cyclicDiff, if_pos hk, if_neg hnext, Module.End.mul_eq_comp] using hr
      · have hnext : (k + 1) % 2 = 0 := by omega
        simpa only [cyclicDiff, if_neg hk, if_pos hnext, Module.End.mul_eq_comp] using hl
    · intro hc k hk
      obtain ⟨hl, hr⟩ := exact_pair s m hm hc
      by_cases hpar : k % 2 = 0
      · have hprev : (k - 1) % 2 ≠ 0 := by omega
        simpa only [cyclicDiff, if_pos hpar, if_neg hprev] using hl
      · have hprev : (k - 1) % 2 = 0 := by omega
        simpa only [cyclicDiff, if_neg hpar, if_pos hprev] using hr
  · intro E V _ _ _ _ m hm
    have hn : normOp (1 : Module.End E V) m = 0 := by
      ext v
      simp [fixed_norm (1 : Module.End E V) (v := v) rfl, hm]
    have hz (k : ℕ) : cyclicDiff (1 : Module.End E V) m k = 0 := by
      simp [cyclicDiff, hn]
    exact ⟨hz, fun k _ => by simp [hz, bot_lt_top]⟩
