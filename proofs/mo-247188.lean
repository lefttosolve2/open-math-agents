import OMAStatements.S_mo_247188

open scoped DirectSum
namespace TorsionCounter
abbrev C (n : ℕ) := ZMod (2 ^ (n + 1))
abbrev V := ⨁ n : ℕ, C n
instance : Module ℤᵐᵒᵖ V :=
  Module.compHom V (RingEquiv.toOpposite ℤ).symm.toRingHom
instance : IsCentralScalar ℤ V := ⟨fun _ _ => rfl⟩
abbrev S := TrivSqZeroExt ℤ V

lemma killed_later {v : V} {n m : ℕ} (h : (2 : ℤ)^n • v = 0) :
    (2 : ℤ)^(n+m) • v = 0 := by
  rw [pow_add, mul_comm, mul_smul, h, smul_zero]

lemma locally_killed (v : V) : ∃ n : ℕ, (2 : ℤ)^n • v = 0 := by
  induction v using DirectSum.induction_on with
  | zero => exact ⟨0, by simp⟩
  | of n x =>
    refine ⟨n+1, ?_⟩
    change (2 : ℤ)^(n+1) • DirectSum.lof ℤ ℕ C n x = 0
    rw [← map_smul]
    have h : (2 : ℤ)^(n+1) • x = 0 := by
      rw [zsmul_eq_mul]
      have hh : (((2 : ℤ)^(n+1)) : C n) = 0 := by
        exact_mod_cast (ZMod.natCast_self (2 ^ (n+1)))
      simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat] at hh ⊢
      rw [hh, zero_mul]
    rw [h, map_zero]
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n+m, ?_⟩
    rw [smul_add, killed_later hn]
    have h : (2 : ℤ)^(n+m) • y = 0 := by
      simpa [Nat.add_comm] using killed_later (m := n) hm
    rw [h, add_zero]

lemma faithful_witness (r : ℤ) (hr : r ≠ 0) : ∃ v : V, r • v ≠ 0 := by
  let n := r.natAbs
  refine ⟨DirectSum.lof ℤ ℕ C n 1, ?_⟩
  intro h
  have hh := congrArg (fun v : V => v n) h
  have he : (r : C n) = 0 := by
    simpa [← map_smul, zsmul_eq_mul, DirectSum.lof_apply] using hh
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd r (2^(n+1))).mp he
  have hd' : 2^(n+1) ∣ n := by
    simpa [n] using Int.natAbs_dvd_natAbs.mpr hd
  have hl : 2^(n+1) ≤ n := Nat.le_of_dvd (Int.natAbs_pos.mpr hr) hd'
  have hp : n < 2^(n+1) := lt_trans (Nat.lt_succ_self n) (n+1).lt_two_pow_self
  omega

end TorsionCounter


namespace TorsionCounter
open TrivSqZeroExt
open OMA.S_mo_247188

def generator : S := inl 2
def a : Ideal S := Ideal.span {generator}
def T : Ideal S := RingHom.ker (TrivSqZeroExt.fstHom ℤ ℤ V).toRingHom

lemma mem_T (z : S) : z ∈ T ↔ z.fst = 0 := Iff.rfl

lemma pow_generator_mul (z : S) (n : ℕ) (hz : z.fst = 0)
    (hn : (2 : ℤ)^n • z.snd = 0) : generator^n * z = 0 := by
  apply TrivSqZeroExt.ext
  · simp [generator, hz]
  · simpa [generator, TrivSqZeroExt.snd_mul] using hn

lemma torsion_eq : torsion a S = T := by
  ext z
  constructor
  · rintro ⟨n, hn⟩
    have hg : generator ∈ a := Ideal.subset_span (Set.mem_singleton _)
    have hh := hn (generator^n) (Ideal.pow_mem_pow hg n)
    have hf : (2 : ℤ)^n * z.fst = 0 := by
      simpa [generator, smul_eq_mul] using congrArg TrivSqZeroExt.fst hh
    exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero n (by norm_num))
  · intro hz
    obtain ⟨n, hn⟩ := locally_killed z.snd
    refine ⟨n, fun r hr => ?_⟩
    have hd : generator^n ∣ r := Ideal.mem_span_singleton.mp (by
      simpa [a, Ideal.span_singleton_pow] using hr)
    obtain ⟨b, rfl⟩ := hd
    change (generator^n * b) * z = 0
    rw [mul_assoc, mul_comm b z, ← mul_assoc, pow_generator_mul z n hz hn, zero_mul]

lemma prime_T : T.IsPrime := RingHom.ker_isPrime _

lemma not_associated : T ∉ Ass S S := by
  rintro ⟨_, z, hz⟩
  by_cases hf : z.fst = 0
  · obtain ⟨n, hn⟩ := locally_killed z.snd
    have hm := (hz (generator^n)).mpr (pow_generator_mul z n hf hn)
    have hp : (2 : ℤ)^n = 0 := by
      simpa [mem_T, generator] using hm
    exact pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0) hp
  · obtain ⟨v, hv⟩ := faithful_witness z.fst hf
    have hm := (hz (TrivSqZeroExt.inr v)).mp (show TrivSqZeroExt.inr v ∈ T from rfl)
    have hh : z.fst • v = 0 := by
      simpa [TrivSqZeroExt.snd_mul, op_smul_eq_smul] using
        congrArg TrivSqZeroExt.snd hm
    exact hv hh

lemma quotient_associated : T ∈ Ass S (S ⧸ torsion a S) := by
  refine ⟨prime_T, Submodule.Quotient.mk (1 : S), fun r => ?_⟩
  have hh : r • (Submodule.Quotient.mk (1 : S) : S ⧸ torsion a S) =
      Submodule.Quotient.mk r := by
    rw [← Submodule.Quotient.mk_smul]
    simp
  rw [hh, Submodule.Quotient.mk_eq_zero, torsion_eq]

lemma contradiction (h : ∀ (R : Type) [CommRing R] (b : Ideal R) (M : Type)
    [AddCommGroup M] [Module R M], b.FG →
    Ass R M \ {p | b ≤ p} = Ass R (M ⧸ torsion b M)) : False := by
  have he := h S a S (Submodule.fg_span_singleton generator)
  have hm := quotient_associated
  rw [← he] at hm
  exact not_associated hm.1

end TorsionCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247188.main) := by
  intro h
  exact TorsionCounter.contradiction h
