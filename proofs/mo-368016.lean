import OMAStatements.S_mo_368016
import Mathlib

/-!
Write N_n for the norm operator. In the endomorphism ring, N_n (s - 1) = (s - 1) N_n = s^n - 1,
so with s^m = 1 both compositions of the periodic complex vanish. On fixed vectors N_n acts as
multiplication by n, and n v - N_n v always lies in the range of s - 1. When m is invertible,
(1/m) N_m is a projection onto the fixed vectors along the range of s - 1, which gives the
splitting, the bijection H^0 → H^1 and exactness. For s = 1 and m = 0 in E all differentials vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368016.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E V _ _ _ s m hm hmE
    have geo : ∀ n : ℕ, OMA.S_mo_368016.normOp s n * (s - 1) = s ^ n - 1 ∧
        (s - 1) * OMA.S_mo_368016.normOp s n = s ^ n - 1 := by
      intro n
      induction n with
      | zero =>
        rw [OMA.S_mo_368016.normOp, zero_mul, mul_zero, pow_zero, sub_self]
        exact ⟨rfl, rfl⟩
      | succ n ih =>
        refine ⟨?_, ?_⟩
        · rw [OMA.S_mo_368016.normOp, add_mul, ih.1, pow_succ]; noncomm_ring
        · rw [OMA.S_mo_368016.normOp, mul_add, ih.2, pow_succ']; noncomm_ring
    have hfix : ∀ v : V, (s - 1) v = 0 → ∀ n : ℕ,
        OMA.S_mo_368016.normOp s n v = (n : E) • v := by
      intro v hv n
      induction n with
      | zero => rw [OMA.S_mo_368016.normOp, Nat.cast_zero, zero_smul, LinearMap.zero_apply]
      | succ n ih =>
        have h : (OMA.S_mo_368016.normOp s n * (s - 1)) v = (s ^ n - 1) v := by rw [(geo n).1]
        rw [Module.End.mul_apply, hv, map_zero, LinearMap.sub_apply, Module.End.one_apply] at h
        have hs : (s ^ n) v = v := (sub_eq_zero.mp h.symm)
        rw [OMA.S_mo_368016.normOp, LinearMap.add_apply, ih, hs, Nat.cast_succ, add_smul,
          one_smul]
    have hN0 : ∀ v : V, (s - 1) (OMA.S_mo_368016.normOp s m v) = 0 := by
      intro v
      show ((s - 1) * OMA.S_mo_368016.normOp s m) v = 0
      rw [(geo m).2, hm, sub_self, LinearMap.zero_apply]
    have hrange : ∀ (v : V) (n : ℕ),
        (n : E) • v - OMA.S_mo_368016.normOp s n v ∈ LinearMap.range (s - 1) := by
      intro v n
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_smul, OMA.S_mo_368016.normOp, LinearMap.zero_apply, sub_zero]
        exact Submodule.zero_mem _
      | succ n ih =>
        have h : ((s - 1) * OMA.S_mo_368016.normOp s n) v = (s ^ n - 1) v := by
          rw [(geo n).2]
        rw [Module.End.mul_apply, LinearMap.sub_apply (s ^ n) 1 v, Module.End.one_apply] at h
        have e : ((n + 1 : ℕ) : E) • v - OMA.S_mo_368016.normOp s (n + 1) v =
            ((n : E) • v - OMA.S_mo_368016.normOp s n v) -
              (s - 1) (OMA.S_mo_368016.normOp s n v) := by
          rw [h, OMA.S_mo_368016.normOp, LinearMap.add_apply, Nat.cast_succ, add_smul, one_smul]
          abel
        rw [e]
        exact Submodule.sub_mem _ ih (LinearMap.mem_range_self _ _)
    have hdisj : Disjoint (LinearMap.ker (s - 1)) (LinearMap.range (s - 1)) := by
      rw [Submodule.disjoint_def]
      rintro v hv ⟨w, rfl⟩
      rw [LinearMap.mem_ker] at hv
      have h1 := hfix _ hv m
      have h2 : OMA.S_mo_368016.normOp s m ((s - 1) w) = 0 := by
        show (OMA.S_mo_368016.normOp s m * (s - 1)) w = 0
        rw [(geo m).1, hm, sub_self, LinearMap.zero_apply]
      rw [h2] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left hmE
    have hcod : Codisjoint (LinearMap.ker (s - 1)) (LinearMap.range (s - 1)) := by
      rw [Submodule.codisjoint_iff_exists_add_eq]
      intro z
      refine ⟨(m : E)⁻¹ • OMA.S_mo_368016.normOp s m z,
        (m : E)⁻¹ • ((m : E) • z - OMA.S_mo_368016.normOp s m z), ?_, ?_, ?_⟩
      · rw [LinearMap.mem_ker, map_smul, hN0, smul_zero]
      · exact Submodule.smul_mem _ _ (hrange z m)
      · calc (m : E)⁻¹ • OMA.S_mo_368016.normOp s m z +
              (m : E)⁻¹ • ((m : E) • z - OMA.S_mo_368016.normOp s m z)
            = (m : E)⁻¹ • ((m : E) • z) := by rw [← smul_add]; congr 1; abel
          _ = z := by rw [smul_smul, inv_mul_cancel₀ hmE, one_smul]
    refine ⟨⟨hdisj, hcod⟩, ⟨?_, ?_⟩, ?_⟩
    · intro x y hxy
      have h : Submodule.Quotient.mk (p := LinearMap.range (s - 1)) (x : V) =
          Submodule.Quotient.mk (y : V) := hxy
      rw [Submodule.Quotient.eq] at h
      apply Subtype.ext
      have hk : (x : V) - y ∈ LinearMap.ker (s - 1) := Submodule.sub_mem _ x.2 y.2
      exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hdisj) _ hk h)
    · intro q
      obtain ⟨z, rfl⟩ := (LinearMap.range (s - 1)).mkQ_surjective q
      obtain ⟨a, b, ha, hb, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hcod z
      refine ⟨⟨a, ha⟩, ?_⟩
      show Submodule.Quotient.mk (p := LinearMap.range (s - 1)) a =
        Submodule.Quotient.mk (a + b)
      have e : a - (a + b) = -b := by abel
      rw [Submodule.Quotient.eq, e]
      exact Submodule.neg_mem _ hb
    · intro F q hF
      have hF' : s * F = F * s ^ q := hF
      have key : (s - 1) * F = F * OMA.S_mo_368016.normOp s q * (s - 1) := by
        rw [mul_assoc, (geo q).1, mul_sub, mul_one, ← hF', sub_mul, one_mul]
      refine ⟨key, ?_⟩
      intro v hv
      rw [LinearMap.mem_ker] at hv
      refine ⟨?_, ?_⟩
      · rw [LinearMap.mem_ker]
        show ((s - 1) * F) v = 0
        rw [key, Module.End.mul_apply, hv, map_zero]
      · show F (OMA.S_mo_368016.normOp s q v) = (q : E) • F v
        rw [hfix v hv q, map_smul]
  · intro E V _ _ _ s m hm
    have geo : ∀ n : ℕ, OMA.S_mo_368016.normOp s n * (s - 1) = s ^ n - 1 ∧
        (s - 1) * OMA.S_mo_368016.normOp s n = s ^ n - 1 := by
      intro n
      induction n with
      | zero =>
        rw [OMA.S_mo_368016.normOp, zero_mul, mul_zero, pow_zero, sub_self]
        exact ⟨rfl, rfl⟩
      | succ n ih =>
        refine ⟨?_, ?_⟩
        · rw [OMA.S_mo_368016.normOp, add_mul, ih.1, pow_succ]; noncomm_ring
        · rw [OMA.S_mo_368016.normOp, mul_add, ih.2, pow_succ']; noncomm_ring
    have hfix : ∀ v : V, (s - 1) v = 0 → ∀ n : ℕ,
        OMA.S_mo_368016.normOp s n v = (n : E) • v := by
      intro v hv n
      induction n with
      | zero => rw [OMA.S_mo_368016.normOp, Nat.cast_zero, zero_smul, LinearMap.zero_apply]
      | succ n ih =>
        have h : (OMA.S_mo_368016.normOp s n * (s - 1)) v = (s ^ n - 1) v := by rw [(geo n).1]
        rw [Module.End.mul_apply, hv, map_zero, LinearMap.sub_apply, Module.End.one_apply] at h
        have hs : (s ^ n) v = v := (sub_eq_zero.mp h.symm)
        rw [OMA.S_mo_368016.normOp, LinearMap.add_apply, ih, hs, Nat.cast_succ, add_smul,
          one_smul]
    have hrange : ∀ (v : V) (n : ℕ),
        (n : E) • v - OMA.S_mo_368016.normOp s n v ∈ LinearMap.range (s - 1) := by
      intro v n
      induction n with
      | zero =>
        rw [Nat.cast_zero, zero_smul, OMA.S_mo_368016.normOp, LinearMap.zero_apply, sub_zero]
        exact Submodule.zero_mem _
      | succ n ih =>
        have h : ((s - 1) * OMA.S_mo_368016.normOp s n) v = (s ^ n - 1) v := by
          rw [(geo n).2]
        rw [Module.End.mul_apply, LinearMap.sub_apply (s ^ n) 1 v, Module.End.one_apply] at h
        have e : ((n + 1 : ℕ) : E) • v - OMA.S_mo_368016.normOp s (n + 1) v =
            ((n : E) • v - OMA.S_mo_368016.normOp s n v) -
              (s - 1) (OMA.S_mo_368016.normOp s n v) := by
          rw [h, OMA.S_mo_368016.normOp, LinearMap.add_apply, Nat.cast_succ, add_smul, one_smul]
          abel
        rw [e]
        exact Submodule.sub_mem _ ih (LinearMap.mem_range_self _ _)
    have hA : OMA.S_mo_368016.normOp s m * (s - 1) = 0 := by rw [(geo m).1, hm, sub_self]
    have hB : (s - 1) * OMA.S_mo_368016.normOp s m = 0 := by rw [(geo m).2, hm, sub_self]
    refine ⟨?_, ?_⟩
    · intro k
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h1 : (j + j + 1) % 2 ≠ 0 := by omega
        have h2 : (j + j) % 2 = 0 := by omega
        unfold OMA.S_mo_368016.cyclicDiff
        rw [if_neg h1, if_pos h2]
        exact hA
      · have h1 : (2 * j + 1 + 1) % 2 = 0 := by omega
        have h2 : (2 * j + 1) % 2 ≠ 0 := by omega
        unfold OMA.S_mo_368016.cyclicDiff
        rw [if_pos h1, if_neg h2]
        exact hB
    · intro hmE k hk
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h1 : (j + j) % 2 = 0 := by omega
        have h2 : (j + j - 1) % 2 ≠ 0 := by omega
        unfold OMA.S_mo_368016.cyclicDiff
        rw [if_pos h1, if_neg h2]
        apply le_antisymm
        · intro v hv
          rw [LinearMap.mem_ker] at hv
          exact ⟨(m : E)⁻¹ • v, by
            rw [map_smul, hfix v hv m, smul_smul, inv_mul_cancel₀ hmE, one_smul]⟩
        · rintro _ ⟨w, rfl⟩
          rw [LinearMap.mem_ker]
          show ((s - 1) * OMA.S_mo_368016.normOp s m) w = 0
          rw [hB, LinearMap.zero_apply]
      · have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * j + 1 - 1) % 2 = 0 := by omega
        unfold OMA.S_mo_368016.cyclicDiff
        rw [if_neg h1, if_pos h2]
        apply le_antisymm
        · intro v hv
          rw [LinearMap.mem_ker] at hv
          have h3 := hrange v m
          rw [hv, sub_zero] at h3
          have h4 := Submodule.smul_mem _ (m : E)⁻¹ h3
          rwa [smul_smul, inv_mul_cancel₀ hmE, one_smul] at h4
        · rintro _ ⟨w, rfl⟩
          rw [LinearMap.mem_ker]
          show (OMA.S_mo_368016.normOp s m * (s - 1)) w = 0
          rw [hA, LinearMap.zero_apply]
  · intro E V _ _ _ _ m hmE
    have hN : ∀ n : ℕ, OMA.S_mo_368016.normOp (1 : V →ₗ[E] V) n =
        (n : E) • (1 : V →ₗ[E] V) := by
      intro n
      induction n with
      | zero => rw [OMA.S_mo_368016.normOp, Nat.cast_zero, zero_smul]
      | succ n ih => rw [OMA.S_mo_368016.normOp, ih, one_pow, Nat.cast_succ, add_smul, one_smul]
    have hd : ∀ k : ℕ, OMA.S_mo_368016.cyclicDiff (1 : V →ₗ[E] V) m k = 0 := by
      intro k
      unfold OMA.S_mo_368016.cyclicDiff
      split_ifs
      · exact sub_self _
      · rw [hN, hmE, zero_smul]
    refine ⟨hd, ?_⟩
    intro k _
    rw [hd, hd, LinearMap.range_zero, LinearMap.ker_zero]
    exact bot_lt_top
