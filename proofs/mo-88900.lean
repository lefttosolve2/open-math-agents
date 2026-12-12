import OMAStatements.S_mo_88900
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of Counterexample to Cohomology Commuting with Projective Limits of Graphs

Source: https://mathoverflow.net/questions/88900

We construct the inverse system `cycleSys` of finite oriented cycles `X_k` of length `2^(k+2)`
with canonical 2-to-1 covering maps `ZMod (2^(j+2)) → ZMod (2^(i+2))`.
1. Each `X_k` is finite (hence locally finite), and `X = cycleSys.projLimit` is 2-regular
   (every vertex has unique incoming and outgoing edges), hence locally finite.
2. For each `k`, summing over edges yields isomorphisms `H_c^1(X_k, ℂ) ≃ₗ[ℂ] ℂ` and
   `H^1(X_k, ℂ) ≃ₗ[ℂ] ℂ` under which the transition map `X_i → X_j` acts as multiplication
   by `2^(j - i)`. Rescaling by `2^(-k)` gives `Module.DirectLimit ... ≃ₗ[ℂ] ℂ` in both cases.
3. In `X`, the two 2-adic vertices `0` and `-1/3` lie in distinct `ℤ`-orbits, producing two
   linearly independent functionals on `H_c^1(X, ℂ)`, so `H_c^1(X, ℂ)` is not isomorphic to `ℂ`.
4. Every 1-cochain on `X` is a coboundary by integrating along each `ℤ`-orbit, so `H^1(X, ℂ) = 0`,
   which is also not isomorphic to `ℂ`.
-/

namespace OMA.S_mo_88900_Proof

open OMA.S_mo_88900

private lemma hom_ext {G H : OrientedGraph} {φ ψ : G.Hom H}
    (hV : φ.toV = ψ.toV) (hE : φ.toE = ψ.toE) : φ = ψ := by
  cases φ; cases ψ
  simp only at hV hE
  subst hV; subst hE; rfl

/-- The finite oriented cycle of length `2 ^ (k + 2)`. -/
private abbrev cycleGraph (k : ℕ) : OrientedGraph where
  V := ZMod (2 ^ (k + 2))
  E := ZMod (2 ^ (k + 2))
  src := id
  tgt e := e + 1

private lemma cycle_pow_pos (k : ℕ) : 0 < 2 ^ (k + 2) :=
  pow_pos (by decide : 0 < 2) (k + 2)

private lemma cycle_one_lt (k : ℕ) : 1 < 2 ^ (k + 2) := by
  have h : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private def cycle_finV (k : ℕ) : Finite (cycleGraph k).V := by
  haveI : NeZero (2 ^ (k + 2)) := ⟨(cycle_pow_pos k).ne'⟩
  change Finite (ZMod (2 ^ (k + 2)))
  infer_instance

private def cycle_finE (k : ℕ) : Finite (cycleGraph k).E := cycle_finV k

private lemma cycle_loc (k : ℕ) : (cycleGraph k).IsLocallyFinite := by
  haveI : Finite (cycleGraph k).E := cycle_finE k
  intro v
  exact ⟨inferInstance, inferInstance⟩

/-- The inverse system of oriented cycles of length `2^(k+2)` with canonical projections. -/
private abbrev cycleSys : InverseSystem where
  obj := cycleGraph
  map i j hij :=
    { toV := ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (i + 2)))
      toE := ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (i + 2)))
      map_src := fun _ => rfl
      map_tgt := fun e => by
        change ZMod.castHom _ _ (e + 1) = ZMod.castHom _ _ e + 1
        rw [map_add, map_one] }
  map_id i := by
    apply hom_ext
    · exact congr_arg DFunLike.coe (ZMod.castHom_self (n := 2 ^ (i + 2)))
    · exact congr_arg DFunLike.coe (ZMod.castHom_self (n := 2 ^ (i + 2)))
  map_comp i j k hij hjk := by
    apply hom_ext
    · exact congr_arg DFunLike.coe
        (ZMod.castHom_comp (n := 2 ^ (i + 2)) (m := 2 ^ (j + 2)) (d := 2 ^ (k + 2))
          (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 2 (by omega))).symm
    · exact congr_arg DFunLike.coe
        (ZMod.castHom_comp (n := 2 ^ (i + 2)) (m := 2 ^ (j + 2)) (d := 2 ^ (k + 2))
          (pow_dvd_pow 2 (by omega)) (pow_dvd_pow 2 (by omega))).symm

private lemma projLimit_loc : cycleSys.projLimit.IsLocallyFinite := by
  intro v
  constructor
  · have hsub : Subsingleton {e : cycleSys.projLimit.E // cycleSys.projLimit.src e = v} := by
      refine ⟨fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ?_⟩
      apply Subtype.ext
      exact h₁.trans h₂.symm
    infer_instance
  · have hsub : Subsingleton {e : cycleSys.projLimit.E // cycleSys.projLimit.tgt e = v} := by
      refine ⟨fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      funext k
      have hk := congr_arg (fun x : cycleSys.projLimit.V => x.1 k) (h₁.trans h₂.symm)
      exact add_right_cancel hk
    infer_instance

private lemma sum_zmod_eq_sum_range (N : ℕ) [NeZero N] (g : ZMod N → ℂ) :
    ∑ x : ZMod N, g x = ∑ j ∈ Finset.range N, g (j : ZMod N) := by
  symm
  refine Finset.sum_bij (fun j _ => (j : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have h1 : (a : ZMod N).val = a := ZMod.val_natCast_of_lt ha
    have h2 : (b : ZMod N).val = b := ZMod.val_natCast_of_lt hb
    rw [← h1, ← h2, hab]
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private lemma exists_primitive_on_cycle (k : ℕ) (g : ZMod (2 ^ (k + 2)) → ℂ)
    (hsum : ∑ e : ZMod (2 ^ (k + 2)), g e = 0) :
    ∃ f : ZMod (2 ^ (k + 2)) → ℂ, ∀ e, f (e + 1) - f e = g e := by
  let N := 2 ^ (k + 2)
  haveI : NeZero N := ⟨(cycle_pow_pos k).ne'⟩
  haveI : Fact (1 < N) := ⟨cycle_one_lt k⟩
  let f : ZMod N → ℂ := fun m => ∑ j ∈ Finset.range m.val, g (j : ZMod N)
  refine ⟨f, fun e => ?_⟩
  have he : e.val < N := ZMod.val_lt e
  have hadd : (e + 1).val = (e.val + 1) % N := by
    rw [ZMod.val_add, ZMod.val_one]
  by_cases hlt : e.val + 1 < N
  · have hmod : (e + 1).val = e.val + 1 := by rw [hadd, Nat.mod_eq_of_lt hlt]
    simp only [f, hmod, Finset.sum_range_succ, add_sub_cancel_left, ZMod.natCast_zmod_val]
  · have heq : e.val + 1 = N := by omega
    have hmod : (e + 1).val = 0 := by rw [hadd, heq, Nat.mod_self]
    have hfull : f e + g e = 0 := by
      have h1 : f e + g e = ∑ j ∈ Finset.range (e.val + 1), g (j : ZMod N) := by
        simp only [f, Finset.sum_range_succ, ZMod.natCast_zmod_val]
      rw [h1, heq, ← sum_zmod_eq_sum_range N g, hsum]
    simp only [f, hmod, Finset.range_zero, Finset.sum_empty, zero_sub]
    rw [← add_zero (-f e), ← hfull]
    ring

private lemma sum_coboundary_cycle (k : ℕ) (f : ZMod (2 ^ (k + 2)) → ℂ) :
    ∑ e : ZMod (2 ^ (k + 2)), (f (e + 1) - f e) = 0 := by
  haveI : NeZero (2 ^ (k + 2)) := ⟨(cycle_pow_pos k).ne'⟩
  rw [Finset.sum_sub_distrib]
  have h : ∑ e : ZMod (2 ^ (k + 2)), f (e + 1) = ∑ e : ZMod (2 ^ (k + 2)), f e :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 ^ (k + 2)))) f
  rw [h, sub_self]

private lemma sum_pullback_zmod (i j : ℕ) (hij : i ≤ j) (g : ZMod (2 ^ (i + 2)) → ℂ) :
    ∑ e : ZMod (2 ^ (j + 2)),
      g (ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (i + 2))) e) =
    (2 ^ (j - i) : ℂ) * ∑ a : ZMod (2 ^ (i + 2)), g a := by
  let M := 2 ^ (i + 2)
  let K := 2 ^ (j - i)
  let N := 2 ^ (j + 2)
  have hMpos : 0 < M := cycle_pow_pos i
  have hKpos : 0 < K := pow_pos (by decide : 0 < 2) (j - i)
  have hNpos : 0 < N := cycle_pow_pos j
  have hMK : M * K = N := by
    dsimp only [M, K, N]
    rw [← pow_add]
    congr 1
    omega
  haveI : NeZero M := ⟨hMpos.ne'⟩
  haveI : NeZero N := ⟨hNpos.ne'⟩
  let φ : ZMod M × Fin K ≃ ZMod N :=
    { toFun := fun p => ((p.1.val + M * p.2.val : ℕ) : ZMod N)
      invFun := fun x =>
        (((x.val % M : ℕ) : ZMod M),
          ⟨x.val / M, by
            have hx : x.val < M * K := by rw [hMK]; exact ZMod.val_lt x
            exact (Nat.div_lt_iff_lt_mul hMpos).mpr (by rw [mul_comm]; exact hx)⟩)
      left_inv := fun ⟨a, b⟩ => by
        have hlt : a.val + M * b.val < N := by
          have ha : a.val < M := ZMod.val_lt a
          have hb : b.val < K := b.isLt
          have h1 : a.val + M * b.val < M + M * b.val := Nat.add_lt_add_right ha _
          have h2 : M + M * b.val = M * (b.val + 1) := by ring
          have h3 : M * (b.val + 1) ≤ M * K := Nat.mul_le_mul_left M hb
          omega
        have hval : ((a.val + M * b.val : ℕ) : ZMod N).val = a.val + M * b.val :=
          ZMod.val_natCast_of_lt hlt
        apply Prod.ext
        · dsimp only
          rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a),
            ZMod.natCast_zmod_val]
        · apply Fin.ext
          dsimp only
          rw [hval, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add]
      right_inv := fun x => by
        dsimp only
        have h1 : ((x.val % M : ℕ) : ZMod M).val = x.val % M :=
          ZMod.val_natCast_of_lt (Nat.mod_lt _ hMpos)
        rw [h1, Nat.mod_add_div, ZMod.natCast_zmod_val] }
  have hcast : ∀ p : ZMod M × Fin K,
      ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod M) (φ p) = p.1 := by
    intro ⟨a, b⟩
    dsimp only [φ, Equiv.coe_fn_mk]
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  calc
    ∑ e : ZMod N, g (ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod M) e)
        = ∑ p : ZMod M × Fin K,
            g (ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod M) (φ p)) :=
          (Equiv.sum_comp φ _).symm
    _ = ∑ p : ZMod M × Fin K, g p.1 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hcast p]
    _ = ∑ a : ZMod M, ∑ _b : Fin K, g a := Fintype.sum_prod_type _
    _ = ∑ a : ZMod M, (K : ℂ) * g a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (K : ℂ) * ∑ a : ZMod M, g a := (Finset.mul_sum _ _ _).symm
    _ = (2 ^ (j - i) : ℂ) * ∑ a : ZMod M, g a := by
          simp [K]

/-- Scaled sum functional `H_c^1(cycleGraph k, ℂ) →ₗ[ℂ] ℂ`. -/
private noncomputable def evalHc1 (k : ℕ) : Hc1 (cycleGraph k) (cycle_loc k) →ₗ[ℂ] ℂ :=
  haveI : NeZero (2 ^ (k + 2)) := ⟨(cycle_pow_pos k).ne'⟩
  Submodule.liftQ (LinearMap.range (coboundaryC (cycleGraph k) (cycle_loc k)))
    { toFun := fun g => ((2 : ℂ) ^ k)⁻¹ * ∑ e : ZMod (2 ^ (k + 2)), g e
      map_add' := fun g₁ g₂ => by
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c g => by
        simp only [Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
    (by
      rintro g ⟨f, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : ∑ e : ZMod (2 ^ (k + 2)), coboundaryC (cycleGraph k) (cycle_loc k) f e = 0 :=
        sum_coboundary_cycle k f
      rw [h0, mul_zero])

private lemma evalHc1_compat (i j : ℕ) (hij : i ≤ j)
    (x : Hc1 (cycleGraph i) (cycle_loc i)) :
    letI := cycle_finV j
    letI := cycle_finE j
    evalHc1 j (pullbackHc1 (cycle_loc j) (cycle_loc i) (cycleSys.map i j hij) x) =
      evalHc1 i x := by
  letI := cycle_finV j
  letI := cycle_finE j
  haveI : NeZero (2 ^ (i + 2)) := ⟨(cycle_pow_pos i).ne'⟩
  haveI : NeZero (2 ^ (j + 2)) := ⟨(cycle_pow_pos j).ne'⟩
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change ((2 : ℂ) ^ j)⁻¹ * ∑ e : ZMod (2 ^ (j + 2)),
      g (ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (i + 2))) e) =
    ((2 : ℂ) ^ i)⁻¹ * ∑ a : ZMod (2 ^ (i + 2)), g a
  rw [sum_pullback_zmod i j hij g]
  have hpow : (2 : ℂ) ^ j = (2 : ℂ) ^ i * (2 : ℂ) ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have h2ne : (2 : ℂ) ^ (j - i) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow, mul_inv, ← mul_assoc, mul_comm ((2 : ℂ) ^ i)⁻¹, mul_assoc ((2 : ℂ) ^ (j - i))⁻¹,
    ← mul_assoc ((2 : ℂ) ^ (j - i))⁻¹, mul_comm ((2 : ℂ) ^ (j - i))⁻¹,
    mul_assoc ((2 : ℂ) ^ i)⁻¹, inv_mul_cancel₀ h2ne, mul_one]

private lemma evalHc1_bijective (k : ℕ) : Function.Bijective (evalHc1 k) := by
  haveI : NeZero (2 ^ (k + 2)) := ⟨(cycle_pow_pos k).ne'⟩
  haveI : Finite (cycleGraph k).V := cycle_finV k
  constructor
  · intro x y hxy
    obtain ⟨g₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨g₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    apply (Submodule.Quotient.eq _).mpr
    have hsub : evalHc1 k (Submodule.Quotient.mk (g₁ - g₂)) = 0 := by
      rw [Submodule.Quotient.mk_sub, map_sub, hxy, sub_self]
    have hsum : ∑ e : ZMod (2 ^ (k + 2)), (g₁ - g₂) e = 0 := by
      change ((2 : ℂ) ^ k)⁻¹ * ∑ e : ZMod (2 ^ (k + 2)), (g₁ - g₂) e = 0 at hsub
      have hne : ((2 : ℂ) ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
      exact (mul_eq_zero.mp hsub).resolve_left hne
    obtain ⟨f, hf⟩ := exists_primitive_on_cycle k (fun e => (g₁ - g₂) e) hsum
    refine ⟨Finsupp.ofSupportFinite f (Set.toFinite _), ?_⟩
    ext e
    exact hf e
  · intro z
    refine ⟨Submodule.Quotient.mk (Finsupp.single (0 : ZMod (2 ^ (k + 2))) ((2 : ℂ) ^ k * z)), ?_⟩
    change ((2 : ℂ) ^ k)⁻¹ * ∑ e : ZMod (2 ^ (k + 2)),
      Finsupp.single (0 : ZMod (2 ^ (k + 2))) ((2 : ℂ) ^ k * z) e = z
    have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

private noncomputable def directLimitHc1Equiv :
    Module.DirectLimit (fun k => Hc1 (cycleSys.obj k) (cycle_loc k))
      (fun i j hij =>
        letI := cycle_finV j
        letI := cycle_finE j
        pullbackHc1 (cycle_loc j) (cycle_loc i) (cycleSys.map i j hij)) ≃ₗ[ℂ] ℂ := by
  let L := Module.DirectLimit.lift ℂ ℕ
    (fun k => Hc1 (cycleSys.obj k) (cycle_loc k))
    (fun i j hij =>
      letI := cycle_finV j
      letI := cycle_finE j
      pullbackHc1 (cycle_loc j) (cycle_loc i) (cycleSys.map i j hij))
    evalHc1 evalHc1_compat
  have hinj : Function.Injective L :=
    Module.DirectLimit.lift_injective (g := evalHc1) (Hg := evalHc1_compat)
      (fun k => (evalHc1_bijective k).1)
  have hsurj : Function.Surjective L := by
    intro z
    obtain ⟨x, hx⟩ := (evalHc1_bijective 0).2 z
    refine ⟨Module.DirectLimit.of ℂ ℕ _ _ 0 x, ?_⟩
    dsimp only [L]
    rw [Module.DirectLimit.lift_of]
    exact hx
  exact LinearEquiv.ofBijective L ⟨hinj, hsurj⟩

/-- Scaled sum functional `H^1(cycleGraph k, ℂ) →ₗ[ℂ] ℂ`. -/
private noncomputable def evalH1 (k : ℕ) : H1 (cycleGraph k) →ₗ[ℂ] ℂ :=
  haveI : NeZero (2 ^ (k + 2)) := ⟨(cycle_pow_pos k).ne'⟩
  Submodule.liftQ (LinearMap.range (coboundary (cycleGraph k)))
    { toFun := fun g => ((2 : ℂ) ^ k)⁻¹ * ∑ e : ZMod (2 ^ (k + 2)), g e
      map_add' := fun g₁ g₂ => by
        change ((2 : ℂ) ^ k)⁻¹ * ∑ e : ZMod (2 ^ (k + 2)), (g₁ e + g₂ e) = _
        rw [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c g => by
        change ((2 : ℂ) ^ k)⁻¹ * ∑ e : ZMod (2 ^ (k + 2)), (c * g e) =
          c * (((2 : ℂ) ^ k)⁻¹ * ∑ e : ZMod (2 ^ (k + 2)), g e)
        rw [← Finset.mul_sum]
        ring }
    (by
      rintro g ⟨f, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : ∑ e : ZMod (2 ^ (k + 2)), coboundary (cycleGraph k) f e = 0 :=
        sum_coboundary_cycle k f
      rw [h0, mul_zero])

private lemma evalH1_compat (i j : ℕ) (hij : i ≤ j) (x : H1 (cycleGraph i)) :
    evalH1 j (pullbackH1 (cycleSys.map i j hij) x) = evalH1 i x := by
  haveI : NeZero (2 ^ (i + 2)) := ⟨(cycle_pow_pos i).ne'⟩
  haveI : NeZero (2 ^ (j + 2)) := ⟨(cycle_pow_pos j).ne'⟩
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change ((2 : ℂ) ^ j)⁻¹ * ∑ e : ZMod (2 ^ (j + 2)),
      g (ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (i + 2))) e) =
    ((2 : ℂ) ^ i)⁻¹ * ∑ a : ZMod (2 ^ (i + 2)), g a
  rw [sum_pullback_zmod i j hij g]
  have hpow : (2 : ℂ) ^ j = (2 : ℂ) ^ i * (2 : ℂ) ^ (j - i) := by
    rw [← pow_add]
    congr 1
    omega
  have h2ne : (2 : ℂ) ^ (j - i) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hpow, mul_inv, ← mul_assoc, mul_comm ((2 : ℂ) ^ i)⁻¹, mul_assoc ((2 : ℂ) ^ (j - i))⁻¹,
    ← mul_assoc ((2 : ℂ) ^ (j - i))⁻¹, mul_comm ((2 : ℂ) ^ (j - i))⁻¹,
    mul_assoc ((2 : ℂ) ^ i)⁻¹, inv_mul_cancel₀ h2ne, mul_one]

private lemma evalH1_bijective (k : ℕ) : Function.Bijective (evalH1 k) := by
  haveI : NeZero (2 ^ (k + 2)) := ⟨(cycle_pow_pos k).ne'⟩
  constructor
  · intro x y hxy
    obtain ⟨g₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨g₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    apply (Submodule.Quotient.eq _).mpr
    have hsub : evalH1 k (Submodule.Quotient.mk (g₁ - g₂)) = 0 := by
      rw [Submodule.Quotient.mk_sub, map_sub, hxy, sub_self]
    have hsum : ∑ e : ZMod (2 ^ (k + 2)), (g₁ - g₂) e = 0 := by
      change ((2 : ℂ) ^ k)⁻¹ * ∑ e : ZMod (2 ^ (k + 2)), (g₁ - g₂) e = 0 at hsub
      have hne : ((2 : ℂ) ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
      exact (mul_eq_zero.mp hsub).resolve_left hne
    obtain ⟨f, hf⟩ := exists_primitive_on_cycle k (g₁ - g₂) hsum
    exact ⟨f, funext hf⟩
  · intro z
    let g : ZMod (2 ^ (k + 2)) → ℂ := fun e => if e = 0 then (2 : ℂ) ^ k * z else 0
    refine ⟨Submodule.Quotient.mk g, ?_⟩
    change ((2 : ℂ) ^ k)⁻¹ * ∑ e : ZMod (2 ^ (k + 2)), g e = z
    have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    simp only [g, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

private noncomputable def directLimitH1Equiv :
    Module.DirectLimit (fun k => H1 (cycleSys.obj k))
      (fun i j hij => pullbackH1 (cycleSys.map i j hij)) ≃ₗ[ℂ] ℂ := by
  let L := Module.DirectLimit.lift ℂ ℕ
    (fun k => H1 (cycleSys.obj k))
    (fun i j hij => pullbackH1 (cycleSys.map i j hij))
    evalH1 evalH1_compat
  have hinj : Function.Injective L :=
    Module.DirectLimit.lift_injective (g := evalH1) (Hg := evalH1_compat)
      (fun k => (evalH1_bijective k).1)
  have hsurj : Function.Surjective L := by
    intro z
    obtain ⟨x, hx⟩ := (evalH1_bijective 0).2 z
    refine ⟨Module.DirectLimit.of ℂ ℕ _ _ 0 x, ?_⟩
    dsimp only [L]
    rw [Module.DirectLimit.lift_of]
    exact hx
  exact LinearEquiv.ofBijective L ⟨hinj, hsurj⟩

/-- Translation by `m : ℤ` on the 2-adic vertex/edge space `cycleSys.projLimit.E`. -/
private def shift (m : ℤ) (x : cycleSys.projLimit.E) : cycleSys.projLimit.E where
  val k := x.1 k + (m : ZMod (2 ^ (k + 2)))
  property i j hij := by
    change ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (i + 2)))
      (x.1 j + (m : ZMod (2 ^ (j + 2)))) = x.1 i + (m : ZMod (2 ^ (i + 2)))
    rw [map_add, map_intCast]
    exact congr_arg (· + (m : ZMod (2 ^ (i + 2)))) (x.property i j hij)

private lemma shift_zero (x : cycleSys.projLimit.E) : shift 0 x = x := by
  apply Subtype.ext; funext k; simp [shift]

private lemma shift_add (m₁ m₂ : ℤ) (x : cycleSys.projLimit.E) :
    shift (m₁ + m₂) x = shift m₁ (shift m₂ x) := by
  apply Subtype.ext; funext k; simp only [shift, Int.cast_add]; ring

private lemma shift_one_eq_tgt (e : cycleSys.projLimit.E) :
    shift 1 e = cycleSys.projLimit.tgt e := by
  apply Subtype.ext; funext k; exact congr_arg (e.1 k + ·) Int.cast_one

private lemma int_eq_zero_of_dvd_all_two_pow {z : ℤ}
    (h : ∀ k : ℕ, (z : ZMod (2 ^ (k + 2))) = 0) : z = 0 := by
  by_contra hne
  have hdvd : (2 ^ (z.natAbs + 2) : ℤ) ∣ z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd z (2 ^ (z.natAbs + 2))).mp (by simpa using h z.natAbs)
  have hnat : 2 ^ (z.natAbs + 2) ∣ z.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa using this
  have hle : 2 ^ (z.natAbs + 2) ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnat
  have hlt : z.natAbs < 2 ^ z.natAbs := Nat.lt_two_pow_self
  have hpow : 2 ^ z.natAbs ≤ 2 ^ (z.natAbs + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma shift_injective (x : cycleSys.projLimit.E) :
    Function.Injective (fun m : ℤ => shift m x) := by
  intro m₁ m₂ h
  have hdiff : m₁ - m₂ = 0 := int_eq_zero_of_dvd_all_two_pow fun k => by
    have hk := congr_arg (fun y : cycleSys.projLimit.E => y.1 k) h
    dsimp only [shift] at hk
    have hsub := add_left_cancel hk
    rw [Int.cast_sub, hsub, sub_self]
  omega

/-- The 2-adic vertex `0`. -/
private def z₀ : cycleSys.projLimit.E where
  val _ := 0
  property _ _ _ := map_zero _

private lemma isUnit_three_zmod (k : ℕ) : IsUnit (3 : ZMod (2 ^ (k + 2))) :=
  (ZMod.isUnit_iff_coprime 3 (2 ^ (k + 2))).mpr
    (Nat.Coprime.pow_right (k + 2) (by decide : Nat.Coprime 3 2))

private noncomputable def negInvThree (k : ℕ) : ZMod (2 ^ (k + 2)) :=
  -(((isUnit_three_zmod k).unit⁻¹ : (ZMod (2 ^ (k + 2)))ˣ) : ZMod (2 ^ (k + 2)))

private lemma three_mul_negInvThree (k : ℕ) :
    (3 : ZMod (2 ^ (k + 2))) * negInvThree k = -1 := by
  dsimp only [negInvThree]
  set u := (isUnit_three_zmod k).unit
  have hu : (u : ZMod (2 ^ (k + 2))) = 3 := (isUnit_three_zmod k).unit_spec
  rw [← hu, mul_neg, Units.mul_inv]

/-- The 2-adic vertex `-1/3`, satisfying `3 * z₁ = -1` in every `ZMod (2^(k+2))`. -/
private noncomputable def z₁ : cycleSys.projLimit.E where
  val k := negInvThree k
  property i j hij := by
    let π : ZMod (2 ^ (j + 2)) →+* ZMod (2 ^ (i + 2)) :=
      ZMod.castHom (pow_dvd_pow 2 (by omega)) (ZMod (2 ^ (i + 2)))
    have hπ : (3 : ZMod (2 ^ (i + 2))) * π (negInvThree j) =
        (3 : ZMod (2 ^ (i + 2))) * negInvThree i := by
      have h3 : (3 : ZMod (2 ^ (i + 2))) = π 3 := (map_ofNat π 3).symm
      rw [h3, ← map_mul, three_mul_negInvThree j, map_neg, map_one, ← h3, three_mul_negInvThree i]
    exact (isUnit_three_zmod i).mul_left_cancel hπ

private lemma z₁_not_in_orbit_z₀ : ∀ m : ℤ, z₁ ≠ shift m z₀ := by
  intro m hm
  have hzero : 3 * m + 1 = 0 := int_eq_zero_of_dvd_all_two_pow fun k => by
    have hk := congr_arg (fun y : cycleSys.projLimit.E => y.1 k) hm
    dsimp only [z₁, z₀, shift] at hk
    rw [zero_add] at hk
    have h3m : (3 : ZMod (2 ^ (k + 2))) * (m : ZMod (2 ^ (k + 2))) = -1 := by
      rw [← hk]
      exact three_mul_negInvThree k
    push_cast
    rw [h3m, neg_add_cancel]
  omega

/-- Orbit-sum linear functional on `C_c^1(X, ℂ)` along the `ℤ`-orbit of `x`. -/
private noncomputable def orbitSum (x : cycleSys.projLimit.E) :
    (cycleSys.projLimit.E →₀ ℂ) →ₗ[ℂ] ℂ where
  toFun g := g.sum fun e c => by
    classical exact if ∃ m : ℤ, e = shift m x then c else 0
  map_add' g₁ g₂ := by
    classical
    refine Finsupp.sum_add_index' (fun _ => by simp) (fun e c₁ c₂ => ?_)
    split_ifs <;> simp
  map_smul' r g := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul, Finsupp.mul_sum]
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    refine Finsupp.sum_congr fun e _ => ?_
    split_ifs <;> simp

private lemma orbitSum_coboundaryC (x : cycleSys.projLimit.E)
    (f : cycleSys.projLimit.V →₀ ℂ) :
    orbitSum x (coboundaryC cycleSys.projLimit projLimit_loc f) = 0 := by
  refine Finsupp.induction_linear f (by simp)
    (fun f₁ f₂ h₁ h₂ => by rw [map_add, map_add, h₁, h₂, add_zero]) (fun v c => ?_)
  let vE : cycleSys.projLimit.E := v
  have hsingle : coboundaryC cycleSys.projLimit projLimit_loc (Finsupp.single v c) =
      (Finsupp.single (shift (-1) vE) c - Finsupp.single vE c : cycleSys.projLimit.E →₀ ℂ) := by
    ext e
    change Finsupp.single vE c (cycleSys.projLimit.tgt e) - Finsupp.single vE c e =
      Finsupp.single (shift (-1) vE) c e - Finsupp.single vE c e
    congr 1
    rw [← shift_one_eq_tgt]
    by_cases h : e = shift (-1) vE
    · subst h
      rw [← shift_add, show (1 : ℤ) + (-1) = 0 by norm_num, shift_zero,
        Finsupp.single_eq_same, Finsupp.single_eq_same]
    · have hne : shift 1 e ≠ vE := by
        intro heq
        apply h
        have := congr_arg (shift (-1)) heq
        rw [← shift_add, show (-1 : ℤ) + 1 = 0 by norm_num, shift_zero] at this
        exact this
      rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne h]
  rw [hsingle, map_sub]
  classical
  simp only [orbitSum, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum_single_index, ite_self]
  have hiff : (∃ m : ℤ, shift (-1) vE = shift m x) ↔ (∃ m : ℤ, vE = shift m x) := by
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m + 1, ?_⟩
      have := congr_arg (shift 1) hm
      rw [← shift_add, ← shift_add, show (1 : ℤ) + (-1) = 0 by norm_num, shift_zero,
        show (1 : ℤ) + m = m + 1 by omega] at this
      exact this
    · rintro ⟨m, hm⟩
      refine ⟨m - 1, ?_⟩
      rw [hm, ← shift_add, show (-1 : ℤ) + m = m - 1 by omega]
  by_cases h : ∃ m : ℤ, vE = shift m x
  · rw [if_pos (hiff.mpr h), if_pos h, sub_self]
  · rw [if_neg (mt hiff.mp h), if_neg h, sub_self]

private noncomputable def orbitFunctional (x : cycleSys.projLimit.E) :
    Hc1 cycleSys.projLimit projLimit_loc →ₗ[ℂ] ℂ :=
  Submodule.liftQ (LinearMap.range (coboundaryC cycleSys.projLimit projLimit_loc))
    (orbitSum x)
    (by
      rintro g ⟨f, rfl⟩
      exact orbitSum_coboundaryC x f)

private lemma hc1_not_equiv_complex :
    IsEmpty (Hc1 cycleSys.projLimit projLimit_loc ≃ₗ[ℂ] ℂ) := by
  refine ⟨fun e => ?_⟩
  let L₀ := orbitFunctional z₀
  let L₁ := orbitFunctional z₁
  let a₀ : Hc1 cycleSys.projLimit projLimit_loc := Submodule.Quotient.mk (Finsupp.single z₀ 1)
  let a₁ : Hc1 cycleSys.projLimit projLimit_loc := Submodule.Quotient.mk (Finsupp.single z₁ 1)
  have hL00 : L₀ a₀ = 1 := by
    classical
    simp only [L₀, a₀, orbitFunctional, Submodule.liftQ_apply, orbitSum, LinearMap.coe_mk,
      AddHom.coe_mk, Finsupp.sum_single_index, ite_self]
    exact if_pos ⟨0, (shift_zero z₀).symm⟩
  have hL01 : L₀ a₁ = 0 := by
    classical
    simp only [L₀, a₁, orbitFunctional, Submodule.liftQ_apply, orbitSum, LinearMap.coe_mk,
      AddHom.coe_mk, Finsupp.sum_single_index, ite_self]
    exact if_neg (fun ⟨m, hm⟩ => z₁_not_in_orbit_z₀ m hm)
  have hL11 : L₁ a₁ = 1 := by
    classical
    simp only [L₁, a₁, orbitFunctional, Submodule.liftQ_apply, orbitSum, LinearMap.coe_mk,
      AddHom.coe_mk, Finsupp.sum_single_index, ite_self]
    exact if_pos ⟨0, (shift_zero z₁).symm⟩
  let c₀ := e a₀
  let c₁ := e a₁
  have hlin : c₁ • a₀ - c₀ • a₁ = 0 := by
    apply e.injective
    simp only [map_sub, map_smul, map_zero, smul_eq_mul, c₀, c₁]
    ring
  have hc1 : c₁ = 0 := by
    have := congr_arg L₀ hlin
    simp only [map_sub, map_smul, map_zero, hL00, hL01, smul_eq_mul, mul_one, mul_zero,
      sub_zero] at this
    exact this
  have ha1 : a₁ = 0 := by
    apply e.injective
    rw [map_zero]
    exact hc1
  have : (1 : ℂ) = 0 := by
    rw [← hL11, ha1, map_zero]
  exact one_ne_zero this

private def orbitSetoid : Setoid cycleSys.projLimit.E where
  r x y := ∃ m : ℤ, y = shift m x
  iseqv :=
    { refl := fun x => ⟨0, (shift_zero x).symm⟩
      symm := fun ⟨m, hm⟩ => ⟨-m, by
        rw [hm, ← shift_add, neg_add_cancel, shift_zero]⟩
      trans := fun ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ => ⟨m₂ + m₁, by
        rw [h₂, h₁, ← shift_add]⟩ }

private def intSum (g : cycleSys.projLimit.E → ℂ) (x₀ : cycleSys.projLimit.E) : ℤ → ℂ
  | Int.ofNat n => ∑ j ∈ Finset.range n, g (shift (j : ℤ) x₀)
  | Int.negSucc n => -∑ j ∈ Finset.range (n + 1), g (shift (-((j + 1 : ℕ) : ℤ)) x₀)

private lemma intSum_succ (g : cycleSys.projLimit.E → ℂ) (x₀ : cycleSys.projLimit.E) (m : ℤ) :
    intSum g x₀ (m + 1) - intSum g x₀ m = g (shift m x₀) := by
  cases m with
  | ofNat n =>
    change intSum g x₀ (Int.ofNat (n + 1)) - intSum g x₀ (Int.ofNat n) = g (shift (n : ℤ) x₀)
    simp only [intSum, Finset.sum_range_succ, add_sub_cancel_left]
  | negSucc n =>
    cases n with
    | zero =>
      change intSum g x₀ (Int.ofNat 0) - intSum g x₀ (Int.negSucc 0) = g (shift (-1) x₀)
      simp [intSum]
    | succ k =>
      change intSum g x₀ (Int.negSucc k) - intSum g x₀ (Int.negSucc (k + 1)) =
        g (shift (Int.negSucc (k + 1)) x₀)
      simp only [intSum, Finset.sum_range_succ]
      have hidx : -(((k + 1 + 1 : ℕ) : ℤ)) = Int.negSucc (k + 1) := rfl
      rw [hidx]
      ring

private lemma h1_projLimit_subsingleton : Subsingleton (H1 cycleSys.projLimit) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨g₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨g₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  apply (Submodule.Quotient.eq _).mpr
  let g : cycleSys.projLimit.E → ℂ := g₁ - g₂
  let rep : cycleSys.projLimit.E → cycleSys.projLimit.E :=
    fun v => Quotient.out (Quotient.mk orbitSetoid v)
  have hrep_rel : ∀ v : cycleSys.projLimit.E, ∃ m : ℤ, v = shift m (rep v) := fun v => by
    have h : orbitSetoid.r (rep v) v :=
      Quotient.exact (Quotient.out_eq (Quotient.mk orbitSetoid v))
    exact h
  let idx : cycleSys.projLimit.E → ℤ := fun v => Classical.choose (hrep_rel v)
  have hidx_spec : ∀ v : cycleSys.projLimit.E, v = shift (idx v) (rep v) := fun v =>
    Classical.choose_spec (hrep_rel v)
  let f : cycleSys.projLimit.V → ℂ := fun v => intSum g (rep v) (idx v)
  refine ⟨f, funext fun e => ?_⟩
  let e' : cycleSys.projLimit.E := shift 1 e
  have htgt : (cycleSys.projLimit.tgt e : cycleSys.projLimit.E) = e' := (shift_one_eq_tgt e).symm
  have hq : Quotient.mk orbitSetoid e' = Quotient.mk orbitSetoid e := by
    apply Quotient.sound
    exact ⟨-1, by dsimp only [e']; rw [← shift_add, show (-1 : ℤ) + 1 = 0 by norm_num, shift_zero]⟩
  have hrep_eq : rep e' = rep e := congr_arg Quotient.out hq
  have hidx_eq : idx e' = idx e + 1 := by
    apply shift_injective (rep e)
    dsimp only
    rw [← hrep_eq, ← hidx_spec e', show idx e + 1 = 1 + idx e by omega, shift_add, hrep_eq, ← hidx_spec e]
  change intSum g (rep (cycleSys.projLimit.tgt e)) (idx (cycleSys.projLimit.tgt e)) -
      intSum g (rep e) (idx e) = g e
  rw [htgt, hrep_eq, hidx_eq, intSum_succ, ← hidx_spec e]

private lemma h1_not_equiv_complex : IsEmpty (H1 cycleSys.projLimit ≃ₗ[ℂ] ℂ) := by
  refine ⟨fun e => ?_⟩
  haveI : Subsingleton (H1 cycleSys.projLimit) := h1_projLimit_subsingleton
  have h01 : e.symm 1 = (0 : H1 cycleSys.projLimit) := Subsingleton.elim _ _
  have : (1 : ℂ) = 0 := by
    calc
      (1 : ℂ) = e (e.symm 1) := (e.apply_symm_apply 1).symm
      _ = e 0 := by rw [h01]
      _ = 0 := map_zero e
  exact one_ne_zero this

end OMA.S_mo_88900_Proof

theorem OMA.solution : type_of% @OMA.S_mo_88900.main := by
  refine ⟨OMA.S_mo_88900_Proof.cycleSys, OMA.S_mo_88900_Proof.cycle_finV,
    OMA.S_mo_88900_Proof.cycle_finE, OMA.S_mo_88900_Proof.cycle_loc,
    OMA.S_mo_88900_Proof.projLimit_loc, ?_, ?_⟩
  · constructor
    intro e
    exact OMA.S_mo_88900_Proof.hc1_not_equiv_complex.elim
      (e.trans OMA.S_mo_88900_Proof.directLimitHc1Equiv)
  · constructor
    intro e
    exact OMA.S_mo_88900_Proof.h1_not_equiv_complex.elim
      (e.trans OMA.S_mo_88900_Proof.directLimitH1Equiv)
