import OMAStatements.S_mo_293431
import Mathlib

-- Problem: mo-293431
-- Upstream: https://mathoverflow.net/questions/293431
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_293431

open OMA.S_mo_293431 MvPowerSeries Finsupp
open scoped WithPiTopology

noncomputable section

def subMap {U V : Type} [Finite U] (a : U → PS V)
    (h : ∀ i, constantCoeff (a i) = 0) : PS U →ₐ[ℚ] PS V :=
  substAlgHom (hasSubst_of_constantCoeff_zero h)

theorem subMap_X {U V : Type} [Finite U] (a : U → PS V) (h) (i : U) :
    subMap a h (X i) = a i := substAlgHom_X _ _

theorem sub_comp {U V W : Type} [Finite U] [Finite V]
    {a : U → PS V} {b : V → PS W} {c : U → PS W} {ha hb hc}
    (h : ∀ i, subMap b hb (a i) = c i) :
    (subMap b hb).comp (subMap a ha) = subMap c hc := by
  apply DFunLike.ext
  intro p
  simp only [AlgHom.comp_apply, subMap, substAlgHom_apply]
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha)
    (hasSubst_of_constantCoeff_zero hb)]
  congr 1
  funext i
  simpa only [subMap, substAlgHom_apply] using h i

theorem sub_id {V : Type} [Finite V] :
    subMap (X : V → PS V) (fun _ => constantCoeff_X _) = AlgHom.id ℚ _ := by
  apply DFunLike.ext
  intro p
  simp only [subMap, substAlgHom_apply, AlgHom.id_apply]
  rw [subst_self]
  rfl

theorem rename_sub {U V : Type} [Finite U] (e : U ↪ V) :
    rename (R := ℚ) e = subMap (X ∘ (e : U → V)) (fun _ => constantCoeff_X _) := by
  apply DFunLike.ext
  intro p
  simpa only [subMap, substAlgHom_apply] using rename_eq_subst e p

theorem kill_sub {U V : Type} [Finite V] (e : U ↪ V)
    (h : ∀ i, constantCoeff (killCompl (R := ℚ) e (X i)) = 0) :
    killCompl e = subMap (fun i => killCompl e (X i)) h := by
  let : UniformSpace ℚ := ⊥
  let : DiscreteUniformity ℚ := ⟨rfl⟩
  have hc : Continuous (killCompl (R := ℚ) e : PS V → PS U) := by
    apply continuous_pi_iff.mpr
    intro d
    change Continuous (fun a : PS V => coeff d (killCompl e a))
    simp only [coeff_killCompl]
    exact WithPiTopology.continuous_coeff ℚ (embDomain e d)
  unfold subMap
  apply DFunLike.coe_injective
  rw [substAlgHom_eq_aeval]
  exact congrArg (fun (f : PS V →ₐ[ℚ] PS U) => (f : PS V → PS U)) (aeval_unique hc).symm

theorem kill_const {U V : Type} (e : U ↪ V) (i : V) :
    constantCoeff (killCompl (R := ℚ) e (X i)) = 0 := by
  change coeff 0 (killCompl e (X i)) = 0
  rw [coeff_killCompl, embDomain_zero]
  exact constantCoeff_X i

theorem kill_apply_zero_iff {U V : Type} (e : U ↪ V) (i : V)
    (he : ∀ j, j ∈ Set.range e ↔ j ≠ i) (p : PS V) :
    killCompl e p = 0 ↔ X i ∣ p := by
  classical
  rw [X_dvd_iff]
  constructor
  · intro hp d hd
    have hex : d ∈ Set.range (embDomain e) := by
      rw [mem_range_embDomain_iff]
      intro j hj
      exact (he j).mpr (by rintro rfl; simp [hd] at hj)
    obtain ⟨d, rfl⟩ := hex
    rw [← coeff_killCompl, hp, map_zero]
  · intro hp
    ext d
    rw [coeff_killCompl, map_zero]
    apply hp
    apply notMem_support_iff.mp
    rw [support_embDomain]
    intro hi
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hi
    exact (he i).mp ⟨j, hj⟩ rfl

theorem some_range {V : Type} (j : Option V) :
    j ∈ Set.range (someEmb V) ↔ j ≠ none := by
  cases j with
  | none =>
    constructor
    · rintro ⟨j, h⟩
      change some j = none at h
      cases h
    · exact fun h => (h rfl).elim
  | some j => exact ⟨fun _ => Option.some_ne_none j, fun _ => ⟨j, rfl⟩⟩

theorem first_ne {V : Type} : (X none : PS (Option V)) ≠ 0 := by
  intro h
  have hc := congrArg (coeff (single (none : Option V) 1)) h
  simp [X] at hc

def replaceFirst {V : Type} [Finite V] (p : PS (Option V)) (hp : constantCoeff p = 0) :
    PS (Option V) →ₐ[ℚ] PS (Option V) :=
  subMap (fun i => i.elim p (fun j => X (some j))) (by intro i; cases i <;> simp [hp])

theorem replaceFirst_none {V : Type} [Finite V] (p : PS (Option V)) (hp) :
    replaceFirst p hp (X none) = p := subMap_X _ _ _

theorem replaceFirst_some {V : Type} [Finite V] (p : PS (Option V)) (hp) (j : V) :
    replaceFirst p hp (X (some j)) = X (some j) := subMap_X _ _ _

theorem kill_replaceFirst {V : Type} [Finite V] (p : PS (Option V)) (hp)
    (hp' : killCompl (someEmb V) p = 0) (a : PS (Option V)) :
    killCompl (someEmb V) (replaceFirst p hp a) = killCompl (someEmb V) a := by
  have h : (killCompl (R := ℚ) (someEmb V)).comp (replaceFirst p hp) =
      killCompl (someEmb V) := by
    rw [kill_sub (someEmb V) (kill_const _)]
    unfold replaceFirst
    apply sub_comp
    intro i
    rw [← kill_sub (someEmb V) (kill_const _)]
    cases i with
    | none => simpa [killCompl_X_eq_zero ((some_range (V := V) none).not.mpr (not_not_intro rfl))] using hp'
    | some j => rfl
  exact AlgHom.congr_fun h a

theorem replaceFirst_inj {V : Type} [Finite V] (p : PS (Option V)) (hp)
    (hp' : killCompl (someEmb V) p = 0) (hp0 : p ≠ 0) :
    Function.Injective (replaceFirst p hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have hpow (n : ℕ) (u : PS (Option V)) (hu : replaceFirst p hp u = 0) :
      (X none : PS (Option V)) ^ n ∣ u := by
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      have hk : killCompl (someEmb V) u = 0 := by
        rw [← kill_replaceFirst p hp hp', hu, map_zero]
      obtain ⟨v, rfl⟩ := (kill_apply_zero_iff _ _ some_range _).mp hk
      have hv : replaceFirst p hp v = 0 := by
        simpa [map_mul, replaceFirst_none, hp0] using hu
      obtain ⟨w, hw⟩ := ih v hv
      refine ⟨w, ?_⟩
      rw [hw, pow_succ']
      ring
  ext d
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (hpow (d none + 1) a ha)) d (Nat.lt_succ_self _)

theorem replaceFirst_dvd {V : Type} [Finite V] (p : PS (Option V)) (hp)
    (hp' : killCompl (someEmb V) p = 0) (b : PS (Option V))
    (hb : p = X none * b) (hb' : killCompl (someEmb V) b ≠ 0)
    (n : ℕ) (a : PS (Option V)) :
    (X none : PS (Option V)) ^ n ∣ replaceFirst p hp a →
    (X none : PS (Option V)) ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    intro h
    have hk : killCompl (someEmb V) (replaceFirst p hp a) = 0 := by
      apply (kill_apply_zero_iff _ _ some_range _).mpr
      exact (dvd_pow_self _ (Nat.succ_ne_zero n)).trans h
    rw [kill_replaceFirst p hp hp'] at hk
    obtain ⟨v, rfl⟩ := (kill_apply_zero_iff _ _ some_range _).mp hk
    let T : PS (Option V) := X none
    let r : PS (Option V) := replaceFirst p hp v
    have hh : T * T ^ n ∣ T * (b * r) := by
      rw [← pow_succ', ← mul_assoc]
      have hmap : replaceFirst p hp (T * v) = T * b * r := by
        rw [map_mul]
        exact congrArg (fun z => z * r) ((replaceFirst_none p hp).trans hb)
      rwa [← hmap]
    have hx : T ^ n ∣ b * r := (mul_dvd_mul_iff_left (first_ne (V := V))).mp hh
    have hx' : (X none : PS (Option V)) ^ n ∣ replaceFirst p hp v := by
      have primeX : Prime (X none : PS (Option V)) := by
        refine ⟨first_ne, ?_, ?_⟩
        · intro hu
          have := hu.map (killCompl (R := ℚ) (someEmb V)).toMonoidHom
          change IsUnit (killCompl (someEmb V) (X none)) at this
          rw [killCompl_X_eq_zero ((some_range (V := V) none).not.mpr (not_not_intro rfl))] at this
          exact not_isUnit_zero this
        · intro r s
          simpa only [← kill_apply_zero_iff _ _ some_range, map_mul, mul_eq_zero] using id
      have hnot : ¬ (X none : PS (Option V)) ∣ b :=
        fun h => hb' ((kill_apply_zero_iff _ _ some_range _).mpr h)
      exact primeX.pow_dvd_of_dvd_mul_left n hnot hx
    obtain ⟨w, hw⟩ := ih v hx'
    refine ⟨w, ?_⟩
    rw [hw, pow_succ', mul_assoc]

def keepRest (V : Type) : Option V ↪ Option (Option V) :=
  ⟨Option.map some, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

theorem keepRest_range {V : Type} (j : Option (Option V)) :
    j ∈ Set.range (keepRest V) ↔ j ≠ some none := by
  cases j with
  | none => exact ⟨fun _ => by simp, fun _ => ⟨none, rfl⟩⟩
  | some j =>
    cases j with
    | none =>
      refine ⟨?_, fun h => (h rfl).elim⟩
      rintro ⟨a, ha⟩
      cases a <;> cases ha
    | some j => exact ⟨fun _ => by simp, fun _ => ⟨some j, rfl⟩⟩

def shear {U V : Type} [Finite V] (e : U ↪ V) (i : V) (p : PS U)
    (hp : constantCoeff p = 0) : PS V →ₐ[ℚ] PS V := by
  classical
  exact subMap (fun j => if j = i then X j + rename e p else X j)
    (by intro j; split_ifs <;> simp [hp])

theorem shear_pivot {U V : Type} [Finite V] (e : U ↪ V) (i : V) (p : PS U) (hp) :
    shear e i p hp (X i) = X i + rename e p := by
  classical
  unfold shear
  rw [subMap_X, if_pos rfl]

theorem shear_other {U V : Type} [Finite V] (e : U ↪ V) (i j : V) (p : PS U) (hp)
    (hj : j ≠ i) : shear e i p hp (X j) = X j := by
  classical
  unfold shear
  rw [subMap_X, if_neg hj]

theorem shear_rename {U V : Type} [Finite U] [Finite V] (e : U ↪ V) (i : V) (p : PS U) (hp)
    (hi : i ∉ Set.range e) (a : PS U) : shear e i p hp (rename e a) = rename e a := by
  have he : (shear e i p hp).comp (rename e) = rename (R := ℚ) e := by
    rw [rename_sub]
    unfold shear
    apply sub_comp
    intro j
    simp only [Function.comp_apply, subMap_X, if_neg (show e j ≠ i from fun h => hi ⟨j, h⟩)]
  exact AlgHom.congr_fun he a

theorem shear_inverse {U V : Type} [Finite U] [Finite V] (e : U ↪ V) (i : V)
    (p : PS U) (hp : constantCoeff p = 0) (hi : i ∉ Set.range e) (a : PS V) :
    shear e i (-p) (by simp [hp]) (shear e i p hp a) = a := by
  classical
  let hin : constantCoeff (-p) = 0 := by simp [hp]
  have h : (shear e i (-p) hin).comp (shear e i p hp) = AlgHom.id ℚ _ := by
    rw [← sub_id]
    unfold shear
    apply sub_comp
    intro j
    change shear e i (-p) hin (if j = i then X j + rename e p else X j) = X j
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl, map_add, shear_pivot, shear_rename _ _ _ _ hi, map_neg]
      ring
    · rw [if_neg hj, shear_other _ _ _ _ _ hj]
  exact AlgHom.congr_fun h a

def eliminate {U V : Type} [Finite V] (e : U ↪ V) (i : V) (p : PS U) (hp : constantCoeff p = 0) :
    PS V →ₐ[ℚ] PS U := (killCompl e).comp (shear e i p hp)

theorem eliminate_kernel {U V : Type} [Finite U] [Finite V] (e : U ↪ V) (i : V) (p : PS U)
    (hp) (he : ∀ j, j ∈ Set.range e ↔ j ≠ i) (a : PS V) :
    eliminate e i p hp a = 0 ↔ rename e p - X i ∣ a := by
  have hi : i ∉ Set.range e := fun h => (he i).mp h rfl
  change killCompl e (shear e i p hp a) = 0 ↔ _
  rw [kill_apply_zero_iff e i he]
  constructor
  · rintro ⟨v, hv⟩
    have H := congrArg (shear e i (-p) (by simp [hp])) hv
    rw [shear_inverse e i p hp hi, map_mul, shear_pivot, map_neg] at H
    exact ⟨-(shear e i (-p) (by simp [hp]) v), by rw [H]; ring⟩
  · rintro ⟨v, rfl⟩
    refine ⟨-(shear e i p hp v), ?_⟩
    rw [map_mul, map_sub, shear_rename e i p hp hi, shear_pivot]
    ring

theorem eliminate_section {U V : Type} [Finite U] [Finite V] (e : U ↪ V) (i : V) (p : PS U)
    (hp) (hi : i ∉ Set.range e) (a : PS U) :
    eliminate e i p hp (rename e a) = a := by
  change killCompl e (shear e i p hp (rename e a)) = a
  rw [shear_rename _ _ _ _ hi, killCompl_rename_app]

theorem eliminate_const {U V : Type} [Finite V] (e : U ↪ V)
    (i : V) (p : PS U) (hp) (j : V) :
    constantCoeff (eliminate e i p hp (X j)) = 0 := by
  classical
  change coeff 0 (killCompl e (shear e i p hp (X j))) = 0
  rw [coeff_killCompl, embDomain_zero]
  change constantCoeff (shear e i p hp (X j)) = 0
  by_cases hj : j = i
  · subst j
    simp [shear_pivot, hp]
  · rw [shear_other _ _ _ _ _ hj, constantCoeff_X]

theorem eliminate_sub {U V : Type} [Finite U] [Finite V] (e : U ↪ V)
    (i : V) (p : PS U) (hp) :
    eliminate e i p hp =
      subMap (fun j => eliminate e i p hp (X j)) (eliminate_const e i p hp) := by
  conv_lhs => unfold eliminate; rw [kill_sub e (kill_const e)]; unfold shear
  apply sub_comp
  intro j
  rw [← kill_sub e (kill_const e)]
  unfold eliminate shear
  rw [AlgHom.comp_apply, subMap_X]

theorem eliminate_include {V : Type} [Finite V] (p : PS (Option V)) (hp) :
    (eliminate (keepRest V) (some none) p hp).comp (rename (someEmb (Option V))) =
      replaceFirst p hp := by
  trans (subMap (fun j => eliminate (keepRest V) (some none) p hp (X j))
      (eliminate_const (keepRest V) (some none) p hp)).comp
      (subMap (X ∘ (someEmb (Option V) : Option V → Option (Option V))) (fun _ => constantCoeff_X _))
  · exact congrArg₂ AlgHom.comp (eliminate_sub (keepRest V) (some none) p hp)
      (rename_sub (someEmb (Option V)))
  unfold replaceFirst
  apply sub_comp
  intro j
  simp only [← eliminate_sub]
  cases j with
  | none =>
    change killCompl (keepRest V) (shear (keepRest V) (some none) p hp (X (some none))) = p
    have hmiss : (some none : Option (Option V)) ∉ Set.range (keepRest V) :=
      fun h => (keepRest_range _).mp h rfl
    rw [shear_pivot, map_add, killCompl_X_eq_zero hmiss, killCompl_rename_app, zero_add]
  | some j =>
    change killCompl (keepRest V) (shear (keepRest V) (some none) p hp (X (some (some j)))) =
      X (some j)
    rw [shear_other _ _ _ _ _ (by simp)]
    exact killCompl_X (e := keepRest V) (some j)

theorem eliminate_inj_quotient {V : Type} [Finite V] (p : PS (Option V)) (hp : constantCoeff p = 0)
    (hp' : killCompl (someEmb V) p = 0) (hp0 : p ≠ 0) :
    Function.Injective ((Ideal.Quotient.mk
      (Ideal.span {rename (keepRest V) p - X (some none)})).comp
      (rename (R := ℚ) (someEmb (Option V))).toRingHom) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  change Ideal.Quotient.mk _ (rename (someEmb (Option V)) a) = 0 at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
  have hz := (eliminate_kernel (keepRest V) _ p hp keepRest_range _).mpr ha
  have he := AlgHom.congr_fun (eliminate_include p hp) a
  exact (replaceFirst_inj p hp hp' hp0) ((he.symm.trans hz).trans (map_zero _).symm)

theorem X_ne {V : Type} (i : V) : (X i : PS V) ≠ 0 := by
  intro h
  have hc := congrArg (coeff (single i 1)) h
  simp [X] at hc

theorem prime_of_delete {U V : Type} (e : U ↪ V) (i : V)
    (he : ∀ j, j ∈ Set.range e ↔ j ≠ i) : Prime (X i : PS V) := by
  refine ⟨X_ne i, ?_, ?_⟩
  · intro hu
    have hh := hu.map (killCompl (R := ℚ) e).toMonoidHom
    change IsUnit (killCompl e (X i)) at hh
    rw [killCompl_X_eq_zero (fun h => (he i).mp h rfl)] at hh
    exact not_isUnit_zero hh
  · intro a b
    simpa only [← kill_apply_zero_iff e i he, map_mul, mul_eq_zero] using id

def quad (k : ℕ) : PS (Coeff k) := x * (x - y)

theorem quad_const (k : ℕ) : constantCoeff (quad k) = 0 := by simp [quad]

theorem quad_kill (k : ℕ) :
    killCompl (someEmb (Option (Fin k))) (quad k) = 0 := by
  have hn : (none : Coeff k) ∉ Set.range (someEmb (Option (Fin k))) :=
    fun h => (some_range _).mp h rfl
  simp [quad, killCompl_X_eq_zero hn]

theorem quad_factor (k : ℕ) :
    killCompl (someEmb (Option (Fin k))) (x - y : PS (Coeff k)) ≠ 0 := by
  have hn : (none : Coeff k) ∉ Set.range (someEmb (Option (Fin k))) :=
    fun h => (some_range _).mp h rfl
  change killCompl _ (X none - X (someEmb (Option (Fin k)) none)) ≠ 0
  rw [map_sub, killCompl_X_eq_zero hn, killCompl_X, zero_sub, neg_ne_zero]
  exact first_ne

theorem quad_ne (k : ℕ) : quad k ≠ 0 :=
  mul_ne_zero first_ne (fun h => quad_factor k (by rw [h, map_zero]))

theorem square_kill {V : Type} :
    killCompl (someEmb V) ((X none : PS (Option V)) ^ 2) = 0 := by
  rw [map_pow, killCompl_X_eq_zero (fun h => (some_range (V := V) none).mp h rfl)]
  simp

theorem Y_kill (k : ℕ) :
    killCompl (R := ℚ) (keepRest (Fin k)) y = 0 :=
  killCompl_X_eq_zero (fun h => (keepRest_range (some (none : Option (Fin k)))).mp h rfl)

theorem quad_commute (k : ℕ) (u : PS (Coeff k)) :
    killCompl (keepRest (Fin k)) (replaceFirst (quad k) (quad_const k) u) =
      replaceFirst ((X none : PS (Option (Fin k))) ^ 2) (by simp)
        (killCompl (keepRest (Fin k)) u) := by
  let e := keepRest (Fin k)
  let d : PS (Option (Fin k)) := X none ^ 2
  have hd : constantCoeff d = 0 := by simp [d]
  have h₁ : ∀ j : Coeff k,
      killCompl e (j.elim (quad k) (fun s => X (some s))) =
      replaceFirst d hd (killCompl e (X j)) := by
    intro j
    cases j with
    | none =>
      change killCompl e (quad k) = replaceFirst d hd (killCompl e (X (e none)))
      rw [killCompl_X, replaceFirst_none]
      unfold quad
      change killCompl e (X (e none) * (X (e none) - y)) = d
      rw [map_mul, map_sub, killCompl_X, Y_kill, sub_zero]
      exact (sq _).symm
    | some j =>
      cases j with
      | none =>
        change killCompl e y = replaceFirst d hd (killCompl e y)
        rw [Y_kill, map_zero]
      | some j =>
        change killCompl e (X (e (some j))) = replaceFirst d hd (killCompl e (X (e (some j))))
        rw [killCompl_X, replaceFirst_some]
  let a := fun j : Coeff k => replaceFirst d hd (killCompl e (X j))
  have ha : ∀ j, constantCoeff (a j) = 0 := by
    intro j
    simp only [a, ← h₁]
    cases j with
    | none =>
      change constantCoeff (killCompl e (quad k)) = 0
      change coeff 0 (killCompl e (quad k)) = 0
      rw [coeff_killCompl, embDomain_zero]
      exact quad_const k
    | some j => exact kill_const e (some j)
  have hl : (killCompl e).comp (replaceFirst (quad k) (quad_const k)) = subMap a ha := by
    rw [kill_sub e (kill_const e)]
    unfold replaceFirst
    apply sub_comp
    intro j
    simpa only [← kill_sub e (kill_const e)] using h₁ j
  have hr : (replaceFirst d hd).comp (killCompl e) = subMap a ha := by
    rw [kill_sub e (kill_const e)]
    unfold replaceFirst
    exact sub_comp (fun _ => rfl)
  exact AlgHom.congr_fun (hl.trans hr.symm) u

theorem quad_dvd_y (k : ℕ) (u : PS (Coeff k))
    (h : y ∣ replaceFirst (quad k) (quad_const k) u) : y ∣ u := by
  let e := keepRest (Fin k)
  have h' := (kill_apply_zero_iff e _ keepRest_range _).mpr h
  rw [quad_commute] at h'
  have hinj := replaceFirst_inj ((X none : PS (Option (Fin k))) ^ 2) (by simp)
    square_kill (pow_ne_zero _ first_ne)
  apply (kill_apply_zero_iff e _ keepRest_range _).mp
  exact hinj (h'.trans (map_zero _).symm)

theorem quad_dvd_xy (k n : ℕ) (u : PS (Coeff k))
    (h : (y * x ^ n) ∣ replaceFirst (quad k) (quad_const k) u) : y * x ^ n ∣ u := by
  obtain ⟨v, hv⟩ := replaceFirst_dvd (quad k) (quad_const k) (quad_kill k)
    (x - y) rfl (quad_factor k) n u ((dvd_mul_left _ _).trans h)
  have hy : (y : PS (Coeff k)) ∣ x ^ n * v := hv ▸
    quad_dvd_y k u ((dvd_mul_right _ _).trans h)
  have hnot : ¬ (y : PS (Coeff k)) ∣ x ^ n := by
    intro hh
    have hz := (kill_apply_zero_iff (keepRest (Fin k)) _ keepRest_range _).mpr hh
    change killCompl (keepRest (Fin k)) (X (keepRest (Fin k) none) ^ n) = 0 at hz
    rw [map_pow, killCompl_X] at hz
    exact pow_ne_zero _ first_ne hz
  obtain ⟨w, hw⟩ := ((prime_of_delete (keepRest (Fin k)) _ keepRest_range).dvd_mul.mp hy).resolve_left hnot
  exact ⟨w, by rw [hv, hw]; ac_rfl⟩

theorem fSeries_eq (k : ℕ) :
    fSeries k = rename (keepRest (Option (Fin k))) (quad k) - X (some none) := by
  simp only [fSeries, f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X, includeCoeff, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, rename_X, quad, map_mul, map_sub]
  change (X none : PS (Ambient k)) ^ 2 - X (some (some none)) * X none - X (some none) =
    X none * (X none - X (some (some none))) - X (some none)
  ring


def degreeIndex (k n : ℕ) (i : Fin (n + 1)) : Coeff k →₀ ℕ :=
  single none (n + i.val) + single (some none) (n - i.val + 1)

theorem degreeIndex_inj (k n : ℕ) : Function.Injective (degreeIndex k n) := by
  intro i j h
  have hh := DFunLike.congr_fun h (none : Coeff k)
  simp [degreeIndex] at hh
  exact Fin.ext hh

theorem degreeIndex_degree (k n : ℕ) (i : Fin (n + 1)) :
    degree (degreeIndex k n i) = 2 * n + 1 := by
  simp only [degreeIndex, map_add, degree_single]
  omega

def gen (k n : ℕ) (i : Fin (n + 1)) : PS (Coeff k) :=
  monomial (degreeIndex k n i) 1

theorem gen_eq (k n : ℕ) (i : Fin (n + 1)) :
    gen k n i = (y : PS (Coeff k)) * x ^ n * (x ^ i.val * y ^ (n - i.val)) := by
  unfold gen degreeIndex
  rw [← mul_one (1 : ℚ), ← monomial_mul_monomial, ← X_pow_eq, ← X_pow_eq]
  simp only [pow_succ]
  ring

def buildIdeal (k n : ℕ) : Ideal (PS (Coeff k)) :=
  Ideal.span (Set.range (gen k n))

theorem buildIdeal_dvd (k n : ℕ) :
    buildIdeal k n ≤ Ideal.span {(y : PS (Coeff k)) * x ^ n} := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change gen k n i ∈ (Ideal.span {(y : PS (Coeff k)) * x ^ n})
  rw [Ideal.mem_span_singleton, gen_eq]
  exact dvd_mul_right _ _

theorem buildIdeal_main (k n : ℕ) : (y : PS (Coeff k)) * quad k ^ n ∈ buildIdeal k n := by
  classical
  rw [quad, mul_pow, ← mul_assoc, sub_eq_add_neg, add_pow, Finset.mul_sum]
  apply Ideal.sum_mem
  intro j hj
  have hj' : j < n + 1 := Finset.mem_range.mp hj
  let i : Fin (n + 1) := ⟨j, hj'⟩
  have hmem : gen k n i ∈ buildIdeal k n := Ideal.mem_span_range_self
  have he : (y : PS (Coeff k)) * x ^ n *
      (x ^ j * (-y) ^ (n - j) * (n.choose j : PS (Coeff k))) =
      ((-1 : PS (Coeff k)) ^ (n - j) * (n.choose j : PS (Coeff k))) * gen k n i := by
    rw [gen_eq, neg_eq_neg_one_mul, mul_pow]
    change (y : PS (Coeff k)) * x ^ n *
      (x ^ j * ((-1) ^ (n - j) * y ^ (n - j)) * (n.choose j : PS (Coeff k))) =
      ((-1 : PS (Coeff k)) ^ (n - j) * (n.choose j : PS (Coeff k))) *
        (y * x ^ n * (x ^ j * y ^ (n - j)))
    ring
  rw [he]
  exact Ideal.mul_mem_left _ _ hmem

theorem buildIdeal_order (k n : ℕ) (a : PS (Coeff k)) (ha : a ∈ buildIdeal k n) :
    ((2 * n + 1 : ℕ) : ℕ∞) ≤ a.order := by
  change a ∈ Submodule.span _ _ at ha
  induction ha using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    simp [gen, order_monomial, degreeIndex_degree]
  | zero => simp [order_zero]
  | add a b _ _ ha hb => exact (le_min ha hb).trans min_order_le_add
  | smul r a _ ha =>
    change _ ≤ (r * a).order
    exact ha.trans ((le_add_of_nonneg_left ((zero_le : 0 ≤ order r))).trans le_order_mul)

theorem coeff_mul_top {V : Type} (a b : PS V) (d : V →₀ ℕ)
    (h : ((degree d : ℕ) : ℕ∞) ≤ b.order) :
    coeff d (a * b) = constantCoeff a * coeff d b := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, d)]
  · rfl
  · rintro ⟨p, q⟩ hpq hn
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    have hp : p ≠ 0 := by
      intro hp
      subst p
      simp only [zero_add] at hh
      subst q
      exact hn rfl
    have hd : degree p + degree q = degree d := by rw [← map_add, hh]
    have hpos : 0 < degree p := Nat.pos_of_ne_zero (fun hz => hp ((degree_eq_zero_iff p).mp hz))
    have hlt : degree q < degree d := by omega
    rw [coeff_of_lt_order ((ENat.natCast_lt_natCast.mpr hlt).trans_le h), mul_zero]
  · simp

def leadingVector (k n : ℕ) (a : PS (Coeff k)) : Fin (n + 1) → ℚ :=
  fun i => coeff (degreeIndex k n i) a

theorem buildIdeal_card (k n : ℕ) {S : Finset (PS (Coeff k))}
    (hS : Ideal.span (S : Set (PS (Coeff k))) = buildIdeal k n) : n + 1 ≤ S.card := by
  classical
  let b : S → Fin (n + 1) → ℚ := fun s => leadingVector k n s
  have H (a : PS (Coeff k)) (ha : a ∈ buildIdeal k n) :
      leadingVector k n a ∈ Submodule.span ℚ (Set.range b) := by
    rw [← hS] at ha
    change a ∈ Submodule.span _ _ at ha
    induction ha using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
    | zero =>
      have hz : leadingVector k n 0 = 0 := by
        funext i
        exact map_zero (coeff (degreeIndex k n i))
      rw [hz]
      exact Submodule.zero_mem _
    | add a c _ _ ha hc =>
      have he : leadingVector k n (a + c) = leadingVector k n a + leadingVector k n c := by
        funext i
        exact map_add (coeff (degreeIndex k n i)) a c
      rw [he]
      exact Submodule.add_mem _ ha hc
    | smul r a ha hvec =>
      have hr : leadingVector k n (r • a) = constantCoeff r • leadingVector k n a := by
        funext i
        change coeff (degreeIndex k n i) (r * a) = _
        apply coeff_mul_top
        rw [degreeIndex_degree]
        apply buildIdeal_order
        rw [← hS]
        exact ha
      rw [hr]
      exact Submodule.smul_mem _ _ hvec
  have htop : Submodule.span ℚ (Set.range b) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ (Fin (n + 1))).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have he : leadingVector k n (gen k n i) = Pi.basisFun ℚ (Fin (n + 1)) i := by
      funext j
      rw [Pi.basisFun_apply, Pi.single_apply]
      simp only [leadingVector, gen, coeff_monomial, (degreeIndex_inj k n).eq_iff]
    rw [← he]
    exact H _ Ideal.mem_span_range_self
  have hh := finrank_range_le_card (R := ℚ) b
  change Module.finrank ℚ (Submodule.span ℚ (Set.range b)) ≤ _ at hh
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hh
  simpa only [Fintype.card_coe] using hh

def elimF (k : ℕ) : PS (Ambient k) →ₐ[ℚ] PS (Coeff k) :=
  eliminate (keepRest (Option (Fin k))) (some none) (quad k) (quad_const k)

def liftF (k : ℕ) : PS (Coeff k) →ₐ[ℚ] PS (Ambient k) :=
  rename (keepRest (Option (Fin k)))

theorem elimF_lift (k : ℕ) (u : PS (Coeff k)) : elimF k (liftF k u) = u :=
  eliminate_section _ _ _ _ (fun h => (keepRest_range _).mp h rfl) u

theorem elimF_ker (k : ℕ) :
    (⊥ : Ideal (PS (Coeff k))).comap (elimF k).toRingHom = Ideal.span {fSeries k} := by
  ext u
  change elimF k u ∈ (⊥ : Ideal (PS (Coeff k))) ↔ _
  rw [Submodule.mem_bot, Ideal.mem_span_singleton, fSeries_eq]
  exact eliminate_kernel _ _ _ _ keepRest_range _

theorem elimF_include (k : ℕ) (u : PS (Coeff k)) :
    elimF k (includeCoeff k u) = replaceFirst (quad k) (quad_const k) u :=
  AlgHom.congr_fun (eliminate_include (quad k) (quad_const k)) u

theorem specialize_fSeries (k : ℕ) : specialize k (fSeries k) = gSeries := by
  have ht : specialize k t = X none := killCompl_X (e := keepTX k) none
  have hx : specialize k (X (some none)) = X (some ()) :=
    killCompl_X (e := keepTX k) (some ())
  have hy : specialize k (X (some (some none))) = 0 := by
    apply killCompl_X_eq_zero
    rintro ⟨j, hj⟩
    cases j with
    | none => cases hj
    | some j => cases j; cases hj
  rw [fSeries_eq]
  change specialize k (liftF k (quad k) - X (some none)) = gSeries
  have hq : liftF k (quad k) = t * (t - X (some (some none))) := by
    simp only [liftF, quad, map_mul, map_sub, rename_X]
    rfl
  rw [hq, map_sub, map_mul, map_sub, ht, hx, hy, sub_zero, ← sq]
  simp only [gSeries, g, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  change (X none : PS (Option Unit)) ^ 2 - X (some ()) = X none ^ 2 - rename (someEmb Unit) (X ())
  rw [rename_X]
  rfl

theorem specialize_gen (k n : ℕ) (i : Fin (n + 1)) :
    specialize k (liftF k (gen k n i)) = 0 := by
  have hy : specialize k (liftF k y) = 0 := by
    change killCompl (keepTX k) (rename (keepRest (Option (Fin k))) (X (some none))) = 0
    rw [rename_X]
    apply killCompl_X_eq_zero
    rintro ⟨j, hj⟩
    cases j with
    | none => cases hj
    | some j => cases j; cases hj
  simp only [gen_eq, map_mul, hy, zero_mul]

theorem idealWitness (k n : ℕ) : ∃ I : Ideal (PS (Ambient k)),
    fSeries k ∈ I ∧
    I.map (specialize k).toRingHom = Ideal.span {gSeries} ∧
    I.comap (includeCoeff k).toRingHom = Ideal.span {y * x ^ n} ∧
    ∀ S : Finset (PS (Ambient k)), Ideal.span (S : Set (PS (Ambient k))) = I →
      n + 1 ≤ S.card := by
  classical
  let J := buildIdeal k n
  let I₀ := J.map (liftF k).toRingHom
  let K := Ideal.span {fSeries k}
  let I := I₀ ⊔ K
  have hs : Function.Surjective (elimF k).toRingHom :=
    fun u => ⟨liftF k u, elimF_lift k u⟩
  have hmap : I₀.map (elimF k).toRingHom = J := by
    unfold I₀
    rw [Ideal.map_map]
    have hi : (elimF k).toRingHom.comp (liftF k).toRingHom = RingHom.id _ :=
      RingHom.ext (elimF_lift k)
    rw [hi, Ideal.map_id]
  have hcomap : J.comap (elimF k).toRingHom = I := by
    rw [← hmap, Ideal.comap_map_of_surjective _ hs, elimF_ker]
  refine ⟨I, (show K ≤ I from le_sup_right) (Ideal.subset_span (by simp)), ?_, ?_, ?_⟩
  · have hzero : I₀.map (specialize k).toRingHom = ⊥ := by
      unfold I₀ J buildIdeal
      rw [Ideal.map_map, Ideal.map_span]
      apply le_antisymm _ bot_le
      apply Ideal.span_le.mpr
      rintro _ ⟨u, ⟨i, rfl⟩, rfl⟩
      change specialize k (liftF k (gen k n i)) = 0
      exact specialize_gen k n i
    unfold I K
    rw [Ideal.map_sup, hzero, bot_sup_eq, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun u : PS (Option Unit) => Ideal.span {u}) (specialize_fSeries k)
  · ext u
    rw [← hcomap]
    change elimF k (includeCoeff k u) ∈ buildIdeal k n ↔ _
    rw [elimF_include, Ideal.mem_span_singleton]
    constructor
    · intro hu
      exact quad_dvd_xy k n u (Ideal.mem_span_singleton.mp (buildIdeal_dvd k n hu))
    · rintro ⟨v, rfl⟩
      rw [map_mul, map_mul, map_pow, replaceFirst_some, replaceFirst_none]
      exact Ideal.mul_mem_right _ _ (buildIdeal_main k n)
  · intro S hS
    let T := S.image (elimF k)
    have hT : Ideal.span (T : Set (PS (Coeff k))) = J := by
      rw [Finset.coe_image]
      change Ideal.span ((elimF k).toRingHom '' (S : Set (PS (Ambient k)))) = J
      rw [← Ideal.map_span, hS, ← hcomap, Ideal.map_comap_of_surjective _ hs]
    exact (buildIdeal_card k n hT).trans Finset.card_image_le

theorem specialize_f (k : ℕ) : (f k).map (specializeCoeff k).toRingHom = g := by
  have hx : specializeCoeff k x = X () := killCompl_X (e := keepX k) ()
  have hy : specializeCoeff k y = 0 := by
    apply killCompl_X_eq_zero
    rintro ⟨⟨⟩, h⟩
    cases h
  simp [f, g, hx, hy]

theorem g_monic : g.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)

theorem g_irred : Irreducible g := by
  classical
  let Q : Ideal (PS Unit) := RingHom.ker (constantCoeff (σ := Unit) (R := ℚ))
  have hQ : Q = Ideal.span {X ()} := by
    ext a
    change constantCoeff a = 0 ↔ _
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    constructor
    · intro ha d hd
      have h : d = 0 := by apply Finsupp.ext; rintro ⟨⟩; exact hd
      subst d
      exact ha
    · intro h
      exact h 0 rfl
  have hdeg : g.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree g_monic.ne_zero]
    unfold g
    rw [Polynomial.natDegree_X_pow_sub_C]
    rfl
  refine Polynomial.irreducible_of_eisenstein_criterion (P := Q)
    (RingHom.ker_isPrime _) ?_ ?_ ?_ ?_ g_monic.isPrimitive
  · rw [g_monic.leadingCoeff]
    change constantCoeff (1 : PS Unit) ≠ 0
    simp
  · intro i hi
    rw [hdeg] at hi
    have hne : i ≠ 2 := by intro he; simp [he] at hi
    change constantCoeff (g.coeff i) = 0
    simp [g, Polynomial.coeff_X_pow, hne, Polynomial.coeff_C, apply_ite constantCoeff]
  · rw [hdeg]
    decide
  · rw [hQ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp only [g, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_zero,
      show (0 : ℕ) ≠ 2 by decide, if_false, zero_sub]
    intro h
    have hh := (X_pow_dvd_iff.mp h) (single () 1) (by simp)
    rw [map_neg, X, coeff_monomial_same] at hh
    exact (neg_ne_zero.mpr one_ne_zero) hh

theorem f_monic (k : ℕ) : (f k).Monic := by
  unfold f
  rw [sub_sub]
  apply Polynomial.monic_X_pow_sub
  apply (Polynomial.degree_add_le _ _).trans_lt
  exact max_lt
    ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide))
    ((Polynomial.degree_C_le).trans_lt (by decide))

def sole : Unit ↪ Option Unit := ⟨fun _ => none, fun _ _ _ => Subsingleton.elim _ _⟩

theorem sole_range (i : Option Unit) : i ∈ Set.range sole ↔ i ≠ some () := by
  cases i with
  | none => exact ⟨fun _ => by simp, fun _ => ⟨(), rfl⟩⟩
  | some i =>
    cases i
    constructor
    · rintro ⟨j, h⟩
      change none = some () at h
      cases h
    · exact fun h => (h rfl).elim

def sqPS : PS Unit := X () ^ 2

theorem sqPS_const : constantCoeff sqPS = 0 := by simp [sqPS]

def sqSub : PS Unit →ₐ[ℚ] PS Unit :=
  subMap (fun _ => sqPS) (fun _ => sqPS_const)

theorem sqSub_inj : Function.Injective sqSub := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hd : ∀ (v : PS Unit), constantCoeff v = 0 → X () ∣ v := by
    intro v hv
    apply X_dvd_iff.mpr
    intro d hd
    have hz : d = 0 := by apply Finsupp.ext; rintro ⟨⟩; exact hd
    subst d
    exact hv
  have hconst (v : PS Unit) : constantCoeff (sqSub v) = constantCoeff v := by
    have hz : constantCoeff (v - C (constantCoeff v)) = 0 := by simp
    have hw := constantCoeff_subst_eq_zero
      (hasSubst_of_constantCoeff_zero (fun (_ : Unit) => sqPS_const))
      (fun _ => sqPS_const) hz
    have h' : constantCoeff (sqSub (v - C (constantCoeff v))) = 0 := by
      simpa only [sqSub, subMap, substAlgHom_apply] using hw
    have hC : sqSub (C (constantCoeff v)) = C (constantCoeff v) :=
      AlgHom.commutes sqSub (constantCoeff v)
    rwa [map_sub, hC, map_sub, constantCoeff_C, sub_eq_zero] at h'
  have hpow (n : ℕ) (v : PS Unit) (hv : sqSub v = 0) : (X () : PS Unit) ^ n ∣ v := by
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      have hz : constantCoeff v = 0 := by rw [← hconst, hv, map_zero]
      obtain ⟨w, rfl⟩ := hd v hz
      have hw : sqSub w = 0 := by
        have hX : sqSub (X ()) = sqPS := subMap_X _ _ _
        rw [map_mul, hX] at hv
        exact (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (X_ne ()))
      obtain ⟨r, hr⟩ := ih w hw
      exact ⟨r, by rw [hr, pow_succ', mul_assoc]⟩
  apply MvPowerSeries.ext
  intro d
  rw [map_zero]
  exact X_pow_dvd_iff.mp (hpow (d () + 1) u hu) d (Nat.lt_succ_self _)

theorem elim_g_include :
    (eliminate sole (some ()) sqPS sqPS_const).comp (rename (someEmb Unit)) = sqSub := by
  trans (subMap (fun j => eliminate sole (some ()) sqPS sqPS_const (X j))
      (eliminate_const sole (some ()) sqPS sqPS_const)).comp
      (subMap (X ∘ (someEmb Unit : Unit → Option Unit)) (fun _ => constantCoeff_X _))
  · exact congrArg₂ AlgHom.comp (eliminate_sub sole (some ()) sqPS sqPS_const)
      (rename_sub (someEmb Unit))
  unfold sqSub
  apply sub_comp
  rintro ⟨⟩
  simp only [← eliminate_sub]
  change killCompl sole (shear sole (some ()) sqPS sqPS_const (X (some ()))) = sqPS
  have hmiss : (some () : Option Unit) ∉ Set.range sole := fun h => (sole_range _).mp h rfl
  rw [shear_pivot, map_add, killCompl_X_eq_zero hmiss, killCompl_rename_app, zero_add]

theorem g_inj :
    Function.Injective ((Ideal.Quotient.mk (Ideal.span {gSeries})).comp
      (rename (R := ℚ) (someEmb Unit)).toRingHom) := by
  have hg : gSeries = rename sole sqPS - X (some ()) := by
    simp [gSeries, g, sqPS, Polynomial.eval₂_X_pow, rename_X, someEmb, sole]
    rfl
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  change Ideal.Quotient.mk _ (rename (someEmb Unit) u) = 0 at hu
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hg] at hu
  have he := (eliminate_kernel sole (some ()) sqPS sqPS_const sole_range _).mpr hu
  exact sqSub_inj (((AlgHom.congr_fun elim_g_include u).symm.trans he).trans (map_zero _).symm)

end
end OMA.Aux_mo_293431

theorem OMA.solution : type_of% @OMA.S_mo_293431.main := by
  open OMA.Aux_mo_293431 in
  refine ⟨g_monic, g_irred, g_inj, fun k => ⟨f_monic k, ?_, specialize_f k, ?_, idealWitness k⟩⟩
  · let : IsDomain (OMA.S_mo_293431.PS (OMA.S_mo_293431.Coeff k)) := NoZeroDivisors.to_isDomain _
    let : IsDomain (OMA.S_mo_293431.PS Unit) := NoZeroDivisors.to_isDomain _
    apply (f_monic k).irreducible_of_irreducible_map (φ := (OMA.S_mo_293431.specializeCoeff k).toRingHom)
    rw [specialize_f]
    exact g_irred
  · rw [fSeries_eq]
    exact eliminate_inj_quotient (quad k) (quad_const k) (quad_kill k) (quad_ne k)
