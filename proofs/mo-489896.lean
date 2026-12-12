import OMAStatements.S_mo_489896
import Mathlib

namespace OMA.W2652

abbrev CA (n : ℕ) : Type := ℤ ⧸ LinearMap.range
        ((1 - (-1 : ℤ) ^ n) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

theorem bA_aux (n : ℕ) : LinearMap.range ((1 - (-1 : ℤ) ^ (n + 1)) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≤
    LinearMap.ker ((Submodule.mkQ (LinearMap.range
        ((1 - (-1 : ℤ) ^ n) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))).comp
        ((if Even (n + 1) then (1 : ℤ) else 0) • LinearMap.id)) := by
  intro x hx
  rcases hx with ⟨y, rfl⟩
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.mk_eq_zero]
  by_cases h : Even (n + 1)
  · rcases h with ⟨m, hm⟩
    refine ⟨0, ?_⟩
    have hpow : (-1 : ℤ) ^ (n + 1) = 1 := by
      rw [hm, ← two_mul, pow_mul]
      norm_num
    simp [hpow]
  · refine ⟨0, ?_⟩
    simp [h]

def bA (n : ℕ) : CA (n + 1) →ₗ[ℤ] CA n :=
  Submodule.liftQ _
    ((Submodule.mkQ _).comp ((if Even (n + 1) then (1 : ℤ) else 0) • LinearMap.id)) (bA_aux n)

theorem bA_mk (n : ℕ) (x : ℤ) : bA n (Submodule.Quotient.mk x)
    = Submodule.Quotient.mk ((if Even (n + 1) then (1 : ℤ) else 0) * x) := rfl

theorem CA_zero_iff (n : ℕ) (x : ℤ) :
    (Submodule.Quotient.mk x : CA n) = 0 ↔ ∃ y : ℤ, (1 - (-1 : ℤ) ^ n) * y = x := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

theorem partA (k : ℕ) :
      Nonempty ((LinearMap.ker (bA (2 * k)) ⧸
        (LinearMap.range (bA (2 * k + 1))).comap (LinearMap.ker (bA (2 * k))).subtype) ≃+
        PUnit) ∧
      Nonempty ((LinearMap.ker (bA (2 * k + 1)) ⧸
        (LinearMap.range (bA (2 * k + 2))).comap (LinearMap.ker (bA (2 * k + 1))).subtype) ≃+ ℤ) ∧
      Nonempty ((CA 0 ⧸ LinearMap.range (bA 0)) ≃+ ℤ) := by
  have ev2 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
  have od1 : ¬ Even (2 * k + 1) := by simp
  have od3 : ¬ Even (2 * k + 2 + 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨k + 1, by ring⟩
  have hp1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hsurj : LinearMap.range (bA (2 * k + 1)) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        refine ⟨Submodule.Quotient.mk x, ?_⟩
        rw [bA_mk, if_pos ev2, one_mul]
    haveI : Subsingleton (LinearMap.ker (bA (2 * k)) ⧸
        (LinearMap.range (bA (2 * k + 1))).comap (LinearMap.ker (bA (2 * k))).subtype) := by
      rw [Submodule.Quotient.subsingleton_iff, hsurj, Submodule.comap_top]
    exact ⟨{ toFun := fun _ => PUnit.unit, invFun := fun _ => 0,
             left_inv := fun x => Subsingleton.elim _ _, right_inv := fun _ => rfl,
             map_add' := fun _ _ => rfl }⟩
  · have hzero : LinearMap.range (bA (2 * k + 2)) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      apply LinearMap.ext
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H x => rw [bA_mk, if_neg od3, zero_mul]; rfl
    have hS : (LinearMap.range (bA (2 * k + 2))).comap (LinearMap.ker (bA (2 * k + 1))).subtype = ⊥ := by
      rw [hzero, Submodule.comap_bot, Submodule.ker_subtype]
    have hker : ∀ m : ℤ, ((Submodule.mkQ _).comp ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) m
        ∈ LinearMap.ker (bA (2 * k + 1)) := by
      intro m
      rw [LinearMap.mem_ker]
      change bA (2 * k + 1) (Submodule.Quotient.mk (2 * m)) = 0
      rw [bA_mk, if_pos ev2, one_mul, CA_zero_iff]
      exact ⟨m, by rw [hp1]; ring⟩
    let g : ℤ →ₗ[ℤ] LinearMap.ker (bA (2 * k + 1)) := LinearMap.codRestrict _ _ hker
    have hg : Function.Bijective g := by
      constructor
      · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro m hm
        have h1 := congrArg Subtype.val hm
        change (Submodule.Quotient.mk (2 * m) : CA (2 * k + 1 + 1)) = 0 at h1
        rw [CA_zero_iff] at h1
        obtain ⟨y, hy⟩ := h1
        have hp : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := ev2.neg_one_pow
        rw [hp] at hy
        omega
      · rintro ⟨z, hz⟩
        induction z using Submodule.Quotient.induction_on with
        | H x =>
          rw [LinearMap.mem_ker, bA_mk, if_pos ev2, one_mul, CA_zero_iff] at hz
          obtain ⟨y, hy⟩ := hz
          refine ⟨y, Subtype.ext ?_⟩
          change (Submodule.Quotient.mk (2 * y) : CA (2 * k + 1 + 1)) = Submodule.Quotient.mk x
          rw [← hy, hp1]; norm_num
    exact ⟨((Submodule.quotEquivOfEqBot _ hS).trans (LinearEquiv.ofBijective g hg).symm).toAddEquiv⟩
  · have hzero : LinearMap.range (bA 0) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      apply LinearMap.ext
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H x => rw [bA_mk, if_neg (by decide), zero_mul]; rfl
    have h0 : LinearMap.range ((1 - (-1 : ℤ) ^ 0) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) = ⊥ := by
      rw [LinearMap.range_eq_bot]; simp
    exact ⟨((Submodule.quotEquivOfEqBot _ hzero).trans (Submodule.quotEquivOfEqBot _ h0)).toAddEquiv⟩

end OMA.W2652

namespace OMA.W2652

def tC : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 × Fin 2 → ℤ) :=
        { toFun := fun x p => -x (p.2, p.1)
          map_add' := fun x y => by funext p; simp only [Pi.add_apply]; ring
          map_smul' := fun r x => by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

def b1C : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
        { toFun := fun x a =>
            (if a = 0 then x (0, 0) - x (0, 0)
             else (x (0, 1) + x (1, 0)) - (x (1, 0) + x (0, 1)))
          map_add' := fun x y => by funext a; simp only [Pi.add_apply]; split_ifs <;> ring
          map_smul' := fun r x => by funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

def b2C : (Fin 2 × Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 × Fin 2 → ℤ) :=
        { toFun := fun x p =>
            match p with
            | (0, 0) => x (0, 0, 0) - x (0, 0, 0) + x (0, 0, 0)
            | (0, 1) => x (0, 0, 1) - (x (0, 0, 1) + x (0, 1, 0)) + x (0, 1, 0)
            | (1, 0) => (x (0, 1, 0) + x (1, 0, 0)) - x (1, 0, 0) + (x (0, 0, 1) + x (1, 0, 0))
            | (1, 1) => (x (0, 1, 1) + x (1, 0, 1)) - (x (1, 0, 1) + x (1, 1, 0)) +
                (x (0, 1, 1) + x (1, 1, 0))
          map_add' := fun x y => by
            funext ⟨a, b⟩
            fin_cases a <;> fin_cases b <;> simp only [Pi.add_apply] <;> ring
          map_smul' := fun r x => by
            funext ⟨a, b⟩
            fin_cases a <;> fin_cases b <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }

def psiC : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] ZMod 2 :=
  (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.proj ((1 : Fin 2), (1 : Fin 2)))

theorem psiC_apply (x : Fin 2 × Fin 2 → ℤ) : psiC x = ((x (1, 1) : ℤ) : ZMod 2) := rfl

theorem psiC_le : LinearMap.range (LinearMap.id - tC) ≤ LinearMap.ker psiC := by
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.mem_ker, psiC_apply]
  change (((w (1, 1) - -w (1, 1) : ℤ)) : ZMod 2) = 0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨w (1, 1), by ring⟩

theorem partC :
      (∀ x, b1C x = 0) ∧
      Nonempty (((Fin 2 → ℤ) ⧸ LinearMap.range b1C) ≃+ (Fin 2 → ℤ)) ∧
      Nonempty ((((Fin 2 × Fin 2 → ℤ) ⧸ LinearMap.range (LinearMap.id - tC)) ⧸
        LinearMap.range ((Submodule.mkQ (LinearMap.range (LinearMap.id - tC))).comp b2C)) ≃+ ZMod 2) := by
  have hb1 : ∀ x, b1C x = 0 := by
    intro x
    funext a
    change (if a = 0 then x (0, 0) - x (0, 0)
             else (x (0, 1) + x (1, 0)) - (x (1, 0) + x (0, 1))) = 0
    split_ifs <;> ring
  refine ⟨hb1, ?_, ?_⟩
  · have h0 : LinearMap.range b1C = ⊥ := by
      rw [LinearMap.range_eq_bot]
      exact LinearMap.ext hb1
    exact ⟨(Submodule.quotEquivOfEqBot _ h0).toAddEquiv⟩
  · let psi : ((Fin 2 × Fin 2 → ℤ) ⧸ LinearMap.range (LinearMap.id - tC)) →ₗ[ℤ] ZMod 2 :=
      Submodule.liftQ _ psiC psiC_le
    have hsurj : Function.Surjective psi := by
      intro z
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
      refine ⟨Submodule.Quotient.mk (fun _ => m), ?_⟩
      rfl
    have hker : LinearMap.range ((Submodule.mkQ (LinearMap.range (LinearMap.id - tC))).comp b2C)
        = LinearMap.ker psi := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        change (((b2C x) (1, 1) : ℤ) : ZMod 2) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        change (2 : ℤ) ∣ (x (0, 1, 1) + x (1, 0, 1)) - (x (1, 0, 1) + x (1, 1, 0)) +
                (x (0, 1, 1) + x (1, 1, 0))
        exact ⟨x (0, 1, 1), by ring⟩
      · intro z hz
        induction z using Submodule.Quotient.induction_on with
        | H y =>
          rw [LinearMap.mem_ker] at hz
          change (((y (1, 1) : ℤ)) : ZMod 2) = 0 at hz
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
          obtain ⟨d, hd⟩ := hz
          refine ⟨fun p => if p = (0, 0, 0) then y (0, 0) else if p = (1, 0, 0) then y (1, 0) - y (0, 1)
            else if p = (0, 1, 1) then d else 0, ?_⟩
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk y
          rw [eq_comm, Submodule.Quotient.eq]
          refine ⟨fun p => if p = (0, 1) then y (0, 1) else 0, ?_⟩
          funext ⟨a, b⟩
          fin_cases a <;> fin_cases b <;>
            simp [tC, b2C, hd] <;> ring
    exact ⟨((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective psi hsurj)).toAddEquiv⟩

end OMA.W2652

namespace OMA.W2652
open Finset

def tW (n : ℕ) : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) :=
        { toFun := fun x j => (-1 : ℤ) ^ n * x ⟨(j.1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
          map_add' := fun x y => by funext j; simp [mul_add]
          map_smul' := fun r x => by funext j; simp [mul_left_comm] }

def bRaw (n : ℕ) : (Fin (n + 2) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) :=
        { toFun := fun x j =>
            (∑ i : Fin (n + 2),
              ((-1 : ℤ) ^ i.1 *
                (if i.1 < j.1 + 1 then
                  (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ else 0)
                 else 0) +
               (-1 : ℤ) ^ i.1 *
                (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ else 0))) +
            (-1 : ℤ) ^ (n + 1) *
              (if j.1 = 0 then x ⟨0, Nat.succ_pos _⟩ + x ⟨n + 1, Nat.lt_succ_self _⟩
               else x ⟨j.1, by omega⟩)
          map_add' := fun x y => by
            funext j
            simp only [Pi.add_apply]
            have hsum :
                (∑ i : Fin (n + 2),
                  ((-1 : ℤ) ^ i.1 *
                    (if i.1 < j.1 + 1 then
                      (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ + y ⟨j.1 + 1, h⟩ else 0)
                     else 0) +
                   (-1 : ℤ) ^ i.1 *
                    (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ + y ⟨j.1, by omega⟩ else 0))) =
                (∑ i : Fin (n + 2),
                  ((-1 : ℤ) ^ i.1 *
                    (if i.1 < j.1 + 1 then
                      (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ else 0)
                     else 0) +
                   (-1 : ℤ) ^ i.1 *
                    (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ else 0))) +
                (∑ i : Fin (n + 2),
                  ((-1 : ℤ) ^ i.1 *
                    (if i.1 < j.1 + 1 then
                      (if h : j.1 + 1 < n + 2 then y ⟨j.1 + 1, h⟩ else 0)
                     else 0) +
                   (-1 : ℤ) ^ i.1 *
                    (if j.1 ≤ i.1 ∧ i.1 < n + 1 then y ⟨j.1, by omega⟩ else 0))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
            rw [hsum]
            split_ifs <;> ring
          map_smul' := fun r x => by
            funext j
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [mul_add, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
            · split_ifs <;> ring }

def ext0 {n : ℕ} (x : Fin (n + 1) → ℤ) : ℕ → ℤ := fun i => if h : i < n + 1 then x ⟨i, h⟩ else 0

def E (m : ℕ) : ℤ := if Even m then 0 else 1

theorem sumE' (m : ℕ) : ∑ i ∈ range m, (-1 : ℤ) ^ i = E m := by
  induction m with
  | zero => simp [E]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : Even m
    · simp [E, Nat.even_add_one, h, h.neg_one_pow]
    · simp [E, Nat.even_add_one, h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

theorem Lcut (f : ℕ → ℤ) (N m : ℕ) (hm : m ≤ N) :
    ∑ i ∈ range N, (if i < m then f i else 0) = ∑ i ∈ range m, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem core (n j : ℕ) (hj : j ≤ n) (a b : ℤ) :
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.1 * (if i.1 < j + 1 then a else 0) +
      (-1 : ℤ) ^ i.1 * (if j ≤ i.1 ∧ i.1 < n + 1 then b else 0))
      = E (j + 1) * a + (E (n + 1) - E j) * b := by
  have hsum : (∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.1 * (if i.1 < j + 1 then a else 0) +
      (-1 : ℤ) ^ i.1 * (if j ≤ i.1 ∧ i.1 < n + 1 then b else 0)))
      = ∑ i ∈ range (n + 2), ((-1 : ℤ) ^ i * (if i < j + 1 then a else 0) +
      (-1 : ℤ) ^ i * (if j ≤ i ∧ i < n + 1 then b else 0)) :=
    Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ i * (if i < j + 1 then a else 0) +
      (-1 : ℤ) ^ i * (if j ≤ i ∧ i < n + 1 then b else 0))) (n + 2)
  rw [hsum, Finset.sum_add_distrib]
  congr 1
  · have h1 : ∀ i ∈ range (n + 2), (-1 : ℤ) ^ i * (if i < j + 1 then a else 0)
        = if i < j + 1 then (-1 : ℤ) ^ i * a else 0 := by
      intro i _; split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Lcut _ _ _ (by omega), ← Finset.sum_mul, sumE']
  · have h1 : ∀ i ∈ range (n + 2), (-1 : ℤ) ^ i * (if j ≤ i ∧ i < n + 1 then b else 0)
        = (if i < n + 1 then (-1 : ℤ) ^ i * b else 0) - (if i < j then (-1 : ℤ) ^ i * b else 0) := by
      intro i _
      split_ifs <;> first | (exfalso; omega) | simp
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Lcut _ _ _ (by omega), Lcut _ _ _ (by omega),
      ← Finset.sum_mul, ← Finset.sum_mul, sumE', sumE', sub_mul]

theorem bRaw_apply (n : ℕ) (x : Fin (n + 2) → ℤ) (j : Fin (n + 1)) :
    bRaw n x j = E (j.1 + 1) * ext0 x (j.1 + 1) + (E (n + 1) - E j.1) * ext0 x j.1 +
      (-1 : ℤ) ^ (n + 1) * (if j.1 = 0 then ext0 x 0 + ext0 x (n + 1) else ext0 x j.1) := by
  have hj1 : j.1 + 1 < n + 2 := by omega
  have e1 : ext0 x (j.1 + 1) = x ⟨j.1 + 1, hj1⟩ := dif_pos hj1
  have e2 : ext0 x j.1 = x ⟨j.1, by omega⟩ := dif_pos (by omega)
  have e3 : ext0 x 0 = x ⟨0, Nat.succ_pos _⟩ := dif_pos (Nat.succ_pos _)
  have e4 : ext0 x (n + 1) = x ⟨n + 1, Nat.lt_succ_self _⟩ := dif_pos (Nat.lt_succ_self _)
  rw [e1, e2, e3, e4, ← core n j.1 (by omega)]
  unfold bRaw
  simp only [LinearMap.coe_mk, AddHom.coe_mk, dif_pos hj1]

def phi (n : ℕ) : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ j : Fin (n + 1), ((-1 : ℤ) ^ n) ^ j.1 * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

theorem phi_eq (n : ℕ) (x : Fin (n + 1) → ℤ) :
    phi n x = ∑ i ∈ range (n + 1), ((-1 : ℤ) ^ n) ^ i * ext0 x i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ n) ^ i * ext0 x i) (n + 1)]
  change ∑ j : Fin (n + 1), ((-1 : ℤ) ^ n) ^ j.1 * x j = _
  apply Finset.sum_congr rfl
  intro j _
  have : ext0 x j.1 = x j := dif_pos j.2
  rw [this]

theorem phi_bRaw (n : ℕ) (x : Fin (n + 2) → ℤ) :
    phi n (bRaw n x) = if Even n then 0 else phi (n + 1) x := by
  have h1 : phi n (bRaw n x) = ∑ i ∈ range (n + 1), ((-1 : ℤ) ^ n) ^ i *
      (E (i + 1) * ext0 x (i + 1) + (E (n + 1) - E i) * ext0 x i +
      (-1 : ℤ) ^ (n + 1) * (if i = 0 then ext0 x 0 + ext0 x (n + 1) else ext0 x i)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℤ) ^ n) ^ i *
      (E (i + 1) * ext0 x (i + 1) + (E (n + 1) - E i) * ext0 x i +
      (-1 : ℤ) ^ (n + 1) * (if i = 0 then ext0 x 0 + ext0 x (n + 1) else ext0 x i))) (n + 1)]
    change ∑ j : Fin (n + 1), ((-1 : ℤ) ^ n) ^ j.1 * bRaw n x j = _
    apply Finset.sum_congr rfl
    intro j _
    rw [bRaw_apply]
  rw [h1]
  have hE0 : E 0 = 0 := by simp [E]
  by_cases hn : Even n
  · rw [if_pos hn]
    have hs : (-1 : ℤ) ^ n = 1 := hn.neg_one_pow
    have hE : E (n + 1) = 1 := by simp [E, Nat.even_add_one, hn]
    have hm : (-1 : ℤ) ^ (n + 1) = -1 := by rw [pow_succ, hs]; ring
    have key : ∀ i ∈ range (n + 1), ((-1 : ℤ) ^ n) ^ i *
      (E (i + 1) * ext0 x (i + 1) + (E (n + 1) - E i) * ext0 x i +
      (-1 : ℤ) ^ (n + 1) * (if i = 0 then ext0 x 0 + ext0 x (n + 1) else ext0 x i))
      = (E (i + 1) * ext0 x (i + 1) - E i * ext0 x i) + (if i = 0 then - ext0 x (n + 1) else 0) := by
      intro i _
      rw [hs, hE, hm, one_pow]
      by_cases h0 : i = 0
      · subst h0; rw [if_pos rfl, if_pos rfl]; ring
      · rw [if_neg h0, if_neg h0]; ring
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib,
      Finset.sum_range_sub (fun i => E i * ext0 x i), Finset.sum_ite_eq', hE, hE0]
    simp
  · rw [if_neg hn]
    have hodd := Nat.not_even_iff_odd.mp hn
    have hs : (-1 : ℤ) ^ n = -1 := hodd.neg_one_pow
    have hE : E (n + 1) = 0 := by simp [E, Nat.even_add_one, hn]
    have hm : (-1 : ℤ) ^ (n + 1) = 1 := by rw [pow_succ, hs]; ring
    have key : ∀ i ∈ range (n + 1), ((-1 : ℤ) ^ n) ^ i *
      (E (i + 1) * ext0 x (i + 1) + (E (n + 1) - E i) * ext0 x i +
      (-1 : ℤ) ^ (n + 1) * (if i = 0 then ext0 x 0 + ext0 x (n + 1) else ext0 x i))
      = (E (i + 1) * ext0 x (i + 1) - E i * ext0 x i) + ext0 x i
        + (if i = 0 then ext0 x (n + 1) else 0) := by
      intro i _
      rw [hs, hE, hm]
      by_cases hi : Even i
      · have e1 : E i = 0 := by simp [E, hi]
        have e2 : E (i + 1) = 1 := by simp [E, Nat.even_add_one, hi]
        rw [hi.neg_one_pow, e1, e2]
        by_cases h0 : i = 0
        · subst h0; rw [if_pos rfl, if_pos rfl]; ring
        · rw [if_neg h0, if_neg h0]; ring
      · have e1 : E i = 1 := by simp [E, hi]
        have e2 : E (i + 1) = 0 := by simp [E, Nat.even_add_one, hi]
        have h0 : i ≠ 0 := by rintro rfl; exact hi (by decide)
        rw [(Nat.not_even_iff_odd.mp hi).neg_one_pow, e1, e2, if_neg h0, if_neg h0]
        ring
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_range_sub (fun i => E i * ext0 x i), Finset.sum_ite_eq', hE, hE0, phi_eq,
      Finset.sum_range_succ _ (n + 1), hm]
    simp

end OMA.W2652

namespace OMA.W2652
open Finset

theorem phi_tW (n : ℕ) (w : Fin (n + 1) → ℤ) : phi n (tW n w) = phi n w := by
  change ∑ j : Fin (n + 1), ((-1 : ℤ) ^ n) ^ j.1 *
      ((-1 : ℤ) ^ n * w ⟨(j.1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
    = ∑ j : Fin (n + 1), ((-1 : ℤ) ^ n) ^ j.1 * w j
  have hs2 : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by rw [← mul_pow]; simp
  have hsn : ((-1 : ℤ) ^ n) ^ n = (-1 : ℤ) ^ n := by
    rcases Nat.even_or_odd n with h | h
    · simp [h.neg_one_pow]
    · simp [h.neg_one_pow]
  apply Fintype.sum_equiv (Equiv.addRight (Fin.last n))
  intro j
  have hval : ((Equiv.addRight (Fin.last n)) j).1 = (j.1 + n) % (n + 1) := by
    simp [Fin.val_add]
  have hej : (Equiv.addRight (Fin.last n)) j
      = ⟨(j.1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := Fin.ext hval
  rw [hej]
  obtain ⟨jv, hjv⟩ := j
  cases jv with
  | zero =>
    have key : ∀ (m : ℕ) (hm : m < n + 1), m = n →
        ((-1 : ℤ) ^ n) ^ 0 * ((-1 : ℤ) ^ n * w ⟨m, hm⟩) = ((-1 : ℤ) ^ n) ^ m * w ⟨m, hm⟩ := by
      intro m hm hmn
      subst hmn
      rw [hsn]; ring
    exact key _ _ (by rw [zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self n)])
  | succ i =>
    have key : ∀ (m : ℕ) (hm : m < n + 1), m = i →
        ((-1 : ℤ) ^ n) ^ (i + 1) * ((-1 : ℤ) ^ n * w ⟨m, hm⟩) = ((-1 : ℤ) ^ n) ^ m * w ⟨m, hm⟩ := by
      intro m hm hmi
      subst hmi
      rw [pow_succ]
      linear_combination (((-1 : ℤ) ^ n) ^ m * w ⟨m, hm⟩) * hs2
    exact key _ _ (by
      rw [show i + 1 + n = i + (n + 1) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])

def Yrec (s : ℤ) (X : ℕ → ℤ) : ℕ → ℤ
  | 0 => X 0
  | m + 1 => X (m + 1) + s * Yrec s X m

theorem Y_closed (s : ℤ) (hs2 : s * s = 1) (X : ℕ → ℤ) (m : ℕ) :
    Yrec s X m = s ^ m * ∑ i ∈ range (m + 1), s ^ i * X i := by
  induction m with
  | zero => simp [Yrec]
  | succ m ih =>
    have h1 : s ^ (m + 1) * s ^ (m + 1) = 1 := by rw [← mul_pow, hs2, one_pow]
    rw [Finset.sum_range_succ _ (m + 1)]
    change X (m + 1) + s * Yrec s X m = _
    rw [ih]
    linear_combination (-(X (m + 1))) * h1

theorem ker_le (n : ℕ) (x : Fin (n + 1) → ℤ) (hx : phi n x = 0) :
    x ∈ LinearMap.range (LinearMap.id - tW n) := by
  have hs2 : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by rw [← mul_pow]; simp
  refine ⟨fun j => Yrec ((-1 : ℤ) ^ n) (ext0 x) j.1, ?_⟩
  funext j
  change Yrec ((-1 : ℤ) ^ n) (ext0 x) j.1 -
    (-1 : ℤ) ^ n * Yrec ((-1 : ℤ) ^ n) (ext0 x) ((j.1 + n) % (n + 1)) = x j
  have hxj : ext0 x j.1 = x j := dif_pos j.2
  rw [← hxj]
  obtain ⟨jv, hjv⟩ := j
  cases jv with
  | zero =>
    change Yrec ((-1 : ℤ) ^ n) (ext0 x) 0 -
      (-1 : ℤ) ^ n * Yrec ((-1 : ℤ) ^ n) (ext0 x) ((0 + n) % (n + 1)) = ext0 x 0
    rw [zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self n), Y_closed _ hs2 _ n, ← phi_eq, hx]
    simp [Yrec]
  | succ i =>
    change Yrec ((-1 : ℤ) ^ n) (ext0 x) (i + 1) -
      (-1 : ℤ) ^ n * Yrec ((-1 : ℤ) ^ n) (ext0 x) ((i + 1 + n) % (n + 1)) = ext0 x (i + 1)
    rw [show i + 1 + n = i + (n + 1) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    change ext0 x (i + 1) + (-1 : ℤ) ^ n * Yrec ((-1 : ℤ) ^ n) (ext0 x) i - _ = _
    ring

theorem range_eq_ker (n : ℕ) : LinearMap.range (LinearMap.id - tW n) = LinearMap.ker (phi n) := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply, phi_tW, sub_self]
  · intro x hx
    exact ker_le n x hx

abbrev CW (n : ℕ) : Type := (Fin (n + 1) → ℤ) ⧸ LinearMap.range (LinearMap.id - tW n)

theorem mk_zero_iff (n : ℕ) (x : Fin (n + 1) → ℤ) :
    (Submodule.Quotient.mk x : CW n) = 0 ↔ phi n x = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, range_eq_ker, LinearMap.mem_ker]

theorem bW_aux (n : ℕ) : LinearMap.range (LinearMap.id - tW (n + 1)) ≤
    LinearMap.ker ((Submodule.mkQ (LinearMap.range (LinearMap.id - tW n))).comp (bRaw n)) := by
  intro x hx
  rw [range_eq_ker, LinearMap.mem_ker] at hx
  rw [LinearMap.mem_ker]
  change (Submodule.Quotient.mk (bRaw n x) : CW n) = 0
  rw [mk_zero_iff, phi_bRaw, hx, ite_self]

def bW (n : ℕ) : CW (n + 1) →ₗ[ℤ] CW n :=
  Submodule.liftQ _ ((Submodule.mkQ _).comp (bRaw n)) (bW_aux n)

theorem phi_single (n : ℕ) (c : ℤ) : phi n (fun j => if j.1 = 0 then c else 0) = c := by
  change ∑ j : Fin (n + 1), ((-1 : ℤ) ^ n) ^ j.1 * (if j.1 = 0 then c else 0) = c
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro b _ hb
    have hb0 : ¬ (b.1 = 0) := fun h => hb (Fin.ext h)
    rw [if_neg hb0, mul_zero]
  · simp

theorem partB : ∃ bW1 : ∀ n : ℕ, CW (n + 1) →ₗ[ℤ] CW n,
        (∀ n x, bW1 n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (bRaw n x)) ∧
        (∀ n x, bW1 n (bW1 (n + 1) x) = 0) ∧
        Nonempty ((CW 0 ⧸ LinearMap.range (bW1 0)) ≃+ ℤ) ∧
        (∀ n : ℕ, Subsingleton (LinearMap.ker (bW1 n) ⧸
          (LinearMap.range (bW1 (n + 1))).comap (LinearMap.ker (bW1 n)).subtype)) := by
  refine ⟨bW, fun n x => rfl, ?_, ?_, ?_⟩
  · intro n x
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      change (Submodule.Quotient.mk (bRaw n (bRaw (n + 1) y)) : CW n) = 0
      rw [mk_zero_iff, phi_bRaw]
      split_ifs with h
      · rfl
      · rw [phi_bRaw, if_pos (by rw [Nat.even_add_one]; exact h)]
  · have hzero : LinearMap.range (bW 0) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      apply LinearMap.ext
      intro z
      induction z using Submodule.Quotient.induction_on with
      | H y =>
        change (Submodule.Quotient.mk (bRaw 0 y) : CW 0) = 0
        rw [mk_zero_iff, phi_bRaw, if_pos (by decide)]
    have hsurj : Function.Surjective (phi 0) := fun m => ⟨_, phi_single 0 m⟩
    exact ⟨((Submodule.quotEquivOfEqBot _ hzero).trans
      ((Submodule.quotEquivOfEq _ _ (range_eq_ker 0)).trans
        (LinearMap.quotKerEquivOfSurjective (phi 0) hsurj))).toAddEquiv⟩
  · intro n
    by_cases hn : Even n
    · have hsurj : LinearMap.range (bW (n + 1)) = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro z
        induction z using Submodule.Quotient.induction_on with
        | H y =>
          refine ⟨Submodule.Quotient.mk (fun j => if j.1 = 0 then phi (n + 1) y else 0), ?_⟩
          change (Submodule.Quotient.mk (bRaw (n + 1) _) : CW (n + 1)) = Submodule.Quotient.mk y
          rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_zero_iff, map_sub, phi_bRaw,
            if_neg (by rw [Nat.even_add_one]; exact not_not.mpr hn), phi_single, sub_self]
      rw [Submodule.Quotient.subsingleton_iff, hsurj, Submodule.comap_top]
    · have hk : ∀ z : CW (n + 1), bW n z = 0 → z = 0 := by
        intro z hz
        induction z using Submodule.Quotient.induction_on with
        | H y =>
          change (Submodule.Quotient.mk (bRaw n y) : CW n) = 0 at hz
          rw [mk_zero_iff, phi_bRaw, if_neg hn] at hz
          rw [mk_zero_iff]
          exact hz
      have hsub : Subsingleton (LinearMap.ker (bW n)) :=
        ⟨fun a b => Subtype.ext ((hk a.1 a.2).trans (hk b.1 b.2).symm)⟩
      exact (Submodule.Quotient.mk_surjective _).subsingleton

end OMA.W2652

theorem OMA.solution : type_of% @OMA.S_mo_489896.main :=
  ⟨fun k => OMA.W2652.partA k, OMA.W2652.partB, OMA.W2652.partC⟩
