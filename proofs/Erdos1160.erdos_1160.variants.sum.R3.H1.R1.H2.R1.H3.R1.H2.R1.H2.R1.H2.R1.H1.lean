import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finite.Sigma
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Order.WellFounded
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
Wolf-Pyber bound on irreducible solvable linear `m`-tuples over `ZMod p`
(`Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1`).
-/

open scoped BigOperators Pointwise
open Finset

namespace OMA.WolfPyberLinear

/- ### Section 1: Thin generators, subgroup/automorphism counts, and elementary abelian bridge -/

theorem thin_relative_generators {G : Type*} [Group G] [Finite G] (H : Subgroup G) (s : Finset G) :
    ∃ t : Finset G, t ⊆ s ∧
      H ⊔ Subgroup.closure (t : Set G) = H ⊔ Subgroup.closure (s : Set G) ∧
      2 ^ t.card * Nat.card H ≤ Nat.card (H ⊔ Subgroup.closure (s : Set G) : Subgroup G) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, rfl, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨t, hts, ht, hpow⟩ := ih
    let A := H ⊔ Subgroup.closure (s : Set G)
    let J := H ⊔ Subgroup.closure ((insert x s : Finset G) : Set G)
    have hle : A ≤ J := sup_le_sup_left (Subgroup.closure_mono (by simp)) _
    have hxJ : x ∈ J :=
      (show Subgroup.closure ((insert x s : Finset G) : Set G) ≤ J from le_sup_right)
        (Subgroup.subset_closure (by simp))
    by_cases hxA : x ∈ A
    · have heq : J = A := by
        apply le_antisymm _ hle
        apply sup_le le_sup_left
        apply (Subgroup.closure_le _).2
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hxA, fun _ hy => (show Subgroup.closure (s : Set G) ≤ A from le_sup_right)
          (Subgroup.subset_closure hy)⟩
      exact ⟨t, hts.trans (Finset.subset_insert _ _), ht.trans heq.symm, by
        change 2 ^ t.card * Nat.card H ≤ Nat.card J
        rw [heq]
        exact hpow⟩
    · have hlt : Nat.card A < Nat.card J := by
        apply lt_of_not_ge
        intro h
        exact hxA ((Subgroup.eq_of_le_of_card_ge hle h).ge hxJ)
      obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hle
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all
      refine ⟨insert x t, Finset.insert_subset_insert _ hts, ?_, ?_⟩
      · simp only [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union]
        simpa only [sup_left_comm H] using congrArg (Subgroup.closure {x} ⊔ ·) ht
      · change 2 ^ (insert x t).card * Nat.card H ≤ Nat.card J
        rw [Finset.card_insert_of_notMem (fun h => hx (hts h)), pow_succ, mul_right_comm, hk]
        exact Nat.mul_le_mul hpow hk2

theorem thin_generators {G : Type*} [Group G] [Finite G] (s : Finset G) :
    ∃ t : Finset G, t ⊆ s ∧ Subgroup.closure (t : Set G) = Subgroup.closure (s : Set G) ∧
      2 ^ t.card ≤ Nat.card (Subgroup.closure (s : Set G)) := by
  simpa using thin_relative_generators (⊥ : Subgroup G) s

lemma exists_gen_fin_log {G : Type*} [Group G] [Finite G] (K : Subgroup G) :
    ∃ gen : Fin (Nat.log 2 (Nat.card G)) → G, Subgroup.closure (Set.range gen) = K := by
  classical
  let L := Nat.log 2 (Nat.card G)
  by_cases hK : K = ⊥
  · subst hK
    refine ⟨fun _ => 1, eq_bot_iff.mpr ?_⟩
    rw [Subgroup.closure_le]
    rintro _ ⟨_, rfl⟩
    exact Subgroup.one_mem _
  · let _ : Fintype G := Fintype.ofFinite G
    let sK : Finset G := (K : Set G).toFinset
    obtain ⟨t, _, hcl, hpow⟩ := thin_generators sK
    have hsK_cl : Subgroup.closure (sK : Set G) = K := by
      simp [sK]
    rw [hsK_cl] at hcl hpow
    have hK_le_G : Nat.card K ≤ Nat.card G :=
      Nat.le_of_dvd Nat.card_pos K.card_subgroup_dvd_card
    have ht_le_L : t.card ≤ L :=
      Nat.le_log_of_pow_le (by decide) (hpow.trans hK_le_G)
    let e : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let gen (i : Fin L) : G := if h : i.val < t.card then (e ⟨i.val, h⟩).1 else 1
    refine ⟨gen, ?_⟩
    rw [← hcl]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      dsimp only [gen]
      split_ifs with h
      · exact Subgroup.subset_closure (e ⟨i.val, h⟩).2
      · exact Subgroup.one_mem _
    · rw [Subgroup.closure_le]
      intro x hx
      let j := e.symm ⟨x, hx⟩
      refine Subgroup.subset_closure ⟨⟨j.val, j.isLt.trans_le ht_le_L⟩, ?_⟩
      dsimp only [gen]
      rw [dif_pos j.isLt]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

lemma card_subgroups_le_pow_log (G : Type*) [Group G] [Finite G] :
    Nat.card (Subgroup G) ≤ (Nat.card G) ^ (Nat.log 2 (Nat.card G)) := by
  classical
  let _ : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  choose code hcode using fun K : Subgroup G => exists_gen_fin_log K
  have hinj : Function.Injective code := by
    intro A B h
    rw [← hcode A, ← hcode B, h]
  calc Nat.card (Subgroup G)
      ≤ Nat.card (Fin (Nat.log 2 (Nat.card G)) → G) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card G) ^ (Nat.log 2 (Nat.card G)) := by simp [Nat.card_fun]

lemma card_mulAut_le_pow_log (G : Type*) [Group G] [Finite G] :
    Nat.card (MulAut G) ≤ (Nat.card G) ^ (Nat.log 2 (Nat.card G)) := by
  classical
  let _ : Finite (MulAut G) :=
    Finite.of_injective (fun φ : MulAut G => (φ : G → G)) DFunLike.coe_injective
  obtain ⟨gen, hgen⟩ := exists_gen_fin_log (⊤ : Subgroup G)
  let code (φ : MulAut G) (i : Fin (Nat.log 2 (Nat.card G))) : G := φ (gen i)
  have hinj : Function.Injective code := by
    intro φ₁ φ₂ h
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  calc Nat.card (MulAut G)
      ≤ Nat.card (Fin (Nat.log 2 (Nat.card G)) → G) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card G) ^ (Nat.log 2 (Nat.card G)) := by simp [Nat.card_fun]

lemma exists_gen_prime_pow_aux {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) :
    ∀ (b : ℕ) (K : Subgroup P), K.index ∣ p ^ b → ∀ m : ℕ, b ≤ m →
      ∃ gen : Fin m → P, K ⊔ Subgroup.closure (Set.range gen) = ⊤ := by
  intro b
  induction b with
  | zero =>
    intro K hK m _
    have hK1 : K.index = 1 := Nat.dvd_one.mp (by simpa using hK)
    have hKt : K = ⊤ := Subgroup.index_eq_one.mp hK1
    exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
  | succ b ih =>
    intro K hK m hm
    by_cases hKt : K = ⊤
    · exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
        by_contra h
        exact hKt (eq_top_iff.mpr fun y _ => by_contra fun hy => h ⟨y, hy⟩)
      set K' : Subgroup P := K ⊔ Subgroup.zpowers x
      have hmul : K.relIndex K' * K'.index = K.index := Subgroup.relIndex_mul_index le_sup_left
      have hrel_ne1 : K.relIndex K' ≠ 1 := by
        rw [Ne, Subgroup.relIndex_eq_one]
        intro hle
        exact hx (hle (le_sup_right (a := K) (Subgroup.mem_zpowers x)))
      let q := (K.relIndex K').minFac
      have hq : q.Prime := Nat.minFac_prime hrel_ne1
      have hq_dvd_pb : q ∣ p ^ (b + 1) :=
        (Nat.minFac_dvd _).trans ((Dvd.intro K'.index hmul).trans hK)
      have hqp : q = p :=
        (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_dvd_pb) |>.resolve_left hq.ne_one
      obtain ⟨d, hd⟩ : p ∣ K.relIndex K' := hqp ▸ Nat.minFac_dvd _
      have hdvd' : K'.index ∣ p ^ b := by
        have h1 : p * (d * K'.index) ∣ p * p ^ b := by
          have heq1 : p * (d * K'.index) = K.index := by
            calc p * (d * K'.index) = (p * d) * K'.index := (mul_assoc p d _).symm
              _ = K.relIndex K' * K'.index := by rw [← hd]
              _ = K.index := hmul
          rw [heq1, ← pow_succ' p b]
          exact hK
        exact (Dvd.intro_left d rfl).trans (Nat.dvd_of_mul_dvd_mul_left hp.pos h1)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨gen', hgen'⟩ := ih K' hdvd' m' (by omega)
      refine ⟨Fin.cons x gen', ?_⟩
      rw [eq_top_iff, ← hgen']
      refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [Subgroup.zpowers_le]
        exact le_sup_right (a := K) (Subgroup.subset_closure ⟨0, rfl⟩)
      · refine le_sup_of_le_right (Subgroup.closure_mono ?_)
        rintro _ ⟨i, rfl⟩
        exact ⟨i.succ, rfl⟩

lemma card_mulAut_prime_pow_le {P : Type*} [Group P] [Finite P] {p k : ℕ}
    (hp : p.Prime) (hP : Nat.card P = p ^ k) :
    Nat.card (MulAut P) ≤ p ^ (k ^ 2) := by
  classical
  let _ : Finite (MulAut P) :=
    Finite.of_injective (fun φ : MulAut P => (φ : P → P)) DFunLike.coe_injective
  obtain ⟨gen, hgen⟩ := exists_gen_prime_pow_aux hp k (⊥ : Subgroup P)
    (by rw [Subgroup.index_bot, hP]) k le_rfl
  have hgen' : Subgroup.closure (Set.range gen) = ⊤ := by simpa using hgen
  let code (φ : MulAut P) (i : Fin k) : P := φ (gen i)
  have hinj : Function.Injective code := by
    intro φ₁ φ₂ h
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense hgen'
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  calc Nat.card (MulAut P)
      ≤ Nat.card (Fin k → P) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card P) ^ k := by simp [Nat.card_fun]
    _ = p ^ (k ^ 2) := by rw [hP, ← pow_mul, sq]

/-- Elementary abelian `p`-group of order `p^d` is isomorphic to `Multiplicative (Fin d → ZMod p)`. -/
noncomputable def elemAbelianEquivPi {V : Type*} [Group V] [Finite V] {p d : ℕ}
    (hp : p.Prime) (hcard : Nat.card V = p ^ d) (hcomm : IsMulCommutative V)
    (hexp : ∀ x : V, x ^ p = 1) :
    V ≃* Multiplicative (Fin d → ZMod p) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  letI : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun a b => hcomm.is_comm.comm a b }
  have hp_zero : ∀ v : Additive V, p • v = 0 := by
    intro v
    apply Additive.toMul.injective
    change (Additive.toMul v) ^ p = 1
    exact hexp _
  let modV : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule hp_zero
  letI : Module (ZMod p) (Additive V) := modV
  let finV : Finite (Additive V) := Finite.of_equiv V Additive.ofMul
  letI : Finite (Additive V) := finV
  let mfinV : Module.Finite (ZMod p) (Additive V) :=
    @Module.Finite.of_finite (ZMod p) (Additive V) _ _ modV finV
  let r := @Module.finrank (ZMod p) (Additive V) _ _ modV
  let mfreeV : @Module.Free (ZMod p) (Additive V) _ _ modV :=
    @Module.Free.of_divisionRing (ZMod p) (Additive V) _ _ modV
  let b : @Module.Basis (Fin r) (ZMod p) (Additive V) _ _ modV :=
    @Module.finBasis (ZMod p) (Additive V) _ _ modV mfreeV _ mfinV
  have hcard_eq : p ^ d = p ^ r := by
    calc p ^ d = Nat.card V := hcard.symm
      _ = Nat.card (Additive V) := (Nat.card_congr Additive.ofMul).symm
      _ = Nat.card (Fin r → ZMod p) := Nat.card_congr b.equivFun.toEquiv
      _ = (Nat.card (ZMod p)) ^ r := by rw [Nat.card_fun, Nat.card_fin]
      _ = p ^ r := by rw [Nat.card_zmod]
  have hd_eq : r = d := (Nat.pow_right_injective hp.one_lt hcard_eq).symm
  let e_idx : Fin r ≃ Fin d := finCongr hd_eq
  let e_pi : (Fin r → ZMod p) ≃+ (Fin d → ZMod p) :=
    { toFun := fun f i => f (e_idx.symm i)
      invFun := fun f j => f (e_idx j)
      left_inv := fun f => funext fun j => congrArg f (e_idx.symm_apply_apply j)
      right_inv := fun f => funext fun i => congrArg f (e_idx.apply_symm_apply i)
      map_add' := fun _ _ => rfl }
  let e_add : Additive V ≃+ (Fin d → ZMod p) := b.equivFun.toAddEquiv.trans e_pi
  exact
    { toFun := fun v => Multiplicative.ofAdd (e_add (Additive.ofMul v))
      invFun := fun f => Additive.toMul (e_add.symm (Multiplicative.toAdd f))
      left_inv := fun v => by simp
      right_inv := fun f => by simp
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (e_add (Additive.ofMul x + Additive.ofMul y)) = _
        rw [map_add]
        rfl }

/- ### Arithmetic inequalities for permutation and linear bounds -/

lemma cube_le_eight_pow : ∀ u : ℕ, 1 ≤ u → u ^ 3 ≤ 8 ^ (u - 1)
  | 0, h => absurd h (by omega)
  | 1, _ => by decide
  | u + 2, _ => by
    have ih := cube_le_eight_pow (u + 1) (by omega)
    have hstep : (u + 2) ^ 3 ≤ 8 * (u + 1) ^ 3 := by
      have hring : 8 * (u + 1) ^ 3 = (u + 2) ^ 3 + (7 * u ^ 3 + 18 * u ^ 2 + 12 * u) := by ring
      omega
    calc (u + 2) ^ 3 ≤ 8 * (u + 1) ^ 3 := hstep
      _ ≤ 8 * 8 ^ u := Nat.mul_le_mul_left 8 ih
      _ = 8 ^ (u + 1) := by rw [← pow_succ']

lemma prime_pow_quad_le_32_pow {q : ℕ} (hq : 2 ≤ q) :
    ∀ k : ℕ, 1 ≤ k → q ^ (k + k ^ 2) ≤ 32 ^ (q ^ k - 1)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    have hq1 : 1 ≤ q := by omega
    calc q ^ (1 + 1 ^ 2) = q ^ 2 := by ring
      _ ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ 8 ^ (q - 1) := cube_le_eight_pow q hq1
      _ ≤ 32 ^ (q ^ 1 - 1) := by
          rw [pow_one]
          exact Nat.pow_le_pow_left (by decide) _
  | 2, _ => by
    have hq2 : 1 ≤ q ^ 2 := by nlinarith
    calc q ^ (2 + 2 ^ 2) = (q ^ 2) ^ 3 := by ring
      _ ≤ 8 ^ (q ^ 2 - 1) := cube_le_eight_pow (q ^ 2) hq2
      _ ≤ 32 ^ (q ^ 2 - 1) := Nat.pow_le_pow_left (by decide) _
  | k + 3, _ => by
    let m := k + 2
    have hm : 2 ≤ m := by omega
    have ih := prime_pow_quad_le_32_pow hq m (by omega)
    have hexp : (m + 1) + (m + 1) ^ 2 ≤ 2 * (m + m ^ 2) := by nlinarith
    have hqm_pos : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have h2qm : 2 * q ^ m - 2 ≤ q ^ (m + 1) - 1 := by
      have hmul : 2 * q ^ m ≤ q ^ (m + 1) :=
        (Nat.mul_le_mul_right (q ^ m) hq).trans_eq (pow_succ' q m).symm
      omega
    calc q ^ ((k + 3) + (k + 3) ^ 2)
        = q ^ ((m + 1) + (m + 1) ^ 2) := rfl
      _ ≤ q ^ (2 * (m + m ^ 2)) := Nat.pow_le_pow_right (by omega) hexp
      _ = (q ^ (m + m ^ 2)) ^ 2 := by rw [mul_comm 2, pow_mul]
      _ ≤ (32 ^ (q ^ m - 1)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = 32 ^ (2 * (q ^ m - 1)) := (pow_mul' 32 2 (q ^ m - 1)).symm
      _ = 32 ^ (2 * q ^ m - 2) := by congr 1; omega
      _ ≤ 32 ^ (q ^ (m + 1) - 1) := Nat.pow_le_pow_right (by decide) h2qm

lemma log2_le_self (u : ℕ) : Nat.log 2 u ≤ u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hpow : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 hu
    exact (Nat.lt_two_pow_self (n := Nat.log 2 u)).le.trans hpow

lemma factorial_le_two_pow_sq (t : ℕ) : Nat.factorial t ≤ 2 ^ (t ^ 2) := by
  calc Nat.factorial t
      ≤ t ^ t := Nat.factorial_le_pow t
    _ ≤ (2 ^ t) ^ t := Nat.pow_le_pow_left t.lt_two_pow_self.le t
    _ = 2 ^ (t ^ 2) := by rw [← pow_mul, sq]

lemma succ_fourth_le_twenty_pow : ∀ L : ℕ, 1 ≤ L → (L + 1) ^ 4 ≤ 20 * (2 ^ L) ^ 2 - 28
  | 0, h => absurd h (by omega)
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | k + 4, _ => by
    have ih : (k + 4) ^ 4 ≤ 20 * (2 ^ (k + 3)) ^ 2 - 28 :=
      succ_fourth_le_twenty_pow (k + 3) (by omega)
    have hstep : (k + 5) ^ 4 ≤ 4 * (k + 4) ^ 4 := by
      have hring : 4 * (k + 4) ^ 4 =
          (k + 5) ^ 4 + (3 * k ^ 4 + 44 * k ^ 3 + 234 * k ^ 2 + 524 * k + 399) := by ring
      omega
    have hpow2 : (2 ^ (k + 4)) ^ 2 = 4 * (2 ^ (k + 3)) ^ 2 := by
      have h1 : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := pow_succ' 2 (k + 3)
      rw [h1]
      ring
    have h64 : 64 ≤ (2 ^ (k + 3)) ^ 2 := by
      have h8 : 2 ^ 3 ≤ 2 ^ (k + 3) :=
        Nat.pow_le_pow_right (by decide) (show 3 ≤ k + 3 by omega)
      nlinarith
    change (k + 5) ^ 4 ≤ 20 * (2 ^ (k + 4)) ^ 2 - 28
    rw [hpow2]
    omega

lemma log_fourth_le_pow {t : ℕ} (ht : 2 ≤ t) :
    (t ^ (1 + Nat.log 2 t)) ^ (Nat.log 2 (t ^ (1 + Nat.log 2 t))) ≤ 2 ^ (20 * t ^ 2 - 28) := by
  let L := Nat.log 2 t
  have ht_pos : 0 < t := by omega
  have hL_pos : 1 ≤ L := Nat.log_pos (by decide) ht
  have ht_le : t ≤ 2 ^ (L + 1) := (Nat.lt_pow_succ_log_self (by decide) t).le
  have hA : t ^ (1 + L) ≤ 2 ^ ((L + 1) ^ 2) := by
    calc t ^ (1 + L) ≤ (2 ^ (L + 1)) ^ (1 + L) := Nat.pow_le_pow_left ht_le (1 + L)
      _ = 2 ^ ((L + 1) ^ 2) := by rw [← pow_mul]; congr 1; ring
  have hlogA : Nat.log 2 (t ^ (1 + L)) ≤ (L + 1) ^ 2 := by
    by_cases h0 : Nat.log 2 (t ^ (1 + L)) = 0
    · omega
    · have hp : 2 ^ Nat.log 2 (t ^ (1 + L)) ≤ 2 ^ ((L + 1) ^ 2) :=
        (Nat.pow_log_le_self 2 (Nat.pow_pos ht_pos).ne').trans hA
      exact (Nat.pow_le_pow_iff_right (by decide)).mp hp
  have h2L_le_t : 2 ^ L ≤ t := Nat.pow_log_le_self 2 (by omega)
  have hL4 : (L + 1) ^ 4 ≤ 20 * (2 ^ L) ^ 2 - 28 := succ_fourth_le_twenty_pow L hL_pos
  have hmain_exp : (L + 1) ^ 2 * (L + 1) ^ 2 ≤ 20 * t ^ 2 - 28 := by
    have ht2 : (2 ^ L) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left h2L_le_t 2
    have h4 : (L + 1) ^ 2 * (L + 1) ^ 2 = (L + 1) ^ 4 := by ring
    rw [h4]
    omega
  calc (t ^ (1 + L)) ^ (Nat.log 2 (t ^ (1 + L)))
      ≤ (2 ^ ((L + 1) ^ 2)) ^ (Nat.log 2 (t ^ (1 + L))) := Nat.pow_le_pow_left hA _
    _ ≤ (2 ^ ((L + 1) ^ 2)) ^ ((L + 1) ^ 2) :=
        Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by decide)) hlogA
    _ = 2 ^ ((L + 1) ^ 2 * (L + 1) ^ 2) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ (20 * t ^ 2 - 28) := Nat.pow_le_pow_right (by decide) hmain_exp

/- ### Section 2: Solvable Permutation Groups (`Equiv.Perm (Fin t)`) -/

/-- Conjugation of permutations by an equivalence as a group isomorphism. -/
def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := by
    apply Equiv.ext
    intro x
    simp [Equiv.permCongr_apply]

/-- Stabilizer of a subset `O : Finset α` in `Equiv.Perm α`. -/
def permSetStab {α : Type*} [DecidableEq α] (O : Finset α) : Subgroup (Equiv.Perm α) where
  carrier := {σ | ∀ x, x ∈ O ↔ σ x ∈ O}
  one_mem' _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ x := (hτ x).trans (hσ (τ x))
  inv_mem' {σ} hσ x := ⟨fun hx => (hσ (σ⁻¹ x)).mpr (by simpa using hx),
    fun hx => by simpa using (hσ (σ⁻¹ x)).mp hx⟩

/-- Restriction isomorphism `permSetStab O ≃* Perm ↥O × Perm ↥Oᶜ`. -/
def permSetStabEquiv {α : Type*} [Fintype α] [DecidableEq α] (O : Finset α) :
    permSetStab O ≃* Equiv.Perm ↥O × Equiv.Perm ↥Oᶜ where
  toFun σ :=
    ( { toFun := fun x => ⟨σ.1 x.1, (σ.2 x.1).mp x.2⟩
        invFun := fun x => ⟨σ.1⁻¹ x.1, ((permSetStab O).inv_mem σ.2 x.1).mp x.2⟩
        left_inv := fun x => Subtype.ext (σ.1.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (σ.1.apply_symm_apply x.1) },
      { toFun := fun x => ⟨σ.1 x.1, Finset.mem_compl.mpr
          (fun h => (Finset.mem_compl.mp x.2) ((σ.2 x.1).mpr h))⟩
        invFun := fun x => ⟨σ.1⁻¹ x.1, Finset.mem_compl.mpr
          (fun h => (Finset.mem_compl.mp x.2) (((permSetStab O).inv_mem σ.2 x.1).mpr h))⟩
        left_inv := fun x => Subtype.ext (σ.1.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (σ.1.apply_symm_apply x.1) } )
  invFun p :=
    ⟨ { toFun := fun x => if hx : x ∈ O then (p.1 ⟨x, hx⟩).1 else (p.2 ⟨x, Finset.mem_compl.mpr hx⟩).1
        invFun := fun x => if hx : x ∈ O then (p.1.symm ⟨x, hx⟩).1 else (p.2.symm ⟨x, Finset.mem_compl.mpr hx⟩).1
        left_inv := fun x => by
          dsimp only
          by_cases hx : x ∈ O
          · rw [dif_pos hx, dif_pos (p.1 ⟨x, hx⟩).2]
            exact congrArg Subtype.val (p.1.symm_apply_apply ⟨x, hx⟩)
          · have hxc : (p.2 ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ O :=
              Finset.mem_compl.mp (p.2 ⟨x, Finset.mem_compl.mpr hx⟩).2
            rw [dif_neg hx, dif_neg hxc]
            exact congrArg Subtype.val (p.2.symm_apply_apply ⟨x, Finset.mem_compl.mpr hx⟩)
        right_inv := fun x => by
          dsimp only
          by_cases hx : x ∈ O
          · rw [dif_pos hx, dif_pos (p.1.symm ⟨x, hx⟩).2]
            exact congrArg Subtype.val (p.1.apply_symm_apply ⟨x, hx⟩)
          · have hxc : (p.2.symm ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ O :=
              Finset.mem_compl.mp (p.2.symm ⟨x, Finset.mem_compl.mpr hx⟩).2
            rw [dif_neg hx, dif_neg hxc]
            exact congrArg Subtype.val (p.2.apply_symm_apply ⟨x, Finset.mem_compl.mpr hx⟩) },
      fun x => by
        by_cases hx : x ∈ O
        · simp only [Equiv.coe_fn_mk, dif_pos hx]
          exact ⟨fun _ => (p.1 ⟨x, hx⟩).2, fun _ => hx⟩
        · simp only [Equiv.coe_fn_mk, dif_neg hx]
          have hxc : (p.2 ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ O :=
            Finset.mem_compl.mp (p.2 ⟨x, Finset.mem_compl.mpr hx⟩).2
          exact ⟨fun h => absurd h hx, fun h => absurd h hxc⟩ ⟩
  left_inv σ := by
    ext x
    by_cases hx : x ∈ O <;> simp
  right_inv p := by
    ext ⟨x, hx⟩
    · simp
    · have hxc : x ∉ O := Finset.mem_compl.mp hx
      simp [hxc]
  map_mul' σ τ := by
    ext ⟨x, hx⟩ <;> rfl

/-- Standard wreath subgroup of `Equiv.Perm (Fin r × Fin b)` permuting `Prod.fst` fibers. -/
def permWreathSub (r b : ℕ) : Subgroup (Equiv.Perm (Fin r × Fin b)) where
  carrier := {σ | ∀ i : Fin r, ∀ j₁ j₂ : Fin b, (σ (i, j₁)).1 = (σ (i, j₂)).1}
  one_mem' _ _ _ := rfl
  mul_mem' {σ τ} hσ hτ i j₁ j₂ := by
    have h1 := hτ i j₁ j₂
    let i' := (τ (i, j₁)).1
    have hτ₁ : τ (i, j₁) = (i', (τ (i, j₁)).2) := Prod.ext rfl rfl
    have hτ₂ : τ (i, j₂) = (i', (τ (i, j₂)).2) := Prod.ext h1.symm rfl
    change (σ (τ (i, j₁))).1 = (σ (τ (i, j₂))).1
    rw [hτ₁, hτ₂]
    exact hσ i' _ _
  inv_mem' {σ} hσ i j₁ j₂ := by
    by_cases hb : b = 0
    · exact Fin.elim0 (hb ▸ j₁)
    · let p₁ := σ⁻¹ (i, j₁)
      let p₂ := σ⁻¹ (i, j₂)
      have hp₁ : σ p₁ = (i, j₁) := σ.apply_symm_apply (i, j₁)
      have hp₂ : σ p₂ = (i, j₂) := σ.apply_symm_apply (i, j₂)
      -- Show `p₁.1 = p₂.1`: on `Fin r`, `k ↦ (σ (k, ⟨0, _⟩)).1` is surjective since `σ` sends
      -- `{p₁.1} × Fin b` into `{(σ p₁).1} × Fin b = {i} × Fin b`!
      let f_top (k : Fin r) : Fin r := (σ (k, ⟨0, Nat.pos_of_ne_zero hb⟩)).1
      have hf_p₁ : f_top p₁.1 = i :=
        (hσ p₁.1 ⟨0, Nat.pos_of_ne_zero hb⟩ p₁.2).trans (congrArg Prod.fst hp₁)
      have hf_p₂ : f_top p₂.1 = i :=
        (hσ p₂.1 ⟨0, Nat.pos_of_ne_zero hb⟩ p₂.2).trans (congrArg Prod.fst hp₂)
      have hsurj : Function.Surjective f_top := by
        intro m
        let q := σ⁻¹ (m, ⟨0, Nat.pos_of_ne_zero hb⟩)
        refine ⟨q.1, ?_⟩
        exact (hσ q.1 ⟨0, Nat.pos_of_ne_zero hb⟩ q.2).trans
          (congrArg Prod.fst (σ.apply_symm_apply (m, ⟨0, Nat.pos_of_ne_zero hb⟩)))
      exact (Finite.surjective_iff_bijective.mp hsurj).1 (hf_p₁.trans hf_p₂.symm)

/-- Top permutation homomorphism `permWreathSub r b →* Equiv.Perm (Fin r)` for `1 ≤ b`. -/
def permWreathTop {r b : ℕ} (hb : 1 ≤ b) : permWreathSub r b →* Equiv.Perm (Fin r) where
  toFun σ :=
    let j₀ : Fin b := ⟨0, hb⟩
    { toFun := fun i => (σ.1 (i, j₀)).1
      invFun := fun i => (σ.1⁻¹ (i, j₀)).1
      left_inv := fun i => by
        have hinv := (permWreathSub r b).inv_mem σ.2
        have h1 := hinv (σ.1 (i, j₀)).1 j₀ (σ.1 (i, j₀)).2
        exact h1.trans (congrArg Prod.fst (σ.1.symm_apply_apply (i, j₀)))
      right_inv := fun i => by
        have h1 := σ.2 (σ.1⁻¹ (i, j₀)).1 j₀ (σ.1⁻¹ (i, j₀)).2
        exact h1.trans (congrArg Prod.fst (σ.1.apply_symm_apply (i, j₀))) }
  map_one' := by ext; rfl
  map_mul' σ τ := by
    apply Equiv.ext
    intro i
    exact σ.2 (τ.1 (i, ⟨0, hb⟩)).1 (τ.1 (i, ⟨0, hb⟩)).2 ⟨0, hb⟩

/-- Kernel of `permWreathTop` is isomorphic to `Fin r → Equiv.Perm (Fin b)`. -/
def permWreathKerEquiv {r b : ℕ} (hb : 1 ≤ b) :
    (permWreathTop (r := r) hb).ker ≃* (Fin r → Equiv.Perm (Fin b)) where
  toFun σ i :=
    { toFun := fun j => (σ.1.1 (i, j)).2
      invFun := fun j => (σ.1.1⁻¹ (i, j)).2
      left_inv := fun j => by
        have htop : (σ.1.1 (i, j)).1 = i :=
          (σ.1.2 i j ⟨0, hb⟩).trans (Equiv.congr_fun σ.2 i)
        have hpair : σ.1.1 (i, j) = (i, (σ.1.1 (i, j)).2) := Prod.ext htop rfl
        exact congrArg Prod.snd (hpair ▸ σ.1.1.symm_apply_apply (i, j))
      right_inv := fun j => by
        have hinv_ker : σ.1⁻¹ ∈ (permWreathTop (r := r) hb).ker := Subgroup.inv_mem _ σ.2
        have hinv_mem := (permWreathSub r b).inv_mem σ.1.2
        have htop : (σ.1.1⁻¹ (i, j)).1 = i :=
          (hinv_mem i j ⟨0, hb⟩).trans (Equiv.congr_fun hinv_ker i)
        have hpair : σ.1.1⁻¹ (i, j) = (i, (σ.1.1⁻¹ (i, j)).2) := Prod.ext htop rfl
        exact congrArg Prod.snd (hpair ▸ σ.1.1.apply_symm_apply (i, j)) }
  invFun f :=
    ⟨ ⟨ { toFun := fun p => (p.1, f p.1 p.2)
          invFun := fun p => (p.1, (f p.1).symm p.2)
          left_inv := fun ⟨i, j⟩ => Prod.ext rfl ((f i).symm_apply_apply j)
          right_inv := fun ⟨i, j⟩ => Prod.ext rfl ((f i).apply_symm_apply j) },
        fun _ _ _ => rfl ⟩,
      by ext; rfl ⟩
  left_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i, j⟩
    refine Prod.ext ?_ rfl
    exact ((σ.1.2 i j ⟨0, hb⟩).trans (Equiv.congr_fun σ.2 i)).symm
  right_inv f := by funext i; apply Equiv.ext; intro j; rfl
  map_mul' σ τ := by
    funext i
    apply Equiv.ext
    intro j
    have htop : (τ.1.1 (i, j)).1 = i :=
      (τ.1.2 i j ⟨0, hb⟩).trans (Equiv.congr_fun τ.2 i)
    have hpair : τ.1.1 (i, j) = (i, (τ.1.1 (i, j)).2) := Prod.ext htop rfl
    change (σ.1.1 (τ.1.1 (i, j))).2 = (σ.1.1 (i, (τ.1.1 (i, j)).2)).2
    rw [hpair]

noncomputable def orbitQuotientEquiv {t : ℕ} (x₀ : Fin t)
    (G : Subgroup (Equiv.Perm (Fin t))) (htrans : MulAction.IsPretransitive G (Fin t)) :
    G ⧸ MulAction.stabilizer G x₀ ≃ Fin t :=
  Equiv.ofBijective
    (Quotient.lift (fun g : G => g.1 x₀) fun g₁ g₂ h => by
      have hm : g₁⁻¹ * g₂ ∈ MulAction.stabilizer G x₀ := QuotientGroup.leftRel_apply.mp h
      have hfix : (g₁⁻¹ * g₂).1 x₀ = x₀ := hm
      simpa [Equiv.Perm.mul_apply] using (congrArg g₁.1 hfix).symm)
    ⟨fun q₁ q₂ => Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ heq => by
        apply QuotientGroup.eq.mpr
        change (g₁⁻¹ * g₂).1 x₀ = x₀
        simpa [Equiv.Perm.mul_apply] using (congrArg g₁.1.symm heq).symm,
      fun y => by
        obtain ⟨g, rfl⟩ := htrans.exists_smul_eq x₀ y
        exact ⟨QuotientGroup.mk g, rfl⟩⟩

/-- Block coordinate bijection `Fin r × Fin b ≃ Fin t` from an intermediate subgroup `S₀ < K < G`
of a transitive subgroup `G ≤ Perm (Fin t)`. -/
theorem blockEquivOfIntermediate {t : ℕ} (ht : 2 ≤ t)
    (G : Subgroup (Equiv.Perm (Fin t))) (htrans : MulAction.IsPretransitive G (Fin t))
    (S₀ K : Subgroup G)
    (hS₀ : S₀ = MulAction.stabilizer G (⟨0, by omega⟩ : Fin t))
    (hSK : S₀ ≤ K) :
    ∃ β : Fin K.index × Fin (S₀.relIndex K) ≃ Fin t,
      K.index * S₀.relIndex K = t ∧
      ∀ g ∈ G, Equiv.permCongr β.symm g ∈ permWreathSub K.index (S₀.relIndex K) := by
  classical
  subst hS₀
  let x₀ : Fin t := ⟨0, by omega⟩
  let S₀ : Subgroup G := MulAction.stabilizer G x₀
  let r := K.index
  let b := S₀.relIndex K
  let e_orb : G ⧸ S₀ ≃ Fin t := orbitQuotientEquiv x₀ G htrans
  have he_orb_smul : ∀ (g : G) (q : G ⧸ S₀), e_orb (g • q) = g.1 (e_orb q) := by
    intro g q
    refine Quotient.inductionOn' q fun h => rfl
  have hS₀_card : Nat.card (G ⧸ S₀) = t := by
    rw [Nat.card_congr e_orb, Nat.card_fin]
  have hrb_eq : r * b = t := by
    dsimp only [r, b]
    rw [mul_comm, Subgroup.relIndex_mul_index hSK, Subgroup.index_eq_card, hS₀_card]
  let π : G ⧸ S₀ → G ⧸ K := Quotient.map' id fun g₁ g₂ h =>
    QuotientGroup.leftRel_apply.mpr (hSK (QuotientGroup.leftRel_apply.mp h))
  have hπ_smul : ∀ (g : G) (q : G ⧸ S₀), π (g • q) = g • π q := by
    intro g q
    refine Quotient.inductionOn' q fun h => rfl
  have hfib_card : ∀ c : G ⧸ K, Nat.card {q : G ⧸ S₀ // π q = c} = b := by
    intro c
    let g_c : G := c.out
    have hg_c : (QuotientGroup.mk g_c : G ⧸ K) = c := QuotientGroup.out_eq' c
    let f_fib : K ⧸ S₀.subgroupOf K → {q : G ⧸ S₀ // π q = c} :=
      Quotient.lift (fun k : K => ⟨QuotientGroup.mk (g_c * k.1), by
        change QuotientGroup.mk (g_c * k.1) = c
        have hmk : (QuotientGroup.mk (g_c * k.1) : G ⧸ K) = QuotientGroup.mk g_c :=
          QuotientGroup.eq.mpr (by simp [k.2])
        exact hmk.trans hg_c⟩) (by
        intro k₁ k₂ hrel
        apply Subtype.ext
        apply QuotientGroup.eq.mpr
        have hm : k₁⁻¹ * k₂ ∈ S₀.subgroupOf K := QuotientGroup.leftRel_apply.mp hrel
        have heq : (g_c * k₁.1)⁻¹ * (g_c * k₂.1) = (k₁⁻¹ * k₂).1 := by
          change k₁.1⁻¹ * g_c⁻¹ * (g_c * k₂.1) = k₁.1⁻¹ * k₂.1
          group
        rw [heq]
        exact hm)
    have hbij : Function.Bijective f_fib := by
      constructor
      · intro u₁ u₂ heq
        refine Quotient.inductionOn₂' u₁ u₂ (fun k₁ k₂ heq' => ?_) heq
        apply QuotientGroup.eq.mpr
        have hm := QuotientGroup.eq.mp (congrArg Subtype.val heq')
        have heq_g : (g_c * k₁.1)⁻¹ * (g_c * k₂.1) = (k₁⁻¹ * k₂).1 := by
          change k₁.1⁻¹ * g_c⁻¹ * (g_c * k₂.1) = k₁.1⁻¹ * k₂.1
          group
        rwa [heq_g] at hm
      · rintro ⟨q, hqc⟩
        refine Quotient.inductionOn' q (fun g hgc => ?_) hqc
        have hg_in_K : g_c⁻¹ * g ∈ K := by
          apply QuotientGroup.eq.mp
          exact hg_c.trans hgc.symm
        refine ⟨QuotientGroup.mk ⟨g_c⁻¹ * g, hg_in_K⟩, Subtype.ext ?_⟩
        change QuotientGroup.mk (g_c * (g_c⁻¹ * g)) = QuotientGroup.mk g
        rw [mul_inv_cancel_left]
    exact (Nat.card_congr (Equiv.ofBijective f_fib hbij)).symm
  letI : Fintype (G ⧸ K) := Fintype.ofFinite _
  letI : Fintype (G ⧸ S₀) := Fintype.ofFinite _
  have hr_card : Fintype.card (G ⧸ K) = r := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  let e_r : Fin r ≃ G ⧸ K := (Fintype.equivFinOfCardEq hr_card).symm
  have he_b : ∀ i : Fin r, Nonempty (Fin b ≃ {q : G ⧸ S₀ // π q = e_r i}) := by
    intro i
    letI : Fintype {q : G ⧸ S₀ // π q = e_r i} := Fintype.ofFinite _
    have hc : Fintype.card {q : G ⧸ S₀ // π q = e_r i} = b := by
      rw [← Nat.card_eq_fintype_card]
      exact hfib_card (e_r i)
    exact ⟨(Fintype.equivFinOfCardEq hc).symm⟩
  let e_b (i : Fin r) : Fin b ≃ {q : G ⧸ S₀ // π q = e_r i} := Classical.choice (he_b i)
  let e_tot : Fin r × Fin b ≃ G ⧸ S₀ :=
    (Equiv.sigmaEquivProd (Fin r) (Fin b)).symm.trans
      ((Equiv.sigmaCongr e_r (fun i => e_b i)).trans (Equiv.sigmaFiberEquiv π))
  let β : Fin r × Fin b ≃ Fin t := e_tot.trans e_orb
  refine ⟨β, hrb_eq, ?_⟩
  intro g hg i j₁ j₂
  let gG : G := ⟨g, hg⟩
  have hcalc : ∀ j : Fin b, (Equiv.permCongr β.symm g (i, j)).1 = e_r.symm (gG • e_r i) := by
    intro j
    change (β.symm (g (β (i, j)))).1 = e_r.symm (gG • e_r i)
    have h1 : g (β (i, j)) = e_orb (gG • (e_b i j).1) := (he_orb_smul gG (e_b i j).1).symm
    rw [h1]
    change (e_tot.symm (e_orb.symm (e_orb (gG • (e_b i j).1)))).1 = _
    rw [e_orb.symm_apply_apply]
    change e_r.symm (π (gG • (e_b i j).1)) = _
    rw [hπ_smul, (e_b i j).2]
  rw [hcalc j₁, hcalc j₂]

/-- Minimal nontrivial normal subgroup of a nontrivial finite solvable group is an elementary
abelian `q`-group. -/
lemma exists_min_normal_elem_abelian {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ (A : Subgroup G) (q k : ℕ),
      A.Normal ∧ A ≠ ⊥ ∧ q.Prime ∧ 1 ≤ k ∧ Nat.card A = q ^ k ∧
      IsMulCommutative A ∧ (∀ a : A, a ^ q = 1) ∧
      (∀ B : Subgroup G, B.Normal → B ≤ A → B = ⊥ ∨ B = A) := by
  classical
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  let S : Set (Subgroup G) := {A : Subgroup G | A.Normal ∧ A ≠ ⊥}
  have hS_ne : S.Nonempty := ⟨⊤, inferInstance, top_ne_bot⟩
  obtain ⟨A, hA_mem, hA_min⟩ :=
    Finset.exists_min_image S.toFinset (fun B : Subgroup G => Nat.card B)
      (Set.toFinset_nonempty.mpr hS_ne)
  obtain ⟨hAnorm, hAne⟩ : A.Normal ∧ A ≠ ⊥ := (Set.mem_toFinset (s := S)).mp hA_mem
  have hAmin : ∀ B : Subgroup G, B.Normal → B ≤ A → B = ⊥ ∨ B = A := by
    intro B hBn hBA
    by_cases hBbot : B = ⊥
    · exact Or.inl hBbot
    · right
      have hBS : B ∈ S.toFinset := (Set.mem_toFinset (s := S)).mpr ⟨hBn, hBbot⟩
      exact Subgroup.eq_of_le_of_card_ge hBA (hA_min B hBS)
  obtain ⟨x_nt, hx_ntA, hx_nt1⟩ : ∃ x ∈ A, x ≠ (1 : G) := by
    by_contra! hall
    exact hAne (eq_bot_iff.mpr fun y hy => Subgroup.mem_bot.mpr (hall y hy))
  letI : Nontrivial A := ⟨⟨⟨x_nt, hx_ntA⟩, 1, fun h => hx_nt1 (congrArg Subtype.val h)⟩⟩
  have hcomm_lt : commutator A < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial A
  let C_G : Subgroup G := (commutator A).map A.subtype
  have hCG_le : C_G ≤ A := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hCG_norm : C_G.Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    let φ : MulAut A := @MulAut.conjNormal G _ A hAnorm g
    have hmap_le : (commutator A).map φ.toMonoidHom ≤ commutator A := by
      rw [Subgroup.map_le_iff_le_comap]
      change Bracket.bracket (⊤ : Subgroup A) ⊤ ≤ _
      rw [Subgroup.commutator_def, Subgroup.closure_le]
      rintro _ ⟨a, -, b, -, rfl⟩
      change φ (a * b * a⁻¹ * b⁻¹) ∈ commutator A
      have hcomm_φ : φ (a * b * a⁻¹ * b⁻¹) = φ a * φ b * (φ a)⁻¹ * (φ b)⁻¹ := by simp
      rw [hcomm_φ]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact ⟨φ y, hmap_le ⟨y, hy, rfl⟩, rfl⟩
  have hCG_ne_A : C_G ≠ A := by
    intro heq
    apply hcomm_lt.ne
    rw [eq_top_iff]
    intro y _
    have hyA : (y : G) ∈ C_G := heq.symm ▸ y.2
    obtain ⟨z, hz, hzy⟩ := hyA
    have hzeq : z = y := Subtype.ext hzy
    exact hzeq ▸ hz
  have hCG_bot : C_G = ⊥ := (hAmin C_G hCG_norm hCG_le).resolve_right hCG_ne_A
  have hcomm_fn : ∀ x y : A, x * y = y * x := by
    intro x y
    have hm : x * y * x⁻¹ * y⁻¹ ∈ commutator A :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    have hmG : (x * y * x⁻¹ * y⁻¹ : A).1 ∈ C_G := ⟨_, hm, rfl⟩
    rw [hCG_bot, Subgroup.mem_bot] at hmG
    have hm1 : x * y * x⁻¹ * y⁻¹ = 1 := Subtype.ext hmG
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hm1]
      _ = y * x := one_mul _
  have hAcomm : IsMulCommutative A := ⟨⟨hcomm_fn⟩⟩
  have hA_gt1 : 1 < Nat.card A := Finite.one_lt_card
  let q := (Nat.card A).minFac
  have hq : q.Prime := Nat.minFac_prime hA_gt1.ne'
  have hq_dvd : q ∣ Nat.card A := Nat.minFac_dvd _
  let Aq : Subgroup G :=
    { carrier := {x : G | ∃ hx : x ∈ A, (⟨x, hx⟩ : A) ^ q = 1}
      one_mem' := ⟨A.one_mem, one_pow q⟩
      mul_mem' := fun {x y} ⟨hx, hxp⟩ ⟨hy, hyp⟩ =>
        ⟨A.mul_mem hx hy, by
          change (⟨x, hx⟩ * ⟨y, hy⟩ : A) ^ q = 1
          have hcomm_xy : Commute (⟨x, hx⟩ : A) ⟨y, hy⟩ := hcomm_fn _ _
          rw [hcomm_xy.mul_pow, hxp, hyp, one_mul]⟩
      inv_mem' := fun {x} ⟨hx, hxp⟩ =>
        ⟨A.inv_mem hx, by
          change (⟨x, hx⟩ : A)⁻¹ ^ q = 1
          rw [inv_pow, hxp, inv_one]⟩ }
  have hAq_le : Aq ≤ A := fun _ ⟨hx, _⟩ => hx
  have hAq_norm : Aq.Normal := by
    refine ⟨fun x ⟨hx, hxp⟩ g => ?_⟩
    let φ : MulAut A := @MulAut.conjNormal G _ A hAnorm g
    refine ⟨hAnorm.conj_mem x hx g, ?_⟩
    change φ ⟨x, hx⟩ ^ q = 1
    rw [← map_pow, hxp, map_one]
  let finA : Fintype A := Fintype.ofFinite A
  have hdvd_finA : q ∣ @Fintype.card A finA := by
    rwa [← @Nat.card_eq_fintype_card A finA]
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨a₀, ha₀_ord⟩ := @exists_prime_orderOf_dvd_card A _ finA q ⟨hq⟩ hdvd_finA
  have hAq_ne_bot : Aq ≠ ⊥ := by
    intro hbot
    have ha₀_mem : a₀.1 ∈ Aq := ⟨a₀.2, by rw [← ha₀_ord]; exact pow_orderOf_eq_one a₀⟩
    rw [hbot, Subgroup.mem_bot] at ha₀_mem
    have ha₀_one : a₀ = 1 := Subtype.ext ha₀_mem
    rw [ha₀_one, orderOf_one] at ha₀_ord
    exact hq.ne_one ha₀_ord.symm
  have hAq_eq : Aq = A := (hAmin Aq hAq_norm hAq_le).resolve_left hAq_ne_bot
  have hexp : ∀ a : A, a ^ q = 1 := by
    intro a
    have hm : a.1 ∈ Aq := hAq_eq.ge a.2
    obtain ⟨_, hp⟩ := hm
    exact hp
  have hpA : IsPGroup q A := fun a => ⟨1, by simpa using hexp a⟩
  obtain ⟨k, hAcard⟩ := hpA.exists_card_eq
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_z : k = 0 := by omega
    rw [hk_z, pow_zero] at hAcard
    omega
  exact ⟨A, q, k, hAnorm, hAne, hq, hk1, hAcard, hAcomm, hexp, hAmin⟩

/-- Solvable extension helper. -/
lemma isSolvable_of_normal_quotient {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [Group.IsSolvable N] [Group.IsSolvable (G ⧸ N)] : Group.IsSolvable G :=
  Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N)
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

lemma isSolvable_prod {A B : Type*} [Group A] [Group B]
    [Group.IsSolvable A] [Group.IsSolvable B] : Group.IsSolvable (A × B) :=
  Group.isSolvable_of_ker_le_range (MonoidHom.inl A B) (MonoidHom.snd A B) (by
    rintro ⟨a, b⟩ hb
    change b = 1 at hb
    subst hb
    exact ⟨a, rfl⟩)

lemma isSolvable_fin_pi {B : Type*} [Group B] [Group.IsSolvable B] :
    ∀ r : ℕ, Group.IsSolvable (Fin r → B)
  | 0 => by
    letI : Subsingleton (Fin 0 → B) := ⟨fun f g => funext fun i => Fin.elim0 i⟩
    infer_instance
  | r + 1 => by
    letI : Group.IsSolvable (Fin r → B) := @isSolvable_fin_pi B _ _ r
    letI : Group.IsSolvable (B × (Fin r → B)) := isSolvable_prod
    let e : (B × (Fin r → B)) ≃* (Fin (r + 1) → B) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_mul' := fun p₁ p₂ => by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i }
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

lemma normal_of_sup_normalizer {G : Type*} [Group G] (H S A : Subgroup G)
    (hsup : S ⊔ A = ⊤)
    (hS : ∀ s ∈ S, ∀ x : G, x ∈ H ↔ s * x * s⁻¹ ∈ H)
    (hA : ∀ a ∈ A, ∀ x : G, x ∈ H ↔ a * x * a⁻¹ ∈ H) :
    H.Normal := by
  let N : Subgroup G :=
    { carrier := {g : G | ∀ x : G, x ∈ H ↔ g * x * g⁻¹ ∈ H}
      one_mem' := fun _ => by simp
      mul_mem' := fun {g₁ g₂} h₁ h₂ x => by
        rw [h₂ x, h₁ (g₂ * x * g₂⁻¹)]
        simp [mul_assoc]
      inv_mem' := fun {g} hg x => by
        let y := g⁻¹ * x * (g⁻¹)⁻¹
        have hgy : g * y * g⁻¹ = x := by dsimp [y]; group
        exact ⟨fun hx => (hg y).mpr (hgy.symm ▸ hx),
          fun hy => hgy ▸ (hg y).mp hy⟩ }
  have htop : N = ⊤ := by
    rw [eq_top_iff, ← hsup]
    exact sup_le (fun s hs => hS s hs) (fun a ha => hA a ha)
  exact ⟨fun x hx g => (htop.ge (Subgroup.mem_top g) x).mp hx⟩

/-- Structure and order bound for a primitive solvable subgroup `G ≤ Perm (Fin t)` (`t ≥ 2`). -/
lemma primitive_solvable_perm_structure {t : ℕ} (ht2 : 1 < t)
    (G : Subgroup (Equiv.Perm (Fin t))) [Group.IsSolvable G]
    (htrans : MulAction.IsPretransitive G (Fin t))
    (hcoatom : IsCoatom (MulAction.stabilizer G (⟨0, by omega⟩ : Fin t))) :
    let x₀ : Fin t := ⟨0, by omega⟩
    let S₀ : Subgroup G := MulAction.stabilizer G x₀
    Nat.card G ≤ 32 ^ (t - 1) ∧
    ∃ (A : Subgroup G) (q k : ℕ) (hAnorm : A.Normal),
      q.Prime ∧ 1 ≤ k ∧ t = q ^ k ∧ Nat.card A = q ^ k ∧
      IsMulCommutative A ∧ (∀ a : A, a ^ q = 1) ∧
      S₀ ⊔ A = ⊤ ∧ Function.Bijective (fun a : A => a.1.1 x₀) ∧
      Function.Injective ((@MulAut.conjNormal G _ A hAnorm).comp S₀.subtype) := by
  classical
  let x₀ : Fin t := ⟨0, by omega⟩
  let S₀ : Subgroup G := MulAction.stabilizer G x₀
  have hS₀_idx : S₀.index = t := by
    rw [Subgroup.index_eq_card]
    exact (Nat.card_congr (orbitQuotientEquiv x₀ G htrans)).trans (Nat.card_fin t)
  have hG_gt1 : 1 < Nat.card G := by
    have hmul := Subgroup.index_mul_card S₀
    rw [hS₀_idx] at hmul
    have hSpos : 1 ≤ Nat.card S₀ := Nat.card_pos
    nlinarith
  letI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hG_gt1
  obtain ⟨A, q, k, hAnorm, hAne, hq, hk1, hAcard, hAcomm, hexp, hAmin⟩ :=
    exists_min_normal_elem_abelian (G := G)
  letI : A.Normal := hAnorm
  have hA_not_le : ¬ (A ≤ S₀) := by
    intro hle
    obtain ⟨a, haA, ha1⟩ : ∃ a ∈ A, a ≠ (1 : G) := by
      by_contra! hall
      exact hAne (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
    have hne_perm : (a : Equiv.Perm (Fin t)) ≠ 1 := Subtype.coe_ne_coe.mpr ha1
    obtain ⟨y, hy⟩ : ∃ y : Fin t, a.1 y ≠ y := by
      by_contra! hfix
      exact hne_perm (Equiv.ext hfix)
    obtain ⟨g, rfl⟩ := htrans.exists_smul_eq x₀ y
    have hconj_A : g⁻¹ * a * g ∈ A := by simpa using hAnorm.conj_mem a haA g⁻¹
    have hconj_mem : g⁻¹ * a * g ∈ S₀ := hle hconj_A
    have hfix0 : (g⁻¹ * a * g : G).1 x₀ = x₀ := hconj_mem
    have hgy : a.1 (g.1 x₀) = g.1 x₀ := by
      have h1 := congrArg g.1 hfix0
      simpa [Equiv.Perm.mul_apply] using h1
    exact hy hgy
  have hlt_sup : S₀ < S₀ ⊔ A :=
    lt_of_le_of_ne le_sup_left fun heq => hA_not_le (le_sup_right.trans heq.symm.le)
  have hsup_top : S₀ ⊔ A = ⊤ := hcoatom.2 _ hlt_sup
  have hAS_norm : (A ⊓ S₀).Normal :=
    normal_of_sup_normalizer (A ⊓ S₀) S₀ A hsup_top
      (fun s hs x => ⟨fun ⟨hxA, hxS⟩ => ⟨hAnorm.conj_mem x hxA s,
          S₀.mul_mem (S₀.mul_mem hs hxS) (S₀.inv_mem hs)⟩,
        fun ⟨hxA, hxS⟩ => by
          have h1 := hAnorm.conj_mem _ hxA s⁻¹
          have h2 := S₀.mul_mem (S₀.mul_mem (S₀.inv_mem hs) hxS) hs
          simpa [mul_assoc] using And.intro h1 h2⟩)
      (fun a ha x => by
        have hcomm_ax : ∀ hxA : x ∈ A, a * x * a⁻¹ = x := fun hxA => by
          have hc : (⟨a, ha⟩ : A) * ⟨x, hxA⟩ = ⟨x, hxA⟩ * ⟨a, ha⟩ :=
            hAcomm.is_comm.comm _ _
          have hcG : a * x = x * a := congrArg Subtype.val hc
          calc a * x * a⁻¹ = x * a * a⁻¹ := by rw [hcG]
            _ = x := by group
        exact ⟨fun ⟨hxA, hxS⟩ => by rw [hcomm_ax hxA]; exact ⟨hxA, hxS⟩,
          fun ⟨hxA, hxS⟩ => by
            have hxA' : x ∈ A := by
              have h := hAnorm.conj_mem _ hxA a⁻¹
              simpa [mul_assoc] using h
            rw [hcomm_ax hxA'] at hxS
            exact ⟨hxA', hxS⟩⟩)
  have hAS_ne_A : A ⊓ S₀ ≠ A := fun heq => hA_not_le (heq ▸ inf_le_right)
  have hAS_bot : A ⊓ S₀ = ⊥ := (hAmin (A ⊓ S₀) hAS_norm inf_le_left).resolve_right hAS_ne_A
  let AS_sub : Subgroup G :=
    { carrier := {g : G | ∃ a ∈ A, a⁻¹ * g ∈ S₀}
      one_mem' := ⟨1, A.one_mem, by simp⟩
      mul_mem' := fun {g₁ g₂} ⟨a₁, ha₁, hs₁⟩ ⟨a₂, ha₂, hs₂⟩ => by
        let s₁ := a₁⁻¹ * g₁
        refine ⟨a₁ * (s₁ * a₂ * s₁⁻¹),
          A.mul_mem ha₁ (hAnorm.conj_mem a₂ ha₂ s₁), ?_⟩
        have hg₁ : g₁ = a₁ * s₁ := by dsimp [s₁]; group
        have heq : (a₁ * (s₁ * a₂ * s₁⁻¹))⁻¹ * (g₁ * g₂) = s₁ * (a₂⁻¹ * g₂) := by
          rw [hg₁]; group
        rw [heq]
        exact S₀.mul_mem hs₁ hs₂
      inv_mem' := fun {g} ⟨a, ha, hs⟩ => by
        let s := a⁻¹ * g
        have hg : g = a * s := by dsimp [s]; group
        refine ⟨s⁻¹ * a⁻¹ * s, hAnorm.conj_mem a⁻¹ (A.inv_mem ha) s⁻¹, ?_⟩
        have heq : (s⁻¹ * a⁻¹ * s)⁻¹ * g⁻¹ = s⁻¹ := by rw [hg]; group
        rw [heq]
        exact S₀.inv_mem hs }
  have hAS_sub_top : AS_sub = ⊤ := by
    rw [eq_top_iff, ← hsup_top]
    refine sup_le ?_ ?_
    · intro s hs
      exact ⟨1, A.one_mem, by simpa using hs⟩
    · intro a ha
      exact ⟨a, ha, by simp⟩
  let q_map : A → G ⧸ S₀ := fun a => QuotientGroup.mk a.1
  have hq_bij : Function.Bijective q_map := by
    constructor
    · intro a₁ a₂ heq
      have hm : a₁.1⁻¹ * a₂.1 ∈ S₀ := QuotientGroup.eq.mp heq
      have hmAS : a₁.1⁻¹ * a₂.1 ∈ A ⊓ S₀ := ⟨A.mul_mem (A.inv_mem a₁.2) a₂.2, hm⟩
      rw [hAS_bot, Subgroup.mem_bot] at hmAS
      exact Subtype.ext (inv_mul_eq_one.mp hmAS)
    · intro q_cos
      refine Quotient.inductionOn' q_cos fun g => ?_
      obtain ⟨a, ha, hs⟩ := hAS_sub_top.ge (Subgroup.mem_top g)
      exact ⟨⟨a, ha⟩, QuotientGroup.eq.mpr hs⟩
  have ht_eq_A : t = Nat.card A := by
    calc t = S₀.index := hS₀_idx.symm
      _ = Nat.card (G ⧸ S₀) := Subgroup.index_eq_card S₀
      _ = Nat.card A := (Nat.card_congr (Equiv.ofBijective q_map hq_bij)).symm
  have ht_qk : t = q ^ k := ht_eq_A.trans hAcard
  have hev_bij : Function.Bijective (fun a : A => a.1.1 x₀) :=
    (orbitQuotientEquiv x₀ G htrans).bijective.comp hq_bij
  let φ_conj : S₀ →* MulAut A := (@MulAut.conjNormal G _ A hAnorm).comp S₀.subtype
  have hφ_act : ∀ (s : S₀) (a : A), s.1.1 (a.1.1 x₀) = (φ_conj s a).1.1 x₀ := by
    intro s a
    have hs0 : s.1.1 x₀ = x₀ := s.2
    have hs0_inv : s.1.1.symm x₀ = x₀ := s.1.1.symm_apply_eq.mpr hs0.symm
    change s.1.1 (a.1.1 x₀) = (s.1.1 * a.1.1 * s.1.1⁻¹) x₀
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hs0_inv]
  have hφ_inj : Function.Injective φ_conj := by
    intro s₁ s₂ h
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro y
    obtain ⟨a, rfl⟩ := hev_bij.2 y
    rw [hφ_act s₁ a, hφ_act s₂ a, h]
  have hS₀_le : Nat.card S₀ ≤ q ^ (k ^ 2) :=
    (Nat.card_le_card_of_injective φ_conj hφ_inj).trans
      (card_mulAut_prime_pow_le hq hAcard)
  have hG_bound : Nat.card G ≤ 32 ^ (t - 1) := by
    calc Nat.card G
        = S₀.index * Nat.card S₀ := (Subgroup.index_mul_card S₀).symm
      _ = t * Nat.card S₀ := by rw [hS₀_idx]
      _ = q ^ k * Nat.card S₀ := congrArg (· * Nat.card S₀) ht_qk
      _ ≤ q ^ k * q ^ (k ^ 2) := Nat.mul_le_mul_left _ hS₀_le
      _ = q ^ (k + k ^ 2) := (pow_add q k (k ^ 2)).symm
      _ ≤ 32 ^ (q ^ k - 1) := prime_pow_quad_le_32_pow hq.two_le k hk1
      _ = 32 ^ (t - 1) := by rw [ht_qk]
  exact ⟨hG_bound, A, q, k, hAnorm, hq, hk1, ht_qk, hAcard, hAcomm, hexp,
    hsup_top, hev_bij, hφ_inj⟩

/-- Order bound for an imprimitive transitive solvable subgroup `G ≤ Perm (Fin t)`. -/
lemma imprimitive_solvable_perm_bound {t : ℕ} (ht2 : 1 < t)
    (ih : ∀ m < t, 1 ≤ m → ∀ H : Subgroup (Equiv.Perm (Fin m)),
      Group.IsSolvable H → Nat.card H ≤ 32 ^ (m - 1))
    (G : Subgroup (Equiv.Perm (Fin t))) [Group.IsSolvable G]
    (htrans : MulAction.IsPretransitive G (Fin t))
    (hnot_coatom : ¬ IsCoatom (MulAction.stabilizer G (⟨0, by omega⟩ : Fin t))) :
    Nat.card G ≤ 32 ^ (t - 1) := by
  classical
  let x₀ : Fin t := ⟨0, by omega⟩
  let S₀ : Subgroup G := MulAction.stabilizer G x₀
  have hS₀_idx : S₀.index = t := by
    rw [Subgroup.index_eq_card]
    exact (Nat.card_congr (orbitQuotientEquiv x₀ G htrans)).trans (Nat.card_fin t)
  have hS₀_ne_top : S₀ ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hS₀_idx
    omega
  have hnc := hnot_coatom
  rw [IsCoatom] at hnc
  push Not at hnc
  obtain ⟨K, hSK_lt, hK_ne_top⟩ := hnc hS₀_ne_top
  let r := K.index
  let b := S₀.relIndex K
  obtain ⟨β, hrb, hG_wr⟩ := blockEquivOfIntermediate ht2 G htrans S₀ K rfl hSK_lt.le
  change r * b = t at hrb
  have hr_gt1 : 1 < r := K.one_lt_index_of_ne_top hK_ne_top
  have hb_gt1 : 1 < b := by
    by_contra hb_le1
    have hb1 : b = 1 := by
      have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hrb; omega
      omega
    exact hSK_lt.not_ge (Subgroup.relIndex_eq_one.mp hb1)
  have hr_lt_t : r < t := by rw [← hrb]; nlinarith
  have hb_lt_t : b < t := by rw [← hrb]; nlinarith
  have hb1 : 1 ≤ b := by omega
  let ι_wr : G →* permWreathSub r b :=
    { toFun := fun g => ⟨permCongrMulEquiv β.symm g.1, hG_wr g.1 g.2⟩
      map_one' := Subtype.ext (map_one (permCongrMulEquiv β.symm))
      map_mul' := fun g₁ g₂ => Subtype.ext (map_mul (permCongrMulEquiv β.symm) g₁.1 g₂.1) }
  have hι_inj : Function.Injective ι_wr := fun g₁ g₂ h =>
    Subtype.ext ((permCongrMulEquiv β.symm).injective (congrArg Subtype.val h))
  let G' : Subgroup (permWreathSub r b) := ι_wr.range
  have hG'_card : Nat.card G = Nat.card G' :=
    Nat.card_congr (MonoidHom.ofInjective hι_inj).toEquiv
  letI : Group.IsSolvable G' :=
    Group.isSolvable_of_surjective (f := ι_wr.rangeRestrict) ι_wr.rangeRestrict_surjective
  let top_hom : G' →* Equiv.Perm (Fin r) := (permWreathTop hb1).comp G'.subtype
  let G_top : Subgroup (Equiv.Perm (Fin r)) := top_hom.range
  have hGtop_sol : Group.IsSolvable G_top :=
    Group.isSolvable_of_surjective (f := top_hom.rangeRestrict) top_hom.rangeRestrict_surjective
  have hGtop_le : Nat.card G_top ≤ 32 ^ (r - 1) :=
    ih r hr_lt_t (by omega) G_top hGtop_sol
  let ker_to_pi : top_hom.ker →* (Fin r → Equiv.Perm (Fin b)) :=
    (permWreathKerEquiv hb1).toMonoidHom.comp
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
  have hker_inj : Function.Injective ker_to_pi := by
    intro x y h
    have h0 : (⟨x.1.1, x.2⟩ : (permWreathTop hb1).ker) = ⟨y.1.1, y.2⟩ :=
      (permWreathKerEquiv hb1).injective h
    exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : (permWreathTop hb1).ker → _) h0))
  let H_coord (i : Fin r) : Subgroup (Equiv.Perm (Fin b)) :=
    ((Pi.evalMonoidHom (fun _ : Fin r => Equiv.Perm (Fin b)) i).comp ker_to_pi).range
  have hHcoord_le : ∀ i : Fin r, Nat.card (H_coord i) ≤ 32 ^ (b - 1) := by
    intro i
    let fi := (Pi.evalMonoidHom (fun _ : Fin r => Equiv.Perm (Fin b)) i).comp ker_to_pi
    have hsol_i : Group.IsSolvable (H_coord i) :=
      Group.isSolvable_of_surjective (f := fi.rangeRestrict) fi.rangeRestrict_surjective
    exact ih b hb_lt_t hb1 (H_coord i) hsol_i
  let into_coords : top_hom.ker → ∀ i : Fin r, H_coord i :=
    fun x i => ⟨ker_to_pi x i, ⟨x, rfl⟩⟩
  have hinto_inj : Function.Injective into_coords := fun x y h =>
    hker_inj (funext fun i => congrArg Subtype.val (congrFun h i))
  have hker_le : Nat.card top_hom.ker ≤ 32 ^ (r * b - r) := by
    calc Nat.card top_hom.ker
        ≤ Nat.card (∀ i : Fin r, H_coord i) :=
          Nat.card_le_card_of_injective into_coords hinto_inj
      _ = ∏ i : Fin r, Nat.card (H_coord i) := Nat.card_pi
      _ ≤ ∏ _i : Fin r, 32 ^ (b - 1) := Finset.prod_le_prod' fun i _ => hHcoord_le i
      _ = (32 ^ (b - 1)) ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = 32 ^ ((b - 1) * r) := (pow_mul 32 (b - 1) r).symm
      _ = 32 ^ (r * b - r) := by
          congr 1
          calc (b - 1) * r = b * r - r := Nat.sub_one_mul b r
            _ = r * b - r := by rw [mul_comm]
  have hG'_mul : Nat.card G' = Nat.card G_top * Nat.card top_hom.ker := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup top_hom.ker
    rwa [Nat.card_congr (QuotientGroup.quotientKerEquivRange top_hom).toEquiv] at hm
  calc Nat.card G = Nat.card G' := hG'_card
    _ = Nat.card G_top * Nat.card top_hom.ker := hG'_mul
    _ ≤ 32 ^ (r - 1) * 32 ^ (r * b - r) := Nat.mul_le_mul hGtop_le hker_le
    _ = 32 ^ ((r - 1) + (r * b - r)) := (pow_add 32 _ _).symm
    _ = 32 ^ (t - 1) := by
        congr 1
        have hr_le_rb : r ≤ r * b := Nat.le_mul_of_pos_right r (by omega)
        omega

/-- Order bound for an intransitive solvable subgroup `G ≤ Perm (Fin t)`. -/
lemma intransitive_solvable_perm_bound {t : ℕ} (ht2 : 1 < t)
    (ih : ∀ m < t, 1 ≤ m → ∀ H : Subgroup (Equiv.Perm (Fin m)),
      Group.IsSolvable H → Nat.card H ≤ 32 ^ (m - 1))
    (G : Subgroup (Equiv.Perm (Fin t))) [Group.IsSolvable G]
    (hnot_trans : ¬ MulAction.IsPretransitive G (Fin t)) :
    Nat.card G ≤ 32 ^ (t - 1) := by
  classical
  let x₀ : Fin t := ⟨0, by omega⟩
  let O : Finset (Fin t) := (MulAction.orbit G x₀).toFinset
  have hx₀_O : x₀ ∈ O := Set.mem_toFinset.mpr (MulAction.mem_orbit_self x₀)
  have hk_pos : 1 ≤ O.card := Finset.card_pos.mpr ⟨x₀, hx₀_O⟩
  have hk_lt : O.card < t := by
    by_contra hge
    have heq_card : O.card = Fintype.card (Fin t) := by
      rw [Fintype.card_fin]
      have hle := O.card_le_univ
      rw [Fintype.card_fin] at hle
      omega
    have hO_univ : O = Finset.univ := Finset.eq_univ_of_card O heq_card
    apply hnot_trans
    refine ⟨fun x y => ?_⟩
    have hxO : x ∈ O := hO_univ.symm ▸ Finset.mem_univ x
    have hyO : y ∈ O := hO_univ.symm ▸ Finset.mem_univ y
    obtain ⟨gx, rfl⟩ := Set.mem_toFinset.mp hxO
    obtain ⟨gy, rfl⟩ := Set.mem_toFinset.mp hyO
    exact ⟨gy * gx⁻¹, by simp [mul_smul]⟩
  have hG_stab : G ≤ permSetStab O := by
    intro g hg x
    constructor
    · intro hx
      obtain ⟨h, rfl⟩ := Set.mem_toFinset.mp hx
      exact Set.mem_toFinset.mpr ⟨⟨g, hg⟩ * h, rfl⟩
    · intro hgx
      obtain ⟨h, hh⟩ := Set.mem_toFinset.mp hgx
      refine Set.mem_toFinset.mpr ⟨⟨g, hg⟩⁻¹ * h, ?_⟩
      change g⁻¹ (h.1 x₀) = x
      change h.1 x₀ = g x at hh
      rw [hh]
      exact g.symm_apply_apply x
  let k := O.card
  let e₁ : ↥O ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe O)
  let e₂ : ↥Oᶜ ≃ Fin (t - k) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])
  let iso_prod : permSetStab O ≃* Equiv.Perm (Fin k) × Equiv.Perm (Fin (t - k)) :=
    (permSetStabEquiv O).trans ((permCongrMulEquiv e₁).prodCongr (permCongrMulEquiv e₂))
  let φ : G →* Equiv.Perm (Fin k) × Equiv.Perm (Fin (t - k)) :=
    iso_prod.toMonoidHom.comp (Subgroup.inclusion hG_stab)
  have hφ_inj : Function.Injective φ :=
    iso_prod.injective.comp (Subgroup.inclusion_injective hG_stab)
  let φ₁ := (MonoidHom.fst (Equiv.Perm (Fin k)) (Equiv.Perm (Fin (t - k)))).comp φ
  let φ₂ := (MonoidHom.snd (Equiv.Perm (Fin k)) (Equiv.Perm (Fin (t - k)))).comp φ
  let G₁ := φ₁.range
  let G₂ := φ₂.range
  have hG₁_sol : Group.IsSolvable G₁ :=
    Group.isSolvable_of_surjective (f := φ₁.rangeRestrict) φ₁.rangeRestrict_surjective
  have hG₂_sol : Group.IsSolvable G₂ :=
    Group.isSolvable_of_surjective (f := φ₂.rangeRestrict) φ₂.rangeRestrict_surjective
  have hG₁_le : Nat.card G₁ ≤ 32 ^ (k - 1) := ih k hk_lt hk_pos G₁ hG₁_sol
  have hG₂_le : Nat.card G₂ ≤ 32 ^ (t - k - 1) :=
    ih (t - k) (by omega) (by omega) G₂ hG₂_sol
  let into_12 : G → G₁ × G₂ := fun g => (⟨φ₁ g, ⟨g, rfl⟩⟩, ⟨φ₂ g, ⟨g, rfl⟩⟩)
  have hinto_inj : Function.Injective into_12 := fun g₁ g₂ h =>
    hφ_inj (Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
      (congrArg Subtype.val (congrArg Prod.snd h)))
  calc Nat.card G
      ≤ Nat.card (G₁ × G₂) := Nat.card_le_card_of_injective into_12 hinto_inj
    _ = Nat.card G₁ * Nat.card G₂ := Nat.card_prod G₁ G₂
    _ ≤ 32 ^ (k - 1) * 32 ^ (t - k - 1) := Nat.mul_le_mul hG₁_le hG₂_le
    _ = 32 ^ ((k - 1) + (t - k - 1)) := (pow_add 32 _ _).symm
    _ ≤ 32 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Theorem 2A (Dixon): Every solvable subgroup of `Equiv.Perm (Fin t)` (`t ≥ 1`) has cardinality
at most `32 ^ (t - 1)`. -/
theorem solvable_perm_card_le :
    ∀ (t : ℕ), 1 ≤ t → ∀ (G : Subgroup (Equiv.Perm (Fin t))),
      Group.IsSolvable G → Nat.card G ≤ 32 ^ (t - 1) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht G hGsol
    classical
    letI : Group.IsSolvable G := hGsol
    rcases eq_or_lt_of_le ht with rfl | ht2
    · letI : Subsingleton (Equiv.Perm (Fin 1)) := inferInstance
      letI : Subsingleton G := Subtype.val_injective.subsingleton
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    · by_cases htrans : MulAction.IsPretransitive G (Fin t)
      · by_cases hcoatom : IsCoatom (MulAction.stabilizer G (⟨0, by omega⟩ : Fin t))
        · exact (primitive_solvable_perm_structure ht2 G htrans hcoatom).1
        · exact imprimitive_solvable_perm_bound ht2 ih G htrans hcoatom
      · exact intransitive_solvable_perm_bound ht2 ih G htrans

/-- Maximal solvable subgroup of a group `α`. -/
def IsMaxSolvable {α : Type*} [Group α] (G : Subgroup α) : Prop :=
  Group.IsSolvable G ∧ ∀ H : Subgroup α, Group.IsSolvable H → G ≤ H → H = G

lemma exists_le_maxSolvable {α : Type*} [Group α] [Finite α] (G : Subgroup α)
    (hsol : Group.IsSolvable G) :
    ∃ M : Subgroup α, G ≤ M ∧ IsMaxSolvable M := by
  classical
  let _ : Finite (Subgroup α) :=
    Finite.of_injective (fun H : Subgroup α => (H : Set α)) SetLike.coe_injective
  let _ : Fintype (Subgroup α) := Fintype.ofFinite _
  let S : Set (Subgroup α) := {H : Subgroup α | Group.IsSolvable H ∧ G ≤ H}
  have hS_ne : S.Nonempty := ⟨G, hsol, le_rfl⟩
  obtain ⟨M, hM_mem, hM_max⟩ :=
    Finset.exists_max_image S.toFinset (fun H : Subgroup α => Nat.card H)
      ((Set.toFinset_nonempty).mpr hS_ne)
  obtain ⟨hM_sol, hGM⟩ := (Set.mem_toFinset (s := S)).mp hM_mem
  refine ⟨M, hGM, hM_sol, fun H hH_sol hMH => ?_⟩
  have hHS : H ∈ S.toFinset := (Set.mem_toFinset (s := S)).mpr ⟨hH_sol, hGM.trans hMH⟩
  exact (Subgroup.eq_of_le_of_card_ge hMH (hM_max H hHS)).symm

/-- Local permutation on block `i : Fin r` induced by `σ ∈ permWreathSub r b`. -/
def permWreathLocalPerm {r b : ℕ} (hb : 1 ≤ b) (σ : permWreathSub r b) (i : Fin r) :
    Equiv.Perm (Fin b) where
  toFun j := (σ.1 (i, j)).2
  invFun j := (σ.1⁻¹ (permWreathTop hb σ i, j)).2
  left_inv j := by
    have htop : (σ.1 (i, j)).1 = permWreathTop hb σ i := σ.2 i j ⟨0, hb⟩
    have hp : σ.1 (i, j) = (permWreathTop hb σ i, (σ.1 (i, j)).2) := Prod.ext htop rfl
    exact congrArg Prod.snd (hp ▸ σ.1.symm_apply_apply (i, j))
  right_inv j := by
    let i' := permWreathTop hb σ i
    have hinv_mem := (permWreathSub r b).inv_mem σ.2
    have htop : (σ.1⁻¹ (i', j)).1 = i :=
      (hinv_mem i' j ⟨0, hb⟩).trans ((permWreathTop hb σ).symm_apply_apply i)
    have hp : σ.1⁻¹ (i', j) = (i, (σ.1⁻¹ (i', j)).2) := Prod.ext htop rfl
    exact congrArg Prod.snd (hp ▸ σ.1.apply_symm_apply (i', j))

lemma permWreathLocalPerm_one {r b : ℕ} (hb : 1 ≤ b) (i : Fin r) :
    permWreathLocalPerm hb (1 : permWreathSub r b) i = 1 := rfl

lemma permWreathLocalPerm_mul {r b : ℕ} (hb : 1 ≤ b) (σ τ : permWreathSub r b) (i : Fin r) :
    permWreathLocalPerm hb (σ * τ) i =
      permWreathLocalPerm hb σ (permWreathTop hb τ i) * permWreathLocalPerm hb τ i := by
  apply Equiv.ext
  intro j
  have htop : (τ.1 (i, j)).1 = permWreathTop hb τ i := τ.2 i j ⟨0, hb⟩
  have hp : τ.1 (i, j) = (permWreathTop hb τ i, permWreathLocalPerm hb τ i j) :=
    Prod.ext htop rfl
  change (σ.1 (τ.1 (i, j))).2 = (σ.1 (permWreathTop hb τ i, permWreathLocalPerm hb τ i j)).2
  rw [hp]

lemma permWreathLocalPerm_inv {r b : ℕ} (hb : 1 ≤ b) (σ : permWreathSub r b) (i : Fin r) :
    permWreathLocalPerm hb σ⁻¹ i =
      (permWreathLocalPerm hb σ ((permWreathTop hb σ)⁻¹ i))⁻¹ := by
  apply mul_left_cancel (a := permWreathLocalPerm hb σ ((permWreathTop hb σ)⁻¹ i))
  rw [mul_inv_cancel, ← map_inv (permWreathTop hb) σ, ← permWreathLocalPerm_mul hb σ σ⁻¹ i,
    mul_inv_cancel, permWreathLocalPerm_one]

/-- Wreath subgroup `B₀^r ⋊ M_top ≤ permWreathSub r b`. -/
def permWreathProd {r b : ℕ} (hb : 1 ≤ b)
    (M_top : Subgroup (Equiv.Perm (Fin r))) (B₀ : Subgroup (Equiv.Perm (Fin b))) :
    Subgroup (permWreathSub r b) where
  carrier := {σ | permWreathTop hb σ ∈ M_top ∧ ∀ i : Fin r, permWreathLocalPerm hb σ i ∈ B₀}
  one_mem' := ⟨by rw [map_one]; exact M_top.one_mem, fun _ => B₀.one_mem⟩
  mul_mem' {σ τ} hσ hτ := ⟨by rw [map_mul]; exact M_top.mul_mem hσ.1 hτ.1,
    fun i => by rw [permWreathLocalPerm_mul]; exact B₀.mul_mem (hσ.2 _) (hτ.2 i)⟩
  inv_mem' {σ} hσ := ⟨by rw [map_inv]; exact M_top.inv_mem hσ.1,
    fun i => by rw [permWreathLocalPerm_inv]; exact B₀.inv_mem (hσ.2 _)⟩

lemma isSolvable_permWreathProd {r b : ℕ} (hb : 1 ≤ b)
    (M_top : Subgroup (Equiv.Perm (Fin r))) (B₀ : Subgroup (Equiv.Perm (Fin b)))
    (hM : Group.IsSolvable M_top) (hB : Group.IsSolvable B₀) :
    Group.IsSolvable (permWreathProd hb M_top B₀) := by
  let _ : Group.IsSolvable M_top := hM
  let _ : Group.IsSolvable B₀ := hB
  let _ : Group.IsSolvable (Fin r → B₀) := isSolvable_fin_pi r
  let W := permWreathProd hb M_top B₀
  let π_top : W →* M_top :=
    { toFun := fun w => ⟨permWreathTop hb w.1, w.2.1⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1) }
  let ι_ker : π_top.ker →* (Fin r → B₀) :=
    { toFun := fun k i => ⟨permWreathLocalPerm hb k.1.1 i, k.1.2.2 i⟩
      map_one' := rfl
      map_mul' := fun x y => by
        funext i
        apply Subtype.ext
        have hy1 : permWreathTop hb y.1.1 = 1 := congrArg Subtype.val y.2
        change permWreathLocalPerm hb (x.1.1 * y.1.1) i =
          permWreathLocalPerm hb x.1.1 i * permWreathLocalPerm hb y.1.1 i
        rw [permWreathLocalPerm_mul, hy1, Equiv.Perm.one_apply] }
  have hι_inj : Function.Injective ι_ker := by
    intro x y h
    have hx1 : permWreathTop hb x.1.1 = 1 := congrArg Subtype.val x.2
    have hy1 : permWreathTop hb y.1.1 = 1 := congrArg Subtype.val y.2
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i, j⟩
    have hx_fst : (x.1.1.1 (i, j)).1 = i :=
      (x.1.1.2 i j ⟨0, hb⟩).trans (by rw [show (x.1.1.1 (i, ⟨0, hb⟩)).1 = permWreathTop hb x.1.1 i from rfl, hx1]; rfl)
    have hy_fst : (y.1.1.1 (i, j)).1 = i :=
      (y.1.1.2 i j ⟨0, hb⟩).trans (by rw [show (y.1.1.1 (i, ⟨0, hb⟩)).1 = permWreathTop hb y.1.1 i from rfl, hy1]; rfl)
    have hsnd : (x.1.1.1 (i, j)).2 = (y.1.1.1 (i, j)).2 :=
      Equiv.congr_fun (congrArg Subtype.val (congrFun h i)) j
    exact Prod.ext (hx_fst.trans hy_fst.symm) hsnd
  let _ : Group.IsSolvable π_top.ker := by
    let e := MonoidHom.ofInjective hι_inj
    exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  exact Group.isSolvable_of_ker_le_range π_top.ker.subtype π_top.rangeRestrict (by
    intro w hw
    have hw' : w ∈ π_top.ker := by
      change π_top w = 1
      exact congrArg Subtype.val hw
    exact ⟨⟨w, hw'⟩, rfl⟩)

lemma card_sigma_le_mul {α : Type*} {P : α → Type*} [Finite α] [∀ a, Finite (P a)]
    (B : ℕ) (hB : ∀ a : α, Nat.card (P a) ≤ B) :
    Nat.card (Σ a : α, P a) ≤ Nat.card α * B := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : ∀ a, Fintype (P a) := fun _ => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc ∑ a : α, Fintype.card (P a)
      ≤ ∑ _a : α, B := Finset.sum_le_sum fun a _ => by
        rw [← Nat.card_eq_fintype_card]; exact hB a
    _ = Fintype.card α * B := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Case 1 of Theorem 2B: Intransitive `IsMaxSolvable` subgroups of `Perm (Fin t)`. -/
lemma maxSolvable_intrans_count {t : ℕ} (ht2 : 1 < t)
    (ih : ∀ m < t, 1 ≤ m →
      Nat.card {H : Subgroup (Equiv.Perm (Fin m)) // IsMaxSolvable H} ≤ 2 ^ (100 * (m ^ 2 - 1))) :
    Nat.card {G : Subgroup (Equiv.Perm (Fin t)) //
      IsMaxSolvable G ∧ ¬ MulAction.IsPretransitive G (Fin t)} ≤
        2 ^ (100 * (t ^ 2 - 1) - 2) := by
  classical
  let _ : Finite (Subgroup (Equiv.Perm (Fin t))) :=
    Finite.of_injective (fun H : Subgroup (Equiv.Perm (Fin t)) => (H : Set (Equiv.Perm (Fin t)))) SetLike.coe_injective
  let x₀ : Fin t := ⟨0, by omega⟩
  let Dom := {G : Subgroup (Equiv.Perm (Fin t)) //
    IsMaxSolvable G ∧ ¬ MulAction.IsPretransitive G (Fin t)}
  let OrbSub := {O : Finset (Fin t) // 1 ≤ O.card ∧ O.card < t}
  let Code := Σ O : OrbSub,
    {M₁ : Subgroup (Equiv.Perm (Fin O.1.card)) // IsMaxSolvable M₁} ×
    {M₂ : Subgroup (Equiv.Perm (Fin (t - O.1.card))) // IsMaxSolvable M₂}
  let _ : ∀ m, Finite {H : Subgroup (Equiv.Perm (Fin m)) // IsMaxSolvable H} := fun m =>
    Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Finite Code := Finite.instSigma
  have hex_code : ∀ g : Dom, ∃ c : Code,
      let O := c.1.1
      let e₁ : ↥O ≃ Fin O.card := Fintype.equivFinOfCardEq (Fintype.card_coe O)
      let e₂ : ↥Oᶜ ≃ Fin (t - O.card) := Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])
      let iso_prod : permSetStab O ≃* Equiv.Perm (Fin O.card) × Equiv.Perm (Fin (t - O.card)) :=
        (permSetStabEquiv O).trans ((permCongrMulEquiv e₁).prodCongr (permCongrMulEquiv e₂))
      g.1 = ((c.2.1.1.prod c.2.2.1).comap iso_prod.toMonoidHom).map (permSetStab O).subtype := by
    intro g
    let G := g.1
    obtain ⟨hG_max, hnot_trans⟩ := g.2
    let _ : Group.IsSolvable G := hG_max.1
    let O : Finset (Fin t) := (MulAction.orbit G x₀).toFinset
    have hx₀_O : x₀ ∈ O := Set.mem_toFinset.mpr (MulAction.mem_orbit_self x₀)
    have hk_pos : 1 ≤ O.card := Finset.card_pos.mpr ⟨x₀, hx₀_O⟩
    have hk_lt : O.card < t := by
      by_contra hge
      have heq_card : O.card = Fintype.card (Fin t) := by
        rw [Fintype.card_fin]
        have hle := O.card_le_univ; rw [Fintype.card_fin] at hle; omega
      have hO_univ : O = Finset.univ := Finset.eq_univ_of_card O heq_card
      apply hnot_trans
      refine ⟨fun x y => ?_⟩
      obtain ⟨gx, rfl⟩ := Set.mem_toFinset.mp (hO_univ.symm ▸ Finset.mem_univ x)
      obtain ⟨gy, rfl⟩ := Set.mem_toFinset.mp (hO_univ.symm ▸ Finset.mem_univ y)
      exact ⟨gy * gx⁻¹, by simp [mul_smul]⟩
    have hG_stab : G ≤ permSetStab O := by
      intro σ hσ x
      exact ⟨fun hx => by obtain ⟨h, rfl⟩ := Set.mem_toFinset.mp hx; exact Set.mem_toFinset.mpr ⟨⟨σ, hσ⟩ * h, rfl⟩,
        fun hσx => by
          obtain ⟨h, hh⟩ := Set.mem_toFinset.mp hσx
          refine Set.mem_toFinset.mpr ⟨⟨σ, hσ⟩⁻¹ * h, ?_⟩
          change σ⁻¹ (h.1 x₀) = x; change h.1 x₀ = σ x at hh; rw [hh]; exact σ.symm_apply_apply x⟩
    let e₁ : ↥O ≃ Fin O.card := Fintype.equivFinOfCardEq (Fintype.card_coe O)
    let e₂ : ↥Oᶜ ≃ Fin (t - O.card) := Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])
    let iso_prod : permSetStab O ≃* Equiv.Perm (Fin O.card) × Equiv.Perm (Fin (t - O.card)) :=
      (permSetStabEquiv O).trans ((permCongrMulEquiv e₁).prodCongr (permCongrMulEquiv e₂))
    let φ := iso_prod.toMonoidHom.comp (Subgroup.inclusion hG_stab)
    let φ₁ := (MonoidHom.fst _ _).comp φ
    let φ₂ := (MonoidHom.snd _ _).comp φ
    obtain ⟨M₁, hG₁_le, hM₁_max⟩ := exists_le_maxSolvable φ₁.range
      (Group.isSolvable_of_surjective (f := φ₁.rangeRestrict) φ₁.rangeRestrict_surjective)
    obtain ⟨M₂, hG₂_le, hM₂_max⟩ := exists_le_maxSolvable φ₂.range
      (Group.isSolvable_of_surjective (f := φ₂.rangeRestrict) φ₂.rangeRestrict_surjective)
    let H_sub : Subgroup (permSetStab O) := (M₁.prod M₂).comap iso_prod.toMonoidHom
    let H : Subgroup (Equiv.Perm (Fin t)) := H_sub.map (permSetStab O).subtype
    have hH_sol : Group.IsSolvable H := by
      let _ : Group.IsSolvable M₁ := hM₁_max.1
      let _ : Group.IsSolvable M₂ := hM₂_max.1
      let _ : Group.IsSolvable (M₁ × M₂) := isSolvable_prod
      let eqv1 : ↥(M₁.prod M₂) ≃* M₁ × M₂ := Subgroup.prodEquiv M₁ M₂
      let _ : Group.IsSolvable ↥(M₁.prod M₂) :=
        Group.isSolvable_of_surjective (f := eqv1.symm.toMonoidHom) eqv1.symm.surjective
      let f_iso : H_sub →* ↥(M₁.prod M₂) :=
        { toFun := fun x => ⟨iso_prod x.1, x.2⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
      have hf_inj : Function.Injective f_iso := fun a b h =>
        Subtype.ext (iso_prod.injective (congrArg Subtype.val h))
      let e_sub := MonoidHom.ofInjective hf_inj
      let _ : Group.IsSolvable H_sub :=
        Group.isSolvable_of_surjective (f := e_sub.symm.toMonoidHom) e_sub.symm.surjective
      let f_map : H_sub →* H :=
        { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact Group.isSolvable_of_surjective (f := f_map) (fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, rfl⟩)
    have hG_le_H : G ≤ H := by
      intro σ hσ
      refine ⟨⟨σ, hG_stab hσ⟩, ?_, rfl⟩
      exact ⟨hG₁_le ⟨⟨σ, hσ⟩, rfl⟩, hG₂_le ⟨⟨σ, hσ⟩, rfl⟩⟩
    have hHG : H = G := hG_max.2 H hH_sol hG_le_H
    exact ⟨⟨⟨O, hk_pos, hk_lt⟩, (⟨M₁, hM₁_max⟩, ⟨M₂, hM₂_max⟩)⟩, hHG.symm⟩
  choose enc henc using hex_code
  have henc_inj : Function.Injective enc := by
    intro g₁ g₂ h
    apply Subtype.ext
    have h1 := henc g₁
    have h2 := henc g₂
    dsimp only at h1 h2
    rw [h1, h2, h]
  have hfib : ∀ O : OrbSub,
      Nat.card ({M₁ : Subgroup (Equiv.Perm (Fin O.1.card)) // IsMaxSolvable M₁} ×
        {M₂ : Subgroup (Equiv.Perm (Fin (t - O.1.card))) // IsMaxSolvable M₂}) ≤
      2 ^ (100 * (t ^ 2 - 2 * t)) := by
    intro ⟨O, hk1, hkt⟩
    rw [Nat.card_prod]
    have h1 := ih O.card hkt hk1
    have h2 := ih (t - O.card) (by omega) (by omega)
    calc Nat.card _ * Nat.card _
        ≤ 2 ^ (100 * (O.card ^ 2 - 1)) * 2 ^ (100 * ((t - O.card) ^ 2 - 1)) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (100 * (O.card ^ 2 - 1) + 100 * ((t - O.card) ^ 2 - 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (100 * (t ^ 2 - 2 * t)) := by
          apply Nat.pow_le_pow_right (by decide)
          obtain ⟨u, hu⟩ : ∃ u, O.card = u + 1 := ⟨O.card - 1, by omega⟩
          obtain ⟨v, hv⟩ : ∃ v, t - O.card = v + 1 := ⟨t - O.card - 1, by omega⟩
          have ht_uv : t = u + v + 2 := by omega
          rw [hv, hu, ht_uv]
          have h1 : (u + 1) ^ 2 - 1 = u ^ 2 + 2 * u := by
            have : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
            omega
          have h2 : (v + 1) ^ 2 - 1 = v ^ 2 + 2 * v := by
            have : (v + 1) ^ 2 = v ^ 2 + 2 * v + 1 := by ring
            omega
          have h3 : (u + v + 2) ^ 2 - 2 * (u + v + 2) =
              u ^ 2 + v ^ 2 + 2 * u * v + 2 * u + 2 * v := by
            have : (u + v + 2) ^ 2 =
                u ^ 2 + v ^ 2 + 2 * u * v + 2 * u + 2 * v + 2 * (u + v + 2) := by ring
            omega
          rw [h1, h2, h3]
          nlinarith
  have hOrb_card : Nat.card OrbSub ≤ 2 ^ t := by
    calc Nat.card OrbSub ≤ Nat.card (Finset (Fin t)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 2 ^ t := by rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
  calc Nat.card Dom
      ≤ Nat.card Code := Nat.card_le_card_of_injective enc henc_inj
    _ ≤ Nat.card OrbSub * 2 ^ (100 * (t ^ 2 - 2 * t)) :=
        card_sigma_le_mul _ hfib
    _ ≤ 2 ^ t * 2 ^ (100 * (t ^ 2 - 2 * t)) := Nat.mul_le_mul_right _ hOrb_card
    _ = 2 ^ (t + 100 * (t ^ 2 - 2 * t)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (100 * (t ^ 2 - 1) - 2) := by
        apply Nat.pow_le_pow_right (by decide)
        have ht_sq : 4 ≤ t ^ 2 := by nlinarith
        have h2t_sq : 2 * t ≤ t ^ 2 := by nlinarith
        omega

/-- Case 2 of Theorem 2B: Imprimitive transitive `IsMaxSolvable` subgroups of `Perm (Fin t)`. -/
lemma maxSolvable_imprim_count {t : ℕ} (ht2 : 1 < t)
    (ih : ∀ m < t, 1 ≤ m →
      Nat.card {H : Subgroup (Equiv.Perm (Fin m)) // IsMaxSolvable H} ≤ 2 ^ (100 * (m ^ 2 - 1))) :
    Nat.card {G : Subgroup (Equiv.Perm (Fin t)) //
      IsMaxSolvable G ∧ MulAction.IsPretransitive G (Fin t) ∧
      ¬ IsCoatom (MulAction.stabilizer G (⟨0, by omega⟩ : Fin t))} ≤
        2 ^ (100 * (t ^ 2 - 1) - 2) := by
  classical
  let _ : Finite (Subgroup (Equiv.Perm (Fin t))) :=
    Finite.of_injective (fun H : Subgroup (Equiv.Perm (Fin t)) => (H : Set (Equiv.Perm (Fin t)))) SetLike.coe_injective
  let Dom := {G : Subgroup (Equiv.Perm (Fin t)) //
    IsMaxSolvable G ∧ MulAction.IsPretransitive G (Fin t) ∧
    ¬ IsCoatom (MulAction.stabilizer G (⟨0, by omega⟩ : Fin t))}
  by_cases hDom : Nonempty Dom
  · let Factor := {rb : ℕ × ℕ // 1 < rb.1 ∧ 1 < rb.2 ∧ rb.1 * rb.2 = t}
    let _ : Finite Factor := Finite.of_injective
      (fun rb : Factor => (⟨rb.1.1, by have := rb.2.2.2; nlinarith [rb.2.2.1]⟩ : Fin t))
      (fun a b h => by
        have h1 : a.1.1 = b.1.1 := congrArg Fin.val h
        have h2 : a.1.2 = b.1.2 := by
          have ha := a.2.2.2; have hb := b.2.2.2; rw [h1] at ha; nlinarith [b.2.1]
        exact Subtype.ext (Prod.ext h1 h2))
    let _ : ∀ m, Finite {H : Subgroup (Equiv.Perm (Fin m)) // IsMaxSolvable H} := fun m =>
      Finite.of_injective Subtype.val Subtype.val_injective
    let Code := Σ rb : Factor,
      Equiv.Perm (Fin t) ×
      {M_top : Subgroup (Equiv.Perm (Fin rb.1.1)) // IsMaxSolvable M_top} ×
      {B₀ : Subgroup (Equiv.Perm (Fin rb.1.2)) // IsMaxSolvable B₀}
    let _ : Finite Code := Finite.instSigma
    let decode (c : Code) : Subgroup (Equiv.Perm (Fin t)) :=
      let r := c.1.1.1
      let b := c.1.1.2
      let hb1 : 1 ≤ b := by have := c.1.2.2.1; omega
      let e_base : Fin r × Fin b ≃ Fin t :=
        finProdFinEquiv.trans (finCongr c.1.2.2.2)
      let β : Fin r × Fin b ≃ Fin t := e_base.trans c.2.1
      let W := permWreathProd hb1 c.2.2.1.1 c.2.2.2.1
      (W.map (permWreathSub r b).subtype).map (permCongrMulEquiv β).toMonoidHom
    have hex_code : ∀ g : Dom, ∃ c : Code, g.1 = decode c := by
      intro g
      let G := g.1
      obtain ⟨hG_max, htrans, hnot_coatom⟩ := g.2
      let _ : Group.IsSolvable G := hG_max.1
      let x₀ : Fin t := ⟨0, by omega⟩
      let S₀ : Subgroup G := MulAction.stabilizer G x₀
      have hS₀_idx : S₀.index = t := by
        rw [Subgroup.index_eq_card]
        exact (Nat.card_congr (orbitQuotientEquiv x₀ G htrans)).trans (Nat.card_fin t)
      have hS₀_ne_top : S₀ ≠ ⊤ := by intro htop; rw [htop, Subgroup.index_top] at hS₀_idx; omega
      have hnc := hnot_coatom; rw [IsCoatom] at hnc; push Not at hnc
      obtain ⟨K, hSK_lt, hK_ne_top⟩ := hnc hS₀_ne_top
      let r := K.index
      let b := S₀.relIndex K
      obtain ⟨β₀, hrb, hG_wr⟩ := blockEquivOfIntermediate ht2 G htrans S₀ K rfl hSK_lt.le
      change r * b = t at hrb
      have hr_gt1 : 1 < r := K.one_lt_index_of_ne_top hK_ne_top
      have hb_gt1 : 1 < b := by
        by_contra hb_le1
        have hpos : 0 < r * b := by rw [hrb]; omega
        have hb0 : 0 < b := Nat.pos_of_mul_pos_left hpos
        have hb1_eq : S₀.relIndex K = 1 := show b = 1 by omega
        exact hSK_lt.not_ge (Subgroup.relIndex_eq_one.mp hb1_eq)
      have hr1 : 1 ≤ r := by omega
      have hb1 : 1 ≤ b := by omega
      let ι_wr : G →* permWreathSub r b :=
        { toFun := fun x => ⟨permCongrMulEquiv β₀.symm x.1, hG_wr x.1 x.2⟩
          map_one' := Subtype.ext (map_one (permCongrMulEquiv β₀.symm))
          map_mul' := fun x y => Subtype.ext (map_mul (permCongrMulEquiv β₀.symm) x.1 y.1) }
      let G' : Subgroup (permWreathSub r b) := ι_wr.range
      let _ : Group.IsSolvable G' :=
        Group.isSolvable_of_surjective (f := ι_wr.rangeRestrict) ι_wr.rangeRestrict_surjective
      let i₀ : Fin r := ⟨0, hr1⟩
      let j₀ : Fin b := ⟨0, hb1⟩
      -- `G'` acts transitively on `Fin r` via `permWreathTop hb1`
      have htop_surj : ∀ i : Fin r, ∃ g' : G', permWreathTop hb1 g'.1 i₀ = i := by
        intro i
        obtain ⟨g_el, hg_el⟩ := htrans.exists_smul_eq (β₀ (i₀, j₀)) (β₀ (i, j₀))
        refine ⟨⟨ι_wr g_el, ⟨g_el, rfl⟩⟩, ?_⟩
        change (β₀.symm (g_el.1 (β₀ (i₀, j₀)))).1 = i
        rw [show g_el.1 (β₀ (i₀, j₀)) = β₀ (i, j₀) from hg_el, β₀.symm_apply_apply]
      choose g'_rep hg'_rep using htop_surj
      let τ_fn (i : Fin r) : Equiv.Perm (Fin b) := permWreathLocalPerm hb1 (g'_rep i).1 i₀
      let γ : permWreathSub r b := ((permWreathKerEquiv hb1).symm τ_fn).1
      have hγ_top : permWreathTop hb1 γ = 1 := ((permWreathKerEquiv hb1).symm τ_fn).2
      have hγ_loc : ∀ i : Fin r, permWreathLocalPerm hb1 γ i = τ_fn i := fun _ => rfl
      -- Stabilizer of `i₀` in `G'` and its local action on `Fin b`
      let Stab₀ : Subgroup G' :=
        { carrier := {x : G' | permWreathTop hb1 x.1 i₀ = i₀}
          one_mem' := by change permWreathTop hb1 1 i₀ = i₀; rw [map_one]; rfl
          mul_mem' := fun {x y} hx hy => by
            change permWreathTop hb1 (x.1 * y.1) i₀ = i₀
            rw [map_mul, Equiv.Perm.mul_apply, hy, hx]
          inv_mem' := fun {x} hx => by
            change permWreathTop hb1 x.1⁻¹ i₀ = i₀
            rw [map_inv]
            exact (permWreathTop hb1 x.1).symm_apply_eq.mpr hx.symm }
      let eval₀ : Stab₀ →* Equiv.Perm (Fin b) :=
        { toFun := fun s => permWreathLocalPerm hb1 s.1.1 i₀
          map_one' := rfl
          map_mul' := fun x y => by
            change permWreathLocalPerm hb1 (x.1.1 * y.1.1) i₀ = _
            rw [permWreathLocalPerm_mul, y.2] }
      obtain ⟨B₀, hL₀_le, hB₀_max⟩ := exists_le_maxSolvable eval₀.range
        (Group.isSolvable_of_surjective (f := eval₀.rangeRestrict) eval₀.rangeRestrict_surjective)
      let top_hom : G' →* Equiv.Perm (Fin r) := (permWreathTop hb1).comp G'.subtype
      obtain ⟨M_top, hGtop_le, hMtop_max⟩ := exists_le_maxSolvable top_hom.range
        (Group.isSolvable_of_surjective (f := top_hom.rangeRestrict) top_hom.rangeRestrict_surjective)
      -- Every `g' ∈ G'` satisfies `γ⁻¹ * g' * γ ∈ permWreathProd hb1 M_top B₀`
      have hconj_in_W : ∀ g' : G', γ⁻¹ * g'.1 * γ ∈ permWreathProd hb1 M_top B₀ := by
        intro g'
        refine ⟨?_, fun i => ?_⟩
        · rw [map_mul, map_mul, map_inv, hγ_top, inv_one, one_mul, mul_one]
          exact hGtop_le ⟨g', rfl⟩
        · let i' := permWreathTop hb1 g'.1 i
          let u : G' := (g'_rep i')⁻¹ * g' * g'_rep i
          have hu_stab : u ∈ Stab₀ := by
            change permWreathTop hb1 ((g'_rep i').1⁻¹ * g'.1 * (g'_rep i).1) i₀ = i₀
            rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
              hg'_rep i, show permWreathTop hb1 g'.1 i = i' from rfl]
            exact (permWreathTop hb1 (g'_rep i').1).symm_apply_eq.mpr (hg'_rep i').symm
          have hu_loc : eval₀ ⟨u, hu_stab⟩ = permWreathLocalPerm hb1 (γ⁻¹ * g'.1 * γ) i := by
            change permWreathLocalPerm hb1 ((g'_rep i').1⁻¹ * g'.1 * (g'_rep i).1) i₀ = _
            rw [permWreathLocalPerm_mul, permWreathLocalPerm_mul, hg'_rep i,
              permWreathLocalPerm_inv, show permWreathTop hb1 g'.1 i = i' from rfl]
            have hinv_i' : (permWreathTop hb1 (g'_rep i').1)⁻¹ i' = i₀ :=
              (permWreathTop hb1 (g'_rep i').1).symm_apply_eq.mpr (hg'_rep i').symm
            rw [hinv_i']
            rw [permWreathLocalPerm_mul, permWreathLocalPerm_mul, hγ_top, Equiv.Perm.one_apply,
              permWreathLocalPerm_inv, hγ_top, inv_one, Equiv.Perm.one_apply,
              hγ_loc i, hγ_loc i']
          rw [← hu_loc]
          exact hL₀_le ⟨⟨u, hu_stab⟩, rfl⟩
      let e_base : Fin r × Fin b ≃ Fin t := finProdFinEquiv.trans (finCongr hrb)
      let β : Fin r × Fin b ≃ Fin t := γ.1.trans β₀
      let σ_perm : Equiv.Perm (Fin t) := e_base.symm.trans β
      have hβ_eq : e_base.trans σ_perm = β := by ext x; simp [σ_perm]
      let c : Code := ⟨⟨(r, b), hr_gt1, hb_gt1, hrb⟩, (σ_perm, ⟨M_top, hMtop_max⟩, ⟨B₀, hB₀_max⟩)⟩
      refine ⟨c, ?_⟩
      -- Show `decode c` is solvable and `G ≤ decode c`
      let W := permWreathProd hb1 M_top B₀
      have hW_sol : Group.IsSolvable W :=
        isSolvable_permWreathProd hb1 M_top B₀ hMtop_max.1 hB₀_max.1
      let _ : Group.IsSolvable W := hW_sol
      let f_dec : W →* Equiv.Perm (Fin t) :=
        (permCongrMulEquiv (e_base.trans σ_perm)).toMonoidHom.comp
          ((permWreathSub r b).subtype.comp W.subtype)
      have hdec_eq : decode c = f_dec.range := by
        ext x
        dsimp only [decode, c, f_dec]
        simp only [Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          exact ⟨⟨w, hw⟩, rfl⟩
        · rintro ⟨w, rfl⟩
          exact ⟨w.1.1, ⟨w.1, w.2, rfl⟩, rfl⟩
      have hdec_sol : Group.IsSolvable (decode c) := by
        rw [hdec_eq]
        exact Group.isSolvable_of_surjective (f := f_dec.rangeRestrict) f_dec.rangeRestrict_surjective
      have hG_le_dec : G ≤ decode c := by
        intro σ hσ
        dsimp only [decode, c]
        rw [hβ_eq]
        let g' : G' := ⟨ι_wr ⟨σ, hσ⟩, ⟨⟨σ, hσ⟩, rfl⟩⟩
        have hw : γ⁻¹ * g'.1 * γ ∈ W := hconj_in_W g'
        refine ⟨(γ⁻¹ * g'.1 * γ).1, ⟨γ⁻¹ * g'.1 * γ, hw, rfl⟩, ?_⟩
        apply Equiv.ext
        intro x
        change β (γ.1⁻¹ (β₀.symm (σ (β₀ (γ.1 (β.symm x)))))) = σ x
        simp [β]
      exact (hG_max.2 (decode c) hdec_sol hG_le_dec).symm
    choose enc henc using hex_code
    have henc_inj : Function.Injective enc := fun g₁ g₂ h =>
      Subtype.ext ((henc g₁).trans (by rw [h]; exact (henc g₂).symm))
    obtain ⟨g_wit⟩ := hDom
    have ht4 : 4 ≤ t := by
      let c := enc g_wit
      have hr2 := c.1.2.1; have hb2 := c.1.2.2.1; have hrb := c.1.2.2.2
      nlinarith
    have hFactor_card : Nat.card Factor ≤ 2 ^ t := by
      have hinj : Function.Injective
          (fun rb : Factor => (⟨rb.1.1, by have := rb.2.2.2; nlinarith [rb.2.2.1]⟩ : Fin t)) := by
        intro a b h
        have h1 : a.1.1 = b.1.1 := congrArg Fin.val h
        have h2 : a.1.2 = b.1.2 := by
          have ha := a.2.2.2; have hb := b.2.2.2; rw [h1] at ha; nlinarith [b.2.1]
        exact Subtype.ext (Prod.ext h1 h2)
      calc Nat.card Factor ≤ Nat.card (Fin t) := Nat.card_le_card_of_injective _ hinj
        _ = t := Nat.card_fin t
        _ ≤ 2 ^ t := t.lt_two_pow_self.le
    have hfib : ∀ rb : Factor,
        Nat.card (Equiv.Perm (Fin t) ×
          {M_top : Subgroup (Equiv.Perm (Fin rb.1.1)) // IsMaxSolvable M_top} ×
          {B₀ : Subgroup (Equiv.Perm (Fin rb.1.2)) // IsMaxSolvable B₀}) ≤
        2 ^ (t ^ 2 + 50 * t ^ 2 - 200) := by
      intro ⟨⟨r, b⟩, hr2, hb2, hrb⟩
      rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin t)),
        Fintype.card_perm, Fintype.card_fin]
      have hperm : Nat.factorial t ≤ 2 ^ (t ^ 2) := factorial_le_two_pow_sq t
      have hr_lt : r < t := by rw [← hrb]; nlinarith
      have hb_lt : b < t := by rw [← hrb]; nlinarith
      have hM_le := ih r hr_lt (by omega)
      have hB_le := ih b hb_lt (by omega)
      have h2r : 2 * r ≤ t := by rw [← hrb]; nlinarith
      have h2b : 2 * b ≤ t := by rw [← hrb]; nlinarith
      have hsq_rb : 2 * (r ^ 2 + b ^ 2) ≤ t ^ 2 := by nlinarith
      have hr_sq4 : 4 ≤ r ^ 2 := by nlinarith
      have hb_sq4 : 4 ≤ b ^ 2 := by nlinarith
      calc Nat.factorial t * (Nat.card _ * Nat.card _)
          ≤ 2 ^ (t ^ 2) * (2 ^ (100 * (r ^ 2 - 1)) * 2 ^ (100 * (b ^ 2 - 1))) :=
            Nat.mul_le_mul hperm (Nat.mul_le_mul hM_le hB_le)
        _ = 2 ^ (t ^ 2 + 100 * (r ^ 2 - 1) + 100 * (b ^ 2 - 1)) := by
            rw [← pow_add, ← pow_add, add_assoc]
        _ ≤ 2 ^ (t ^ 2 + 50 * t ^ 2 - 200) := by
            apply Nat.pow_le_pow_right (by decide)
            omega
    calc Nat.card Dom
        ≤ Nat.card Code := Nat.card_le_card_of_injective enc henc_inj
      _ ≤ Nat.card Factor * 2 ^ (t ^ 2 + 50 * t ^ 2 - 200) :=
          card_sigma_le_mul _ hfib
      _ ≤ 2 ^ t * 2 ^ (t ^ 2 + 50 * t ^ 2 - 200) := Nat.mul_le_mul_right _ hFactor_card
      _ = 2 ^ (t + (t ^ 2 + 50 * t ^ 2 - 200)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (100 * (t ^ 2 - 1) - 2) := by
          apply Nat.pow_le_pow_right (by decide)
          have ht_sq16 : 16 ≤ t ^ 2 := by nlinarith
          have ht_le_sq : t ≤ t ^ 2 := by nlinarith
          omega
  · rw [not_nonempty_iff] at hDom
    have hc : Nat.card Dom = 0 := (@Nat.card_eq_zero Dom).mpr (Or.inl hDom)
    rw [hc]
    exact Nat.zero_le _

/-- Case 3 of Theorem 2B: Primitive transitive `IsMaxSolvable` subgroups of `Perm (Fin t)`. -/
lemma maxSolvable_prim_count {t : ℕ} (ht2 : 1 < t) :
    Nat.card {G : Subgroup (Equiv.Perm (Fin t)) //
      IsMaxSolvable G ∧ MulAction.IsPretransitive G (Fin t) ∧
      IsCoatom (MulAction.stabilizer G (⟨0, by omega⟩ : Fin t))} ≤
        2 ^ (100 * (t ^ 2 - 1) - 2) := by
  classical
  let _ : Finite (Subgroup (Equiv.Perm (Fin t))) :=
    Finite.of_injective (fun H : Subgroup (Equiv.Perm (Fin t)) => (H : Set (Equiv.Perm (Fin t)))) SetLike.coe_injective
  let Dom := {G : Subgroup (Equiv.Perm (Fin t)) //
    IsMaxSolvable G ∧ MulAction.IsPretransitive G (Fin t) ∧
    IsCoatom (MulAction.stabilizer G (⟨0, by omega⟩ : Fin t))}
  by_cases hDom : Nonempty Dom
  · obtain ⟨g_wit⟩ := hDom
    let _ : Group.IsSolvable g_wit.1 := g_wit.2.1.1
    obtain ⟨_, _, q, k, _, hq, hk1, ht_qk, _, _, _, _, _, _⟩ :=
      primitive_solvable_perm_structure ht2 g_wit.1 g_wit.2.2.1 g_wit.2.2.2
    haveI : Fact q.Prime := ⟨hq⟩
    let V₀ := Multiplicative (Fin k → ZMod q)
    let _ : Fintype V₀ := Fintype.ofFinite V₀
    let _ : Finite (MulAut V₀) :=
      Finite.of_injective (fun φ : MulAut V₀ => (φ : V₀ → V₀)) DFunLike.coe_injective
    let _ : Finite (Subgroup (MulAut V₀)) :=
      Finite.of_injective (fun H : Subgroup (MulAut V₀) => (H : Set (MulAut V₀))) SetLike.coe_injective
    have hV₀_card : Fintype.card V₀ = t := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
        Nat.card_fin, Nat.card_zmod, ht_qk]
    let e_V₀_fin : V₀ ≃ Fin t := Fintype.equivFinOfCardEq hV₀_card
    let Code := Equiv.Perm (Fin t) × Subgroup (MulAut V₀)
    -- Given `(σ, H_aut)`, build the subgroup of `Perm (Fin t)` generated by `V₀`-translations
    -- conjugated by `e_V₀_fin.trans σ` and `H_aut`-automorphisms conjugated by `e_V₀_fin.trans σ`
    let mulLeftHom : V₀ →* Equiv.Perm V₀ :=
      { toFun := fun v => Equiv.mulLeft v
        map_one' := by apply Equiv.ext; intro x; simp
        map_mul' := fun v₁ v₂ => by apply Equiv.ext; intro x; simp [mul_assoc] }
    let mulAutToPerm : MulAut V₀ →* Equiv.Perm V₀ :=
      { toFun := fun ψ => ψ.toEquiv
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let decode_γ (γ : V₀ ≃ Fin t) (H_aut : Subgroup (MulAut V₀)) : Subgroup (Equiv.Perm (Fin t)) :=
      H_aut.map ((permCongrMulEquiv γ).toMonoidHom.comp mulAutToPerm) ⊔
        ((permCongrMulEquiv γ).toMonoidHom.comp mulLeftHom).range
    let decode (c : Code) : Subgroup (Equiv.Perm (Fin t)) :=
      decode_γ (e_V₀_fin.trans c.1) c.2
    have hex_code : ∀ g : Dom, ∃ c : Code, g.1 = decode c := by
      intro g
      let G := g.1
      let _ : Group.IsSolvable G := g.2.1.1
      let x₀ : Fin t := ⟨0, by omega⟩
      let S₀ : Subgroup G := MulAction.stabilizer G x₀
      obtain ⟨_, A, q', k', hAnorm, hq', _, ht_qk', hAcard', hAcomm, hexp,
        hsup_top, hev_bij, _⟩ :=
        primitive_solvable_perm_structure ht2 G g.2.2.1 g.2.2.2
      have hqq' : q' = q := by
        have hdvd : q' ∣ q ^ k := by
          rw [← ht_qk, ht_qk']
          exact dvd_pow_self q' (by intro hk0; rw [hk0, pow_zero] at ht_qk'; omega)
        exact (Nat.dvd_prime hq).mp (hq'.dvd_of_dvd_pow hdvd) |>.resolve_left hq'.ne_one
      subst hqq'
      have hkk' : k' = k := Nat.pow_right_injective hq.one_lt (ht_qk'.symm.trans ht_qk)
      subst hkk'
      let eA : V₀ ≃* A := (elemAbelianEquivPi hq hAcard' hAcomm hexp).symm
      let γ : V₀ ≃ Fin t := Equiv.ofBijective (fun v => (eA v).1.1 x₀)
        (hev_bij.comp eA.bijective)
      let σ_perm : Equiv.Perm (Fin t) := e_V₀_fin.symm.trans γ
      have hγ_eq : e_V₀_fin.trans σ_perm = γ := by ext v; simp [σ_perm]
      let φ_conj : S₀ →* MulAut A := (@MulAut.conjNormal G _ A hAnorm).comp S₀.subtype
      let conj_eA : MulAut A ≃* MulAut V₀ := MulAut.congr eA.symm
      let ψ_hom : S₀ →* MulAut V₀ := conj_eA.toMonoidHom.comp φ_conj
      refine ⟨(σ_perm, ψ_hom.range), ?_⟩
      change G = decode_γ (e_V₀_fin.trans σ_perm) ψ_hom.range
      rw [hγ_eq]
      dsimp only [decode_γ]
      have hG_sup : G = S₀.map G.subtype ⊔ A.map G.subtype := by
        rw [← Subgroup.map_sup, hsup_top]
        ext x
        simp [Subgroup.mem_map]
      refine hG_sup.trans ?_
      congr 1
      · ext s_perm
        simp only [Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply]
        constructor
        · rintro ⟨s, hs, rfl⟩
          refine ⟨ψ_hom ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, ?_⟩
          apply Equiv.ext
          intro y
          obtain ⟨v, rfl⟩ : ∃ v : V₀, γ v = y := γ.surjective y
          simp only [permCongrMulEquiv, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk,
            Equiv.permCongr_apply, Equiv.symm_apply_apply]
          have hs0 : s.1 x₀ = x₀ := hs
          have hs0_inv : s.1.symm x₀ = x₀ := s.1.symm_apply_eq.mpr hs0.symm
          change (eA (eA.symm (φ_conj ⟨s, hs⟩ (eA v)))).1.1 x₀ = s.1 ((eA v).1.1 x₀)
          rw [eA.apply_symm_apply]
          change (s.1 * (eA v).1.1 * s.1⁻¹) x₀ = s.1 ((eA v).1.1 x₀)
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hs0_inv]
        · rintro ⟨_, ⟨⟨s, hs⟩, rfl⟩, rfl⟩
          refine ⟨s, hs, ?_⟩
          apply Equiv.ext
          intro y
          obtain ⟨v, rfl⟩ : ∃ v : V₀, γ v = y := γ.surjective y
          simp only [permCongrMulEquiv, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk,
            Equiv.permCongr_apply, Equiv.symm_apply_apply]
          have hs0 : s.1 x₀ = x₀ := hs
          have hs0_inv : s.1.symm x₀ = x₀ := s.1.symm_apply_eq.mpr hs0.symm
          change s.1 ((eA v).1.1 x₀) = (eA (eA.symm (φ_conj ⟨s, hs⟩ (eA v)))).1.1 x₀
          rw [eA.apply_symm_apply]
          change s.1 ((eA v).1.1 x₀) = (s.1 * (eA v).1.1 * s.1⁻¹) x₀
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hs0_inv]
      · ext a_perm
        simp only [Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply]
        constructor
        · rintro ⟨a_g, haA, rfl⟩
          refine ⟨eA.symm ⟨a_g, haA⟩, ?_⟩
          apply Equiv.ext
          intro y
          obtain ⟨w, rfl⟩ : ∃ w : V₀, γ w = y := γ.surjective y
          simp only [permCongrMulEquiv, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk,
            Equiv.permCongr_apply, Equiv.symm_apply_apply]
          change (eA (eA.symm ⟨a_g, haA⟩ * w)).1.1 x₀ = a_g.1 ((eA w).1.1 x₀)
          rw [map_mul, eA.apply_symm_apply]
          rfl
        · rintro ⟨v, rfl⟩
          refine ⟨(eA v).1, (eA v).2, ?_⟩
          apply Equiv.ext
          intro y
          obtain ⟨w, rfl⟩ : ∃ w : V₀, γ w = y := γ.surjective y
          simp only [permCongrMulEquiv, MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk,
            Equiv.permCongr_apply, Equiv.symm_apply_apply]
          change (eA v).1.1 ((eA w).1.1 x₀) = (eA (v * w)).1.1 x₀
          rw [map_mul]
          rfl
    choose enc henc using hex_code
    have henc_inj : Function.Injective enc := fun g₁ g₂ h =>
      Subtype.ext ((henc g₁).trans (by rw [h]; exact (henc g₂).symm))
    have hV₀_nat : Nat.card V₀ = q ^ k := by
      rw [Nat.card_eq_fintype_card, hV₀_card, ht_qk]
    have hAut_le : Nat.card (MulAut V₀) ≤ t ^ (1 + Nat.log 2 t) := by
      have hk_le : k ≤ 1 + Nat.log 2 t := by
        have h2k : 2 ^ k ≤ t := by
          rw [ht_qk]
          exact Nat.pow_le_pow_left hq.two_le k
        have h1 := Nat.le_log_of_pow_le (by decide) h2k
        omega
      calc Nat.card (MulAut V₀) ≤ q ^ (k ^ 2) := card_mulAut_prime_pow_le hq hV₀_nat
        _ = (q ^ k) ^ k := by rw [sq, pow_mul]
        _ = t ^ k := by rw [ht_qk]
        _ ≤ t ^ (1 + Nat.log 2 t) := Nat.pow_le_pow_right (by omega) hk_le
    have hSubAut_le : Nat.card (Subgroup (MulAut V₀)) ≤ 2 ^ (20 * t ^ 2 - 28) := by
      have hlog_mono : Nat.log 2 (Nat.card (MulAut V₀)) ≤ Nat.log 2 (t ^ (1 + Nat.log 2 t)) :=
        Nat.log_mono_right hAut_le
      calc Nat.card (Subgroup (MulAut V₀))
          ≤ (Nat.card (MulAut V₀)) ^ (Nat.log 2 (Nat.card (MulAut V₀))) :=
            card_subgroups_le_pow_log (MulAut V₀)
        _ ≤ (t ^ (1 + Nat.log 2 t)) ^ (Nat.log 2 (Nat.card (MulAut V₀))) :=
            Nat.pow_le_pow_left hAut_le _
        _ ≤ (t ^ (1 + Nat.log 2 t)) ^ (Nat.log 2 (t ^ (1 + Nat.log 2 t))) :=
            Nat.pow_le_pow_right (Nat.one_le_pow _ t (by omega)) hlog_mono
        _ ≤ 2 ^ (20 * t ^ 2 - 28) := log_fourth_le_pow ht2
    calc Nat.card Dom
        ≤ Nat.card Code := Nat.card_le_card_of_injective enc henc_inj
      _ = Nat.card (Equiv.Perm (Fin t)) * Nat.card (Subgroup (MulAut V₀)) := Nat.card_prod _ _
      _ ≤ 2 ^ (t ^ 2) * 2 ^ (20 * t ^ 2 - 28) := by
          rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin t)), Fintype.card_perm, Fintype.card_fin]
          exact Nat.mul_le_mul (factorial_le_two_pow_sq t) hSubAut_le
      _ = 2 ^ (t ^ 2 + (20 * t ^ 2 - 28)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (100 * (t ^ 2 - 1) - 2) := by
          apply Nat.pow_le_pow_right (by decide)
          have ht_sq4 : 4 ≤ t ^ 2 := by nlinarith
          omega
  · rw [not_nonempty_iff] at hDom
    have hc : Nat.card Dom = 0 := (@Nat.card_eq_zero Dom).mpr (Or.inl hDom)
    rw [hc]
    exact Nat.zero_le _

/-- Theorem 2B (Pyber): The number of maximal solvable subgroups of `Equiv.Perm (Fin t)` (`t ≥ 1`)
is at most `2 ^ (100 * (t ^ 2 - 1))`. -/
theorem maxSolvable_perm_count_le :
    ∀ t : ℕ, 1 ≤ t →
      Nat.card {G : Subgroup (Equiv.Perm (Fin t)) // IsMaxSolvable G} ≤
        2 ^ (100 * (t ^ 2 - 1)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    classical
    let _ : Finite (Subgroup (Equiv.Perm (Fin t))) :=
      Finite.of_injective (fun H : Subgroup (Equiv.Perm (Fin t)) => (H : Set (Equiv.Perm (Fin t)))) SetLike.coe_injective
    let _ : Finite {G : Subgroup (Equiv.Perm (Fin t)) // IsMaxSolvable G} :=
      Finite.of_injective Subtype.val Subtype.val_injective
    rcases eq_or_lt_of_le ht with rfl | ht2
    · let _ : Subsingleton (Equiv.Perm (Fin 1)) := inferInstance
      have hsub : Subsingleton {G : Subgroup (Equiv.Perm (Fin 1)) // IsMaxSolvable G} := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha : a.1 = ⊤ := (a.2.2 ⊤ inferInstance le_top).symm
        have hb : b.1 = ⊤ := (b.2.2 ⊤ inferInstance le_top).symm
        exact ha.trans hb.symm
      exact Finite.card_le_one_iff_subsingleton.mpr hsub
    · let All := {G : Subgroup (Equiv.Perm (Fin t)) // IsMaxSolvable G}
      let C1 := {G : Subgroup (Equiv.Perm (Fin t)) //
        IsMaxSolvable G ∧ ¬ MulAction.IsPretransitive G (Fin t)}
      let C2 := {G : Subgroup (Equiv.Perm (Fin t)) //
        IsMaxSolvable G ∧ MulAction.IsPretransitive G (Fin t) ∧
        ¬ IsCoatom (MulAction.stabilizer G (⟨0, by omega⟩ : Fin t))}
      let C3 := {G : Subgroup (Equiv.Perm (Fin t)) //
        IsMaxSolvable G ∧ MulAction.IsPretransitive G (Fin t) ∧
        IsCoatom (MulAction.stabilizer G (⟨0, by omega⟩ : Fin t))}
      let _ : Fintype All := Fintype.ofFinite All
      let _ : Fintype C1 := Fintype.ofFinite C1
      let _ : Fintype C2 := Fintype.ofFinite C2
      let _ : Fintype C3 := Fintype.ofFinite C3
      let toSum : All → C1 ⊕ C2 ⊕ C3 := fun g =>
        if htr : MulAction.IsPretransitive g.1 (Fin t) then
          if hca : IsCoatom (MulAction.stabilizer g.1 (⟨0, by omega⟩ : Fin t)) then
            Sum.inr (Sum.inr ⟨g.1, g.2, htr, hca⟩)
          else
            Sum.inr (Sum.inl ⟨g.1, g.2, htr, hca⟩)
        else
          Sum.inl ⟨g.1, g.2, htr⟩
      have htoSum_inj : Function.Injective toSum := by
        intro a b h
        apply Subtype.ext
        let fst_val : C1 ⊕ C2 ⊕ C3 → Subgroup (Equiv.Perm (Fin t))
          | Sum.inl x => x.1
          | Sum.inr (Sum.inl x) => x.1
          | Sum.inr (Sum.inr x) => x.1
        have ha : fst_val (toSum a) = a.1 := by dsimp only [toSum]; split_ifs <;> rfl
        have hb : fst_val (toSum b) = b.1 := by dsimp only [toSum]; split_ifs <;> rfl
        rw [← ha, ← hb, h]
      have hcard_le : Nat.card All ≤ Nat.card C1 + Nat.card C2 + Nat.card C3 := by
        have h1 := Fintype.card_le_of_injective toSum htoSum_inj
        rw [Fintype.card_sum, Fintype.card_sum] at h1
        repeat rw [Nat.card_eq_fintype_card]
        omega
      have hc1 : Nat.card C1 ≤ 2 ^ (100 * (t ^ 2 - 1) - 2) := maxSolvable_intrans_count ht2 ih
      have hc2 : Nat.card C2 ≤ 2 ^ (100 * (t ^ 2 - 1) - 2) := maxSolvable_imprim_count ht2 ih
      have hc3 : Nat.card C3 ≤ 2 ^ (100 * (t ^ 2 - 1) - 2) := maxSolvable_prim_count ht2
      have h4 : 4 * 2 ^ (100 * (t ^ 2 - 1) - 2) = 2 ^ (100 * (t ^ 2 - 1)) := by
        have ht_sq4 : 4 ≤ t ^ 2 := by nlinarith
        have hexp : 2 + (100 * (t ^ 2 - 1) - 2) = 100 * (t ^ 2 - 1) := by omega
        calc 4 * 2 ^ (100 * (t ^ 2 - 1) - 2)
            = 2 ^ 2 * 2 ^ (100 * (t ^ 2 - 1) - 2) := rfl
          _ = 2 ^ (2 + (100 * (t ^ 2 - 1) - 2)) := (pow_add 2 2 _).symm
          _ = 2 ^ (100 * (t ^ 2 - 1)) := by rw [hexp]
      change Nat.card All ≤ 2 ^ (100 * (t ^ 2 - 1))
      omega


/- ### Section 3: Linear Automorphisms, Imprimitive Wreath Step, and Clifford Dichotomy -/

abbrev Vec (p d : ℕ) := Fin d → ZMod p
abbrev EndE (p d : ℕ) := Module.End (ZMod p) (Vec p d)
abbrev GLE (p d : ℕ) := (EndE p d)ˣ

def unitToLinearEquiv {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (u : (Module.End R M)ˣ) : M ≃ₗ[R] M where
  toLinearMap := u.1
  invFun := u⁻¹.1
  left_inv x := by
    change (u⁻¹.1 * u.1) x = x
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
  right_inv x := by
    change (u.1 * u⁻¹.1) x = x
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]

def linearEquivToUnit {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (e : M ≃ₗ[R] M) : (Module.End R M)ˣ where
  val := e.toLinearMap
  inv := e.symm.toLinearMap
  val_inv := LinearMap.ext fun x => e.apply_symm_apply x
  inv_val := LinearMap.ext fun x => e.symm_apply_apply x

/-- Conjugation of `(Module.End R M)ˣ` by `e : M ≃ₗ[R] N`. -/
def conjGL {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) :
    (Module.End R M)ˣ ≃* (Module.End R N)ˣ where
  toFun u := linearEquivToUnit (e.symm.trans ((unitToLinearEquiv u).trans e))
  invFun v := linearEquivToUnit (e.trans ((unitToLinearEquiv v).trans e.symm))
  left_inv u := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    change e.symm (e (u.1 (e.symm (e x)))) = u.1 x
    simp
  right_inv v := by
    apply Units.ext
    apply LinearMap.ext
    intro y
    change e (e.symm (v.1 (e (e.symm y)))) = v.1 y
    simp
  map_mul' u₁ u₂ := by
    apply Units.ext
    apply LinearMap.ext
    intro y
    change e (u₁.1 (u₂.1 (e.symm y))) = e (u₁.1 (e.symm (e (u₂.1 (e.symm y)))))
    simp

lemma addMonoidHom_zmod_smul {p : ℕ} [NeZero p] {A B : Type*}
    [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
    (f : A →+ B) (c : ZMod p) (x : A) : f (c • x) = c • f x := by
  rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod p), map_nsmul,
    ← Nat.cast_smul_eq_nsmul (ZMod p)]

def gleEquivMulAut {p d : ℕ} [NeZero p] :
    GLE p d ≃* MulAut (Multiplicative (Vec p d)) where
  toFun u :=
    { toFun := fun x => Multiplicative.ofAdd (u.1 (Multiplicative.toAdd x))
      invFun := fun x => Multiplicative.ofAdd (u⁻¹.1 (Multiplicative.toAdd x))
      left_inv := fun x => by
        change Multiplicative.ofAdd ((u⁻¹.1 * u.1) (Multiplicative.toAdd x)) = x
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
        rfl
      right_inv := fun x => by
        change Multiplicative.ofAdd ((u.1 * u⁻¹.1) (Multiplicative.toAdd x)) = x
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]
        rfl
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (u.1 (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add]
        rfl }
  invFun φ :=
    let f_add : Vec p d →+ Vec p d :=
      { toFun := fun v => Multiplicative.toAdd (φ (Multiplicative.ofAdd v))
        map_zero' := φ.map_one
        map_add' := fun x y => φ.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) }
    let g_add : Vec p d →+ Vec p d :=
      { toFun := fun v => Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd v))
        map_zero' := φ.symm.map_one
        map_add' := fun x y => φ.symm.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) }
    { val :=
        { toAddHom := f_add.toAddHom
          map_smul' := fun c v => addMonoidHom_zmod_smul f_add c v }
      inv :=
        { toAddHom := g_add.toAddHom
          map_smul' := fun c v => addMonoidHom_zmod_smul g_add c v }
      val_inv := LinearMap.ext fun v => by
        change Multiplicative.toAdd (φ (φ.symm (Multiplicative.ofAdd v))) = v
        rw [φ.apply_symm_apply]
        rfl
      inv_val := LinearMap.ext fun v => by
        change Multiplicative.toAdd (φ.symm (φ (Multiplicative.ofAdd v))) = v
        rw [φ.symm_apply_apply]
        rfl }
  left_inv _ := by apply Units.ext; apply LinearMap.ext; intro _; rfl
  right_inv _ := by apply MulEquiv.ext; intro _; rfl
  map_mul' _ _ := by apply MulEquiv.ext; intro _; rfl

def subgroupEquivSubmodule {p d : ℕ} [NeZero p] :
    Subgroup (Multiplicative (Vec p d)) ≃o Submodule (ZMod p) (Vec p d) where
  toFun W :=
    { carrier := {v : Vec p d | Multiplicative.ofAdd v ∈ W}
      zero_mem' := W.one_mem
      add_mem' := fun {x y} hx hy => W.mul_mem hx hy
      smul_mem' := fun c {x} hx => by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul (ZMod p)]
        exact W.pow_mem hx c.val }
  invFun S :=
    { carrier := {x : Multiplicative (Vec p d) | Multiplicative.toAdd x ∈ S}
      one_mem' := S.zero_mem
      mul_mem' := fun {x y} hx hy => S.add_mem hx hy
      inv_mem' := fun {x} hx => S.neg_mem hx }
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl
  map_rel_iff' := Iff.rfl

lemma vec_eq_sum_single {p d : ℕ} (v : Vec p d) :
    v = ∑ i : Fin d, v i • Pi.single i (1 : ZMod p) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

def endEEquivFun (p d : ℕ) : EndE p d ≃ (Fin d → Vec p d) where
  toFun f i := f (Pi.single i 1)
  invFun g :=
    { toFun := fun v => ∑ i : Fin d, v i • g i
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  left_inv f := LinearMap.ext fun v => by
    change (∑ i : Fin d, v i • f (Pi.single i 1)) = f v
    conv_rhs => rw [vec_eq_sum_single v, map_sum]
    exact Finset.sum_congr rfl fun i _ => (f.map_smul (v i) _).symm
  right_inv g := funext fun j => by
    let v_j : Vec p d := Pi.single j 1
    change (∑ i : Fin d, v_j i • g i) = g j
    simp [v_j, Pi.single_apply]

lemma card_endE {p d : ℕ} [NeZero p] : Nat.card (EndE p d) = p ^ (d ^ 2) := by
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  rw [Nat.card_congr (endEEquivFun p d), Nat.card_fun, Nat.card_fun, Nat.card_fin,
    Nat.card_zmod, ← pow_mul, sq]

lemma card_gle_le {p d : ℕ} [NeZero p] : Nat.card (GLE p d) ≤ p ^ (d ^ 2) := by
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  exact (Nat.card_le_card_of_injective Units.val Units.val_injective).trans_eq card_endE

/-- A subgroup `M ≤ GLE p d` acts irreducibly on `Vec p d`. -/
def IsIrreducibleSubgroup {p d : ℕ} (M : Subgroup (GLE p d)) : Prop :=
  ∀ W : Submodule (ZMod p) (Vec p d), (∀ g ∈ M, W.map g.1 = W) → W = ⊥ ∨ W = ⊤

lemma isIrreducible_mono {p d : ℕ} {L M : Subgroup (GLE p d)}
    (hLM : L ≤ M) (hL : IsIrreducibleSubgroup L) : IsIrreducibleSubgroup M :=
  fun W hW => hL W (fun g hg => hW g (hLM hg))

/- ### Block vector space `Fin t → Vec p d₁` and linear wreath product -/

abbrev BlockVec (p t d₁ : ℕ) := Fin t → Vec p d₁
abbrev EndBlock (p t d₁ : ℕ) := Module.End (ZMod p) (BlockVec p t d₁)
abbrev GLBlock (p t d₁ : ℕ) := (EndBlock p t d₁)ˣ

def inclBlock {p t d₁ : ℕ} (i : Fin t) : Vec p d₁ →ₗ[ZMod p] BlockVec p t d₁ where
  toFun v j := if j = i then v else 0
  map_add' x y := funext fun j => by by_cases hj : j = i <;> simp [hj]
  map_smul' c x := funext fun j => by by_cases hj : j = i <;> simp [hj]

def projBlock {p t d₁ : ℕ} (i : Fin t) : BlockVec p t d₁ →ₗ[ZMod p] Vec p d₁ where
  toFun f := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inclBlock_apply_same {p t d₁ : ℕ} (i : Fin t) (v : Vec p d₁) :
    inclBlock i v i = v := if_pos rfl

lemma inclBlock_apply_ne {p t d₁ : ℕ} {i j : Fin t} (h : j ≠ i) (v : Vec p d₁) :
    inclBlock i v j = 0 := if_neg h

lemma blockVec_eq_sum_incl {p t d₁ : ℕ} (f : BlockVec p t d₁) :
    f = ∑ i : Fin t, inclBlock i (f i) := by
  funext j
  rw [Finset.sum_apply]
  simp [inclBlock]

def blockVecEquivVec {p t d₁ d : ℕ} (htd : t * d₁ = d) :
    BlockVec p t d₁ ≃ₗ[ZMod p] Vec p d :=
  let e_idx : Fin t × Fin d₁ ≃ Fin d := finProdFinEquiv.trans (finCongr htd)
  { toFun := fun f k => f (e_idx.symm k).1 (e_idx.symm k).2
    invFun := fun v i j => v (e_idx (i, j))
    left_inv := fun f => funext fun i => funext fun j => by simp
    right_inv := fun v => funext fun k => by simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def linWreathSub (p t d₁ : ℕ) : Subgroup (GLBlock p t d₁) where
  carrier := {u | ∃ σ : Equiv.Perm (Fin t), ∀ (i : Fin t) (v : Vec p d₁),
    u.1 (inclBlock i v) = inclBlock (σ i) (projBlock (σ i) (u.1 (inclBlock i v)))}
  one_mem' := ⟨1, fun i v => by
    change inclBlock i v = inclBlock i ((inclBlock i v) i)
    rw [inclBlock_apply_same]⟩
  mul_mem' := by
    rintro u₁ u₂ ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
    refine ⟨σ₁ * σ₂, fun i v => ?_⟩
    have step2 := h₂ i v
    let w₂ := projBlock (σ₂ i) (u₂.1 (inclBlock i v))
    have step1 := h₁ (σ₂ i) w₂
    change u₁.1 (u₂.1 (inclBlock i v)) =
      inclBlock (σ₁ (σ₂ i)) (projBlock (σ₁ (σ₂ i)) (u₁.1 (u₂.1 (inclBlock i v))))
    rw [step2]
    exact step1
  inv_mem' := by
    rintro u ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun j v => ?_⟩
    let w := u⁻¹.1 (inclBlock j v)
    have huw : u.1 w = inclBlock j v := by
      change (u.1 * u⁻¹.1) (inclBlock j v) = inclBlock j v
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]
    have hexp : u.1 w = ∑ i : Fin t, inclBlock (σ i) (projBlock (σ i) (u.1 (inclBlock i (w i)))) := by
      conv_lhs => rw [blockVec_eq_sum_incl w, map_sum]
      exact Finset.sum_congr rfl fun i _ => hσ i (w i)
    have hw_zero : ∀ i : Fin t, i ≠ σ⁻¹ j → w i = 0 := by
      intro i hi
      have hσi_ne : σ i ≠ j := fun h => hi ((σ.symm_apply_eq.mpr h.symm).symm)
      have heval := congrFun (huw.symm.trans hexp) (σ i)
      rw [inclBlock_apply_ne hσi_ne, Finset.sum_apply] at heval
      have hterm : ∀ k : Fin t,
          inclBlock (σ k) (projBlock (σ k) (u.1 (inclBlock k (w k)))) (σ i) =
            if k = i then projBlock (σ i) (u.1 (inclBlock i (w i))) else 0 := fun k => by
        by_cases hk : k = i
        · subst hk; rw [inclBlock_apply_same, if_pos rfl]
        · rw [inclBlock_apply_ne (fun h => hk (σ.injective h.symm)), if_neg hk]
      simp_rw [hterm] at heval
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at heval
      have hu_wi : u.1 (inclBlock i (w i)) = 0 := by
        rw [hσ i (w i), ← heval, map_zero]
      have hwi_in : inclBlock i (w i) = 0 := by
        calc inclBlock i (w i) = (u⁻¹.1 * u.1) (inclBlock i (w i)) := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
          _ = u⁻¹.1 (u.1 (inclBlock i (w i))) := rfl
          _ = 0 := by rw [hu_wi, map_zero]
      have h1 := congrFun hwi_in i
      rwa [inclBlock_apply_same] at h1
    funext k
    change w k = inclBlock (σ⁻¹ j) (w (σ⁻¹ j)) k
    by_cases hk : k = σ⁻¹ j
    · subst hk
      rw [inclBlock_apply_same]
    · rw [inclBlock_apply_ne hk, hw_zero k hk]

lemma linWreath_perm_unique {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (u : GLBlock p t d₁) (σ₁ σ₂ : Equiv.Perm (Fin t))
    (h₁ : ∀ (i : Fin t) (v : Vec p d₁),
      u.1 (inclBlock i v) = inclBlock (σ₁ i) (projBlock (σ₁ i) (u.1 (inclBlock i v))))
    (h₂ : ∀ (i : Fin t) (v : Vec p d₁),
      u.1 (inclBlock i v) = inclBlock (σ₂ i) (projBlock (σ₂ i) (u.1 (inclBlock i v)))) :
    σ₁ = σ₂ := by
  apply Equiv.ext
  intro i
  by_contra hne
  let v₀ : Vec p d₁ := Pi.single ⟨0, hd₁⟩ 1
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h1 : (1 : ZMod p) = 0 := by simpa [v₀] using congrFun h0 ⟨0, hd₁⟩
    exact one_ne_zero h1
  have hinc_ne : inclBlock (t := t) i v₀ ≠ 0 := by
    intro h0
    have h1 := congrFun h0 i
    rw [inclBlock_apply_same] at h1
    exact hv₀_ne h1
  have hu_ne : u.1 (inclBlock i v₀) ≠ 0 := by
    intro h0
    apply hinc_ne
    calc inclBlock i v₀ = (u⁻¹.1 * u.1) (inclBlock i v₀) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
      _ = u⁻¹.1 (u.1 (inclBlock i v₀)) := rfl
      _ = 0 := by rw [h0, map_zero]
  have hzero_at_σ1 : projBlock (σ₁ i) (u.1 (inclBlock i v₀)) = 0 := by
    change (u.1 (inclBlock i v₀)) (σ₁ i) = 0
    rw [h₂ i v₀, inclBlock_apply_ne hne]
  have hall_zero : u.1 (inclBlock i v₀) = 0 := by
    rw [h₁ i v₀, hzero_at_σ1, map_zero]
  exact hu_ne hall_zero

noncomputable def linWreathTop {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁) :
    linWreathSub p t d₁ →* Equiv.Perm (Fin t) where
  toFun u := u.2.choose
  map_one' := linWreath_perm_unique hd₁ 1 _ 1
    ((linWreathSub p t d₁).one_mem.choose_spec)
    (fun i v => by
      change inclBlock i v = inclBlock i ((inclBlock i v) i)
      rw [inclBlock_apply_same])
  map_mul' u₁ u₂ := by
    let σ₁ := u₁.2.choose
    let σ₂ := u₂.2.choose
    have h₁ := u₁.2.choose_spec
    have h₂ := u₂.2.choose_spec
    exact linWreath_perm_unique hd₁ (u₁.1 * u₂.1) _ (σ₁ * σ₂)
      ((u₁ * u₂).2.choose_spec)
      (fun i v => by
        change u₁.1.1 (u₂.1.1 (inclBlock i v)) =
          inclBlock (σ₁ (σ₂ i)) (projBlock (σ₁ (σ₂ i)) (u₁.1.1 (u₂.1.1 (inclBlock i v))))
        rw [h₂ i v]
        exact h₁ (σ₂ i) _)

lemma linWreath_apply_incl {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (u : linWreathSub p t d₁) (i : Fin t) (v : Vec p d₁) :
    u.1.1 (inclBlock i v) =
      inclBlock (linWreathTop hd₁ u i) (projBlock (linWreathTop hd₁ u i) (u.1.1 (inclBlock i v))) :=
  u.2.choose_spec i v

noncomputable def linWreathLocal {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (u : linWreathSub p t d₁) (i : Fin t) : GLE p d₁ where
  val := (projBlock (linWreathTop hd₁ u i)).comp (u.1.1.comp (inclBlock i))
  inv := (projBlock i).comp ((u⁻¹).1.1.comp (inclBlock (linWreathTop hd₁ u i)))
  val_inv := LinearMap.ext fun v => by
    let j := linWreathTop hd₁ u i
    have hinv_j : linWreathTop hd₁ u⁻¹ j = i := by
      rw [map_inv]
      exact (linWreathTop hd₁ u).symm_apply_apply i
    have h1 := linWreath_apply_incl hd₁ u⁻¹ j v
    rw [hinv_j] at h1
    change projBlock j (u.1.1 (inclBlock i (projBlock i (u⁻¹.1.1 (inclBlock j v))))) = v
    rw [← h1]
    change projBlock j ((u.1.1 * (u.1)⁻¹.1) (inclBlock j v)) = v
    rw [← Units.val_mul u.1 (u.1)⁻¹, mul_inv_cancel, Units.val_one, Module.End.one_apply]
    exact inclBlock_apply_same j v
  inv_val := LinearMap.ext fun v => by
    let j := linWreathTop hd₁ u i
    have h1 := linWreath_apply_incl hd₁ u i v
    change projBlock i (u⁻¹.1.1 (inclBlock j (projBlock j (u.1.1 (inclBlock i v))))) = v
    rw [← h1]
    change projBlock i (((u.1)⁻¹.1 * u.1.1) (inclBlock i v)) = v
    rw [← Units.val_mul (u.1)⁻¹ u.1, inv_mul_cancel, Units.val_one, Module.End.one_apply]
    exact inclBlock_apply_same i v

lemma linWreath_apply_block {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (u : linWreathSub p t d₁) (f : BlockVec p t d₁) (i : Fin t) :
    (u.1.1 f) (linWreathTop hd₁ u i) = (linWreathLocal hd₁ u i).1 (f i) := by
  conv_lhs => rw [blockVec_eq_sum_incl f, map_sum]
  have hsum : (∑ k : Fin t, u.1.1 (inclBlock k (f k))) (linWreathTop hd₁ u i) =
      ∑ k : Fin t, (inclBlock (linWreathTop hd₁ u k) ((linWreathLocal hd₁ u k).1 (f k)))
        (linWreathTop hd₁ u i) := by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrFun (linWreath_apply_incl hd₁ u k (f k)) _
  rw [hsum]
  simp [inclBlock, (linWreathTop hd₁ u).injective.eq_iff]

lemma linWreathLocal_one {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁) (i : Fin t) :
    linWreathLocal hd₁ (1 : linWreathSub p t d₁) i = 1 := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  change projBlock (linWreathTop hd₁ 1 i) (inclBlock i v) = v
  rw [map_one]
  exact inclBlock_apply_same i v

lemma linWreathLocal_mul {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (u₁ u₂ : linWreathSub p t d₁) (i : Fin t) :
    linWreathLocal hd₁ (u₁ * u₂) i =
      linWreathLocal hd₁ u₁ (linWreathTop hd₁ u₂ i) * linWreathLocal hd₁ u₂ i := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  have h1 := linWreath_apply_incl hd₁ u₂ i v
  change projBlock (linWreathTop hd₁ (u₁ * u₂) i) (u₁.1.1 (u₂.1.1 (inclBlock i v))) = _
  rw [map_mul, Equiv.Perm.mul_apply, h1]
  rfl

lemma linWreathLocal_inv {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (u : linWreathSub p t d₁) (i : Fin t) :
    linWreathLocal hd₁ u⁻¹ i =
      (linWreathLocal hd₁ u ((linWreathTop hd₁ u)⁻¹ i))⁻¹ := by
  apply mul_left_cancel (a := linWreathLocal hd₁ u ((linWreathTop hd₁ u)⁻¹ i))
  rw [mul_inv_cancel, ← map_inv (linWreathTop hd₁) u, ← linWreathLocal_mul hd₁ u u⁻¹ i,
    mul_inv_cancel, linWreathLocal_one]

def mkLinWreath {p t d₁ : ℕ} (σ : Equiv.Perm (Fin t)) (b : Fin t → GLE p d₁) :
    linWreathSub p t d₁ :=
  ⟨ { val :=
        { toFun := fun f j => (b (σ.symm j)).1 (f (σ.symm j))
          map_add' := fun f g => funext fun j => map_add (b (σ.symm j)).1 _ _
          map_smul' := fun c f => funext fun j => (b (σ.symm j)).1.map_smul c _ }
      inv :=
        { toFun := fun f i => (b i)⁻¹.1 (f (σ i))
          map_add' := fun f g => funext fun i => map_add (b i)⁻¹.1 _ _
          map_smul' := fun c f => funext fun i => (b i)⁻¹.1.map_smul c _ }
      val_inv := LinearMap.ext fun f => funext fun j => by
        change ((b (σ.symm j)).1 * (b (σ.symm j))⁻¹.1) (f (σ (σ.symm j))) = f j
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply, σ.apply_symm_apply]
      inv_val := LinearMap.ext fun f => funext fun i => by
        change ((b i)⁻¹.1 * (b (σ.symm (σ i))).1) (f (σ.symm (σ i))) = f i
        rw [σ.symm_apply_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply] },
    ⟨σ, fun i v => by
      funext j
      change (b (σ.symm j)).1 (inclBlock i v (σ.symm j)) =
        inclBlock (σ i) ((b (σ.symm (σ i))).1 (inclBlock i v (σ.symm (σ i)))) j
      by_cases hj : j = σ i
      · subst hj
        rw [σ.symm_apply_apply, inclBlock_apply_same, inclBlock_apply_same]
      · have hsymm : σ.symm j ≠ i := fun h => hj (σ.apply_symm_apply j ▸ congrArg σ h)
        rw [inclBlock_apply_ne hsymm, map_zero, inclBlock_apply_ne hj]⟩ ⟩

lemma linWreathTop_mk {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (σ : Equiv.Perm (Fin t)) (b : Fin t → GLE p d₁) :
    linWreathTop hd₁ (mkLinWreath σ b) = σ :=
  linWreath_perm_unique hd₁ (mkLinWreath σ b).1 (mkLinWreath σ b).2.choose σ
    (mkLinWreath σ b).2.choose_spec (fun i v => by
      funext j
      change (b (σ.symm j)).1 (inclBlock i v (σ.symm j)) =
        inclBlock (σ i) ((b (σ.symm (σ i))).1 (inclBlock i v (σ.symm (σ i)))) j
      by_cases hj : j = σ i
      · subst hj
        rw [σ.symm_apply_apply, inclBlock_apply_same, inclBlock_apply_same]
      · have hsymm : σ.symm j ≠ i := fun h => hj (σ.apply_symm_apply j ▸ congrArg σ h)
        rw [inclBlock_apply_ne hsymm, map_zero, inclBlock_apply_ne hj])

lemma linWreathLocal_mk {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (σ : Equiv.Perm (Fin t)) (b : Fin t → GLE p d₁) (i : Fin t) :
    linWreathLocal hd₁ (mkLinWreath σ b) i = b i := by
  apply Units.ext
  apply LinearMap.ext
  intro v
  change projBlock (linWreathTop hd₁ (mkLinWreath σ b) i)
    ((mkLinWreath σ b).1.1 (inclBlock i v)) = (b i).1 v
  rw [linWreathTop_mk hd₁ σ b]
  change (b (σ.symm (σ i))).1 (inclBlock i v (σ.symm (σ i))) = (b i).1 v
  rw [σ.symm_apply_apply, inclBlock_apply_same]

noncomputable def linWreathProd {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (M_top : Subgroup (Equiv.Perm (Fin t))) (B₀ : Subgroup (GLE p d₁)) :
    Subgroup (linWreathSub p t d₁) where
  carrier := {u | linWreathTop hd₁ u ∈ M_top ∧ ∀ i : Fin t, linWreathLocal hd₁ u i ∈ B₀}
  one_mem' := ⟨by rw [map_one]; exact M_top.one_mem,
    fun i => by rw [linWreathLocal_one]; exact B₀.one_mem⟩
  mul_mem' {u₁ u₂} h₁ h₂ := ⟨by rw [map_mul]; exact M_top.mul_mem h₁.1 h₂.1,
    fun i => by rw [linWreathLocal_mul]; exact B₀.mul_mem (h₁.2 _) (h₂.2 i)⟩
  inv_mem' {u} hu := ⟨by rw [map_inv]; exact M_top.inv_mem hu.1,
    fun i => by rw [linWreathLocal_inv]; exact B₀.inv_mem (hu.2 _)⟩

noncomputable def linWreathProdEquiv {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (M_top : Subgroup (Equiv.Perm (Fin t))) (B₀ : Subgroup (GLE p d₁)) :
    (M_top × (Fin t → B₀)) ≃ linWreathProd hd₁ M_top B₀ where
  toFun pair := ⟨mkLinWreath pair.1.1 (fun i => (pair.2 i).1),
    ⟨by rw [linWreathTop_mk hd₁]; exact pair.1.2,
     fun i => by rw [linWreathLocal_mk hd₁]; exact (pair.2 i).2⟩⟩
  invFun w := (⟨linWreathTop hd₁ w.1, w.2.1⟩, fun i => ⟨linWreathLocal hd₁ w.1 i, w.2.2 i⟩)
  left_inv pair := by
    apply Prod.ext
    · apply Subtype.ext
      exact linWreathTop_mk hd₁ pair.1.1 (fun i => (pair.2 i).1)
    · funext i
      apply Subtype.ext
      exact linWreathLocal_mk hd₁ pair.1.1 (fun k => (pair.2 k).1) i
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    apply LinearMap.ext
    intro f
    funext j
    let σ := linWreathTop hd₁ w.1
    change (linWreathLocal hd₁ w.1 (σ.symm j)).1 (f (σ.symm j)) = (w.1.1.1 f) j
    have hj : j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
    conv_rhs => rw [hj]
    exact (linWreath_apply_block hd₁ w.1 f (σ.symm j)).symm

lemma card_linWreathProd {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (M_top : Subgroup (Equiv.Perm (Fin t))) (B₀ : Subgroup (GLE p d₁)) :
    Nat.card (linWreathProd hd₁ M_top B₀) = Nat.card M_top * (Nat.card B₀) ^ t := by
  rw [← Nat.card_congr (linWreathProdEquiv hd₁ M_top B₀), Nat.card_prod, Nat.card_fun,
    Nat.card_fin]

lemma isSolvable_linWreathProd {p t d₁ : ℕ} [Fact p.Prime] (hd₁ : 1 ≤ d₁)
    (M_top : Subgroup (Equiv.Perm (Fin t))) (B₀ : Subgroup (GLE p d₁))
    (hM : Group.IsSolvable M_top) (hB : Group.IsSolvable B₀) :
    Group.IsSolvable (linWreathProd hd₁ M_top B₀) := by
  let _ : Group.IsSolvable M_top := hM
  let _ : Group.IsSolvable B₀ := hB
  let _ : Group.IsSolvable (Fin t → B₀) := isSolvable_fin_pi t
  let W := linWreathProd hd₁ M_top B₀
  let π_top : W →* M_top :=
    { toFun := fun w => ⟨linWreathTop hd₁ w.1, w.2.1⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1) }
  let ι_ker : π_top.ker →* (Fin t → B₀) :=
    { toFun := fun k i => ⟨linWreathLocal hd₁ k.1.1 i, k.1.2.2 i⟩
      map_one' := funext fun i => Subtype.ext (linWreathLocal_one hd₁ i)
      map_mul' := fun x y => by
        funext i
        apply Subtype.ext
        have hy1 : linWreathTop hd₁ y.1.1 = 1 := congrArg Subtype.val y.2
        change linWreathLocal hd₁ (x.1.1 * y.1.1) i =
          linWreathLocal hd₁ x.1.1 i * linWreathLocal hd₁ y.1.1 i
        rw [linWreathLocal_mul, hy1, Equiv.Perm.one_apply] }
  have hι_inj : Function.Injective ι_ker := by
    intro x y h
    have hx1 : linWreathTop hd₁ x.1.1 = 1 := congrArg Subtype.val x.2
    have hy1 : linWreathTop hd₁ y.1.1 = 1 := congrArg Subtype.val y.2
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    apply LinearMap.ext
    intro f
    funext i
    have hx_f := linWreath_apply_block hd₁ x.1.1 f i
    have hy_f := linWreath_apply_block hd₁ y.1.1 f i
    rw [hx1, Equiv.Perm.one_apply] at hx_f
    rw [hy1, Equiv.Perm.one_apply] at hy_f
    rw [hx_f, hy_f]
    have hi : linWreathLocal hd₁ x.1.1 i = linWreathLocal hd₁ y.1.1 i :=
      congrArg Subtype.val (congrFun h i)
    rw [hi]
  let _ : Group.IsSolvable π_top.ker := by
    let e := MonoidHom.ofInjective hι_inj
    exact Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  exact Group.isSolvable_of_ker_le_range π_top.ker.subtype π_top.rangeRestrict (by
    intro w hw
    have hw' : w ∈ π_top.ker := congrArg Subtype.val hw
    exact ⟨⟨w, hw'⟩, rfl⟩)

/-- A subgroup `M ≤ GLE p d` admits an imprimitive block decomposition (`t ≥ 2`). -/
def HasImprimitiveDecomp {p d : ℕ} (M : Subgroup (GLE p d)) : Prop :=
  ∃ (t d₁ : ℕ), 2 ≤ t ∧ 1 ≤ d₁ ∧ t * d₁ = d ∧
    ∃ e : BlockVec p t d₁ ≃ₗ[ZMod p] Vec p d,
      ∀ g ∈ M, conjGL e.symm g ∈ linWreathSub p t d₁

/-- Structure of an imprimitive irreducible `IsMaxSolvable` subgroup `M ≤ GLE p d`:
it is conjugate by some `u_gl : GLE p d` to `linWreathProd hd₁ M_top B₀` with `M_top`
`IsMaxSolvable` and `B₀` irreducible `IsMaxSolvable`. -/
lemma imprimitive_maxSolvable_structure {p d : ℕ} (hp : p.Prime)
    (M : Subgroup (GLE p d)) (hM_max : IsMaxSolvable M) (hM_irr : IsIrreducibleSubgroup M)
    (hImp : HasImprimitiveDecomp M) :
    haveI : Fact p.Prime := ⟨hp⟩
    ∃ (t d₁ : ℕ) (ht2 : 2 ≤ t) (hd₁ : 1 ≤ d₁) (htd : t * d₁ = d)
      (u_gl : GLE p d)
      (M_top : Subgroup (Equiv.Perm (Fin t)))
      (B₀ : Subgroup (GLE p d₁)),
      IsMaxSolvable M_top ∧ IsMaxSolvable B₀ ∧ IsIrreducibleSubgroup B₀ ∧
      M = ((linWreathProd hd₁ M_top B₀).map (linWreathSub p t d₁).subtype).map
            (conjGL ((blockVecEquivVec htd).trans (unitToLinearEquiv u_gl))).toMonoidHom := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, d₁, ht2, hd₁, htd, e₀, hM_wr⟩ := hImp
  let _ : Finite (EndE p d₁) := Finite.of_equiv _ (endEEquivFun p d₁).symm
  let _ : Finite (GLE p d₁) := Finite.of_injective Units.val Units.val_injective
  let _ : Group.IsSolvable M := hM_max.1
  let ι_wr : M →* linWreathSub p t d₁ :=
    { toFun := fun g => ⟨conjGL e₀.symm g.1, hM_wr g.1 g.2⟩
      map_one' := Subtype.ext (map_one (conjGL e₀.symm))
      map_mul' := fun x y => Subtype.ext (map_mul (conjGL e₀.symm) x.1 y.1) }
  let M' : Subgroup (linWreathSub p t d₁) := ι_wr.range
  let _ : Group.IsSolvable M' :=
    Group.isSolvable_of_surjective (f := ι_wr.rangeRestrict) ι_wr.rangeRestrict_surjective
  -- `M'` acts irreducibly on `BlockVec p t d₁`
  have hM'_irr : ∀ W : Submodule (ZMod p) (BlockVec p t d₁),
      (∀ g' : M', W.map g'.1.1.1 = W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    let W_E : Submodule (ZMod p) (Vec p d) := W.map e₀.toLinearMap
    have hWE_inv : ∀ g ∈ M, W_E.map g.1 = W_E := by
      intro g hg
      have hg' := hW ⟨ι_wr ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩
      ext y
      simp only [W_E, Submodule.mem_map]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        have hmem : (conjGL e₀.symm g).1 w ∈ W := by
          rw [← hg']
          exact ⟨w, hw, rfl⟩
        refine ⟨(conjGL e₀.symm g).1 w, hmem, ?_⟩
        change e₀ (e₀.symm (g.1 (e₀ w))) = g.1 (e₀ w)
        exact e₀.apply_symm_apply _
      · rintro ⟨w, hw, rfl⟩
        rw [← hg'] at hw
        obtain ⟨w₀, hw₀, hw_eq⟩ := hw
        refine ⟨e₀ w₀, ⟨w₀, hw₀, rfl⟩, ?_⟩
        calc g.1 (e₀ w₀) = e₀ (e₀.symm (g.1 (e₀ w₀))) := (e₀.apply_symm_apply _).symm
          _ = e₀ ((conjGL e₀.symm g).1 w₀) := rfl
          _ = e₀ w := congrArg e₀ hw_eq
    rcases hM_irr W_E hWE_inv with hbot | htop
    · left
      rw [eq_bot_iff]
      intro w hw
      have h0 : e₀ w ∈ (⊥ : Submodule (ZMod p) (Vec p d)) := hbot ▸ ⟨w, hw, rfl⟩
      rw [Submodule.mem_bot] at h0 ⊢
      exact e₀.injective (h0.trans e₀.map_zero.symm)
    · right
      rw [eq_top_iff]
      intro w _
      have hm : e₀ w ∈ W_E := htop.symm ▸ Submodule.mem_top
      obtain ⟨w', hw', heq⟩ := hm
      exact (e₀.injective heq) ▸ hw'
  let i₀ : Fin t := ⟨0, by omega⟩
  -- `M'` acts transitively on `Fin t` via `linWreathTop hd₁`
  have htop_surj : ∀ i : Fin t, ∃ g' : M', linWreathTop hd₁ g'.1 i₀ = i := by
    by_contra! hnot
    obtain ⟨i_bad, hi_bad⟩ := hnot
    let top_hom : M' →* Equiv.Perm (Fin t) := (linWreathTop hd₁).comp M'.subtype
    let O : Set (Fin t) := Set.range (fun g' : M' => top_hom g' i₀)
    have hi₀_O : i₀ ∈ O := ⟨1, by change linWreathTop hd₁ 1 i₀ = i₀; rw [map_one]; rfl⟩
    have hibad_not : i_bad ∉ O := fun ⟨g', hg'⟩ => hi_bad g' hg'
    let W_O : Submodule (ZMod p) (BlockVec p t d₁) :=
      { carrier := {f | ∀ j ∉ O, f j = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun {f₁ f₂} h₁ h₂ j hj => by simp [h₁ j hj, h₂ j hj]
        smul_mem' := fun c {f} hf j hj => by simp [hf j hj] }
    have hWO_inv : ∀ g' : M', W_O.map g'.1.1.1 = W_O := by
      intro g'
      have hsub : ∀ h' : M', W_O.map h'.1.1.1 ≤ W_O := by
        rintro h' _ ⟨f, hf, rfl⟩ j hj
        let k := (top_hom h')⁻¹ j
        have hk_not : k ∉ O := by
          rintro ⟨m', hm'⟩
          dsimp only at hm'
          apply hj
          refine ⟨h' * m', ?_⟩
          change top_hom (h' * m') i₀ = j
          rw [map_mul, Equiv.Perm.mul_apply, hm']
          exact (top_hom h').apply_symm_apply j
        have hblk := linWreath_apply_block hd₁ h'.1 f k
        have hjk : linWreathTop hd₁ h'.1 k = j := (top_hom h').apply_symm_apply j
        rw [hjk, hf k hk_not, map_zero] at hblk
        exact hblk
      apply le_antisymm (hsub g')
      intro f hf
      refine ⟨(g'⁻¹).1.1.1 f, hsub g'⁻¹ ⟨f, hf, rfl⟩, ?_⟩
      change (g'.1.1.1 * (g'⁻¹).1.1.1) f = f
      have hmul : g'.1.1 * (g'⁻¹).1.1 = 1 := mul_inv_cancel g'.1.1
      rw [← Units.val_mul, hmul, Units.val_one, Module.End.one_apply]
    have hWO_ne_bot : W_O ≠ ⊥ := by
      intro hbot
      let v₀ : Vec p d₁ := Pi.single ⟨0, hd₁⟩ 1
      have hv₀_mem : inclBlock (t := t) i₀ v₀ ∈ W_O := fun j hj =>
        inclBlock_apply_ne (fun h => hj (by subst h; exact hi₀_O)) v₀
      rw [hbot, Submodule.mem_bot] at hv₀_mem
      have h1 : (1 : ZMod p) = 0 := by
        have h2 := congrFun (congrFun hv₀_mem i₀) ⟨0, hd₁⟩
        simpa [inclBlock, v₀, Pi.zero_apply] using h2
      exact one_ne_zero h1
    have hWO_ne_top : W_O ≠ ⊤ := by
      intro htop
      let v₀ : Vec p d₁ := Pi.single ⟨0, hd₁⟩ 1
      have hm : inclBlock (t := t) i_bad v₀ ∈ W_O := htop.symm ▸ Submodule.mem_top
      have h0 := hm i_bad hibad_not
      rw [inclBlock_apply_same] at h0
      have h1 : (1 : ZMod p) = 0 := by simpa [v₀] using congrFun h0 ⟨0, hd₁⟩
      exact one_ne_zero h1
    exact (hM'_irr W_O hWO_inv).elim hWO_ne_bot hWO_ne_top
  choose g'_rep hg'_rep using htop_surj
  let τ_fn (i : Fin t) : GLE p d₁ := linWreathLocal hd₁ (g'_rep i).1 i₀
  let γ : linWreathSub p t d₁ := mkLinWreath 1 τ_fn
  have hγ_top : linWreathTop hd₁ γ = 1 := linWreathTop_mk hd₁ 1 τ_fn
  have hγ_loc : ∀ i : Fin t, linWreathLocal hd₁ γ i = τ_fn i := linWreathLocal_mk hd₁ 1 τ_fn
  let Stab₀ : Subgroup M' :=
    { carrier := {x : M' | linWreathTop hd₁ x.1 i₀ = i₀}
      one_mem' := by change linWreathTop hd₁ 1 i₀ = i₀; rw [map_one]; rfl
      mul_mem' := fun {x y} hx hy => by
        change linWreathTop hd₁ (x.1 * y.1) i₀ = i₀
        rw [map_mul, Equiv.Perm.mul_apply, hy, hx]
      inv_mem' := fun {x} hx => by
        change linWreathTop hd₁ x.1⁻¹ i₀ = i₀
        rw [map_inv]
        exact (linWreathTop hd₁ x.1).symm_apply_eq.mpr hx.symm }
  let eval₀ : Stab₀ →* GLE p d₁ :=
    { toFun := fun s => linWreathLocal hd₁ s.1.1 i₀
      map_one' := linWreathLocal_one hd₁ i₀
      map_mul' := fun x y => by
        change linWreathLocal hd₁ (x.1.1 * y.1.1) i₀ = _
        rw [linWreathLocal_mul, y.2] }
  -- `eval₀.range` acts irreducibly on `Vec p d₁`!
  have heval₀_irr : IsIrreducibleSubgroup eval₀.range := by
    intro W₀ hW₀
    let W_all : Submodule (ZMod p) (BlockVec p t d₁) :=
      { carrier := {f | ∀ i : Fin t, (τ_fn i)⁻¹.1 (f i) ∈ W₀}
        zero_mem' := fun i => by simp
        add_mem' := fun {f₁ f₂} h₁ h₂ i => by
          simp only [Pi.add_apply, map_add]
          exact W₀.add_mem (h₁ i) (h₂ i)
        smul_mem' := fun c {f} hf i => by
          simp only [Pi.smul_apply, map_smul]
          exact W₀.smul_mem c (hf i) }
    have hWall_sub : ∀ g' : M', W_all.map g'.1.1.1 ≤ W_all := by
      rintro g' _ ⟨f, hf, rfl⟩ i'
      let i := (linWreathTop hd₁ g'.1)⁻¹ i'
      have hii' : linWreathTop hd₁ g'.1 i = i' := (linWreathTop hd₁ g'.1).apply_symm_apply i'
      let u : M' := (g'_rep i')⁻¹ * g' * g'_rep i
      have hu_stab : u ∈ Stab₀ := by
        change linWreathTop hd₁ ((g'_rep i').1⁻¹ * g'.1 * (g'_rep i).1) i₀ = i₀
        rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hg'_rep i, hii']
        exact (linWreathTop hd₁ (g'_rep i').1).symm_apply_eq.mpr (hg'_rep i').symm
      have hu_eq : eval₀ ⟨u, hu_stab⟩ =
          (τ_fn i')⁻¹ * linWreathLocal hd₁ g'.1 i * τ_fn i := by
        change linWreathLocal hd₁ ((g'_rep i').1⁻¹ * g'.1 * (g'_rep i).1) i₀ = _
        rw [linWreathLocal_mul, linWreathLocal_mul, hg'_rep i, linWreathLocal_inv, hii']
        have hinv_i' : (linWreathTop hd₁ (g'_rep i').1)⁻¹ i' = i₀ :=
          (linWreathTop hd₁ (g'_rep i').1).symm_apply_eq.mpr (hg'_rep i').symm
        rw [hinv_i']
      have hblk := linWreath_apply_block hd₁ g'.1 f i
      rw [hii'] at hblk
      rw [hblk]
      have hmem0 : (eval₀ ⟨u, hu_stab⟩).1 ((τ_fn i)⁻¹.1 (f i)) ∈ W₀ := by
        rw [← hW₀ (eval₀ ⟨u, hu_stab⟩) ⟨⟨u, hu_stab⟩, rfl⟩]
        exact ⟨_, hf i, rfl⟩
      have hval_eq : (eval₀ ⟨u, hu_stab⟩).1 ((τ_fn i)⁻¹.1 (f i)) =
          (τ_fn i')⁻¹.1 ((linWreathLocal hd₁ g'.1 i).1 (f i)) := by
        rw [hu_eq]
        change ((τ_fn i')⁻¹.1 * (linWreathLocal hd₁ g'.1 i).1 *
          ((τ_fn i).1 * (τ_fn i)⁻¹.1)) (f i) = _
        rw [← Units.val_mul (τ_fn i), mul_inv_cancel, Units.val_one, mul_one]
        rfl
      rwa [← hval_eq]
    have hWall_inv : ∀ g' : M', W_all.map g'.1.1.1 = W_all := by
      intro g'
      apply le_antisymm (hWall_sub g')
      intro f hf
      refine ⟨(g'⁻¹).1.1.1 f, hWall_sub g'⁻¹ ⟨f, hf, rfl⟩, ?_⟩
      change (g'.1.1.1 * (g'⁻¹).1.1.1) f = f
      have hmul : g'.1.1 * (g'⁻¹).1.1 = 1 := mul_inv_cancel g'.1.1
      rw [← Units.val_mul, hmul, Units.val_one, Module.End.one_apply]
    rcases hM'_irr W_all hWall_inv with hbot | htop
    · left
      rw [eq_bot_iff]
      intro w hw
      let f_w : BlockVec p t d₁ := inclBlock i₀ ((τ_fn i₀).1 w)
      have hfw : f_w ∈ W_all := by
        intro i
        rcases eq_or_ne i i₀ with rfl | hi
        · change (τ_fn i₀)⁻¹.1 (inclBlock i₀ ((τ_fn i₀).1 w) i₀) ∈ W₀
          rw [inclBlock_apply_same]
          change ((τ_fn i₀)⁻¹.1 * (τ_fn i₀).1) w ∈ W₀
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
          exact hw
        · change (τ_fn i)⁻¹.1 (inclBlock i₀ ((τ_fn i₀).1 w) i) ∈ W₀
          rw [inclBlock_apply_ne hi, map_zero]
          exact W₀.zero_mem
      rw [hbot, Submodule.mem_bot] at hfw
      have h1 := congrFun hfw i₀
      change inclBlock i₀ ((τ_fn i₀).1 w) i₀ = 0 at h1
      rw [inclBlock_apply_same] at h1
      have hw0 : w = 0 := by
        calc w = ((τ_fn i₀)⁻¹.1 * (τ_fn i₀).1) w := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
          _ = (τ_fn i₀)⁻¹.1 ((τ_fn i₀).1 w) := rfl
          _ = 0 := by rw [h1, map_zero]
      rw [Submodule.mem_bot]
      exact hw0
    · right
      rw [eq_top_iff]
      intro w _
      let f_w : BlockVec p t d₁ := inclBlock i₀ ((τ_fn i₀).1 w)
      have hfw : f_w ∈ W_all := htop.symm ▸ Submodule.mem_top
      have h1 := hfw i₀
      change (τ_fn i₀)⁻¹.1 (inclBlock i₀ ((τ_fn i₀).1 w) i₀) ∈ W₀ at h1
      rw [inclBlock_apply_same] at h1
      change ((τ_fn i₀)⁻¹.1 * (τ_fn i₀).1) w ∈ W₀ at h1
      rwa [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply] at h1
  obtain ⟨B₀, hL₀_le, hB₀_max⟩ := exists_le_maxSolvable eval₀.range
    (Group.isSolvable_of_surjective (f := eval₀.rangeRestrict) eval₀.rangeRestrict_surjective)
  have hB₀_irr : IsIrreducibleSubgroup B₀ := isIrreducible_mono hL₀_le heval₀_irr
  let top_hom : M' →* Equiv.Perm (Fin t) := (linWreathTop hd₁).comp M'.subtype
  obtain ⟨M_top, hMtop_le, hMtop_max⟩ := exists_le_maxSolvable top_hom.range
    (Group.isSolvable_of_surjective (f := top_hom.rangeRestrict) top_hom.rangeRestrict_surjective)
  have hconj_in_W : ∀ g' : M', γ⁻¹ * g'.1 * γ ∈ linWreathProd hd₁ M_top B₀ := by
    intro g'
    refine ⟨?_, fun i => ?_⟩
    · rw [map_mul, map_mul, map_inv, hγ_top, inv_one, one_mul, mul_one]
      exact hMtop_le ⟨g', rfl⟩
    · let i' := linWreathTop hd₁ g'.1 i
      let u : M' := (g'_rep i')⁻¹ * g' * g'_rep i
      have hu_stab : u ∈ Stab₀ := by
        change linWreathTop hd₁ ((g'_rep i').1⁻¹ * g'.1 * (g'_rep i).1) i₀ = i₀
        rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          hg'_rep i, show linWreathTop hd₁ g'.1 i = i' from rfl]
        exact (linWreathTop hd₁ (g'_rep i').1).symm_apply_eq.mpr (hg'_rep i').symm
      have hu_loc : eval₀ ⟨u, hu_stab⟩ = linWreathLocal hd₁ (γ⁻¹ * g'.1 * γ) i := by
        change linWreathLocal hd₁ ((g'_rep i').1⁻¹ * g'.1 * (g'_rep i).1) i₀ = _
        rw [linWreathLocal_mul, linWreathLocal_mul, hg'_rep i, linWreathLocal_inv,
          show linWreathTop hd₁ g'.1 i = i' from rfl]
        have hinv_i' : (linWreathTop hd₁ (g'_rep i').1)⁻¹ i' = i₀ :=
          (linWreathTop hd₁ (g'_rep i').1).symm_apply_eq.mpr (hg'_rep i').symm
        rw [hinv_i']
        rw [linWreathLocal_mul, linWreathLocal_mul, hγ_top, Equiv.Perm.one_apply,
          linWreathLocal_inv, hγ_top, inv_one, Equiv.Perm.one_apply,
          hγ_loc i, hγ_loc i']
      rw [← hu_loc]
      exact hL₀_le ⟨⟨u, hu_stab⟩, rfl⟩
  let e_base := blockVecEquivVec (p := p) htd
  let e_new : BlockVec p t d₁ ≃ₗ[ZMod p] Vec p d := (unitToLinearEquiv γ.1).trans e₀
  let u_gl : GLE p d := linearEquivToUnit (e_base.symm.trans e_new)
  have he_eq : e_base.trans (unitToLinearEquiv u_gl) = e_new := by
    apply LinearEquiv.ext
    intro f
    change e_new (e_base.symm (e_base f)) = e_new f
    rw [e_base.symm_apply_apply]
  let W := linWreathProd hd₁ M_top B₀
  let _ : Group.IsSolvable W := isSolvable_linWreathProd hd₁ M_top B₀ hMtop_max.1 hB₀_max.1
  let f_dec : W →* GLE p d :=
    (conjGL (e_base.trans (unitToLinearEquiv u_gl))).toMonoidHom.comp
      ((linWreathSub p t d₁).subtype.comp W.subtype)
  let Dec : Subgroup (GLE p d) :=
    (W.map (linWreathSub p t d₁).subtype).map
      (conjGL (e_base.trans (unitToLinearEquiv u_gl))).toMonoidHom
  have hdec_eq : Dec = f_dec.range := by
    ext x
    simp only [Dec, f_dec, Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply]
    exact ⟨fun ⟨_, ⟨w, hw, hw1⟩, hw2⟩ => ⟨⟨w, hw⟩, by rw [← hw2, ← hw1]; rfl⟩,
      fun ⟨w, hw⟩ => ⟨w.1.1, ⟨w.1, w.2, rfl⟩, hw⟩⟩
  have hdec_sol : Group.IsSolvable Dec := by
    rw [hdec_eq]
    exact Group.isSolvable_of_surjective (f := f_dec.rangeRestrict) f_dec.rangeRestrict_surjective
  have hM_le_Dec : M ≤ Dec := by
    intro g hg
    dsimp only [Dec]
    rw [he_eq]
    let g' : M' := ⟨ι_wr ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩
    have hw : γ⁻¹ * g'.1 * γ ∈ W := hconj_in_W g'
    refine ⟨(γ⁻¹ * g'.1 * γ).1, ⟨γ⁻¹ * g'.1 * γ, hw, rfl⟩, ?_⟩
    apply Units.ext
    apply LinearMap.ext
    intro v
    change e₀ (γ.1.1 (γ⁻¹.1.1 (e₀.symm (g.1 (e₀ (γ.1.1 (γ⁻¹.1.1 (e₀.symm v)))))))) = g.1 v
    have hγ_cancel : ∀ x : BlockVec p t d₁, γ.1.1 (γ⁻¹.1.1 x) = x := fun x => by
      change (γ.1.1 * (γ.1)⁻¹.1) x = x
      rw [← Units.val_mul γ.1 (γ.1)⁻¹, mul_inv_cancel, Units.val_one, Module.End.one_apply]
    rw [hγ_cancel, e₀.apply_symm_apply, hγ_cancel, e₀.apply_symm_apply]
  exact ⟨t, d₁, ht2, hd₁, htd, u_gl, M_top, B₀, hMtop_max, hB₀_max, hB₀_irr,
    (hM_max.2 Dec hdec_sol hM_le_Dec).symm⟩

/-- Imprimitive order and count bounds for `IsMaxSolvable` irreducible subgroups of `GLE p d`. -/
theorem imprimitive_order_and_count {p d D₁ : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (hD₁ : 408 ≤ D₁)
    (ih_ord : ∀ d₁ < d, 1 ≤ d₁ → ∀ H : Subgroup (GLE p d₁),
      IsMaxSolvable H → IsIrreducibleSubgroup H →
      32 * Nat.card H ≤ 32 ^ (11 * d₁) * p ^ (2 * d₁))
    (ih_cnt : ∀ d₁ < d, 1 ≤ d₁ →
      Nat.card {H : Subgroup (GLE p d₁) // IsMaxSolvable H ∧ IsIrreducibleSubgroup H} ≤
        p ^ (D₁ * d₁ ^ 2)) :
    (∀ M : Subgroup (GLE p d), IsMaxSolvable M → IsIrreducibleSubgroup M →
      HasImprimitiveDecomp M → 32 * Nat.card M ≤ 32 ^ (11 * d) * p ^ (2 * d)) ∧
    Nat.card {M : Subgroup (GLE p d) //
      IsMaxSolvable M ∧ IsIrreducibleSubgroup M ∧ HasImprimitiveDecomp M} * 2 ≤
      p ^ (D₁ * d ^ 2) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · -- Part 1: Order bound
    intro M hM_max hM_irr hImp
    obtain ⟨t, d₁, ht2, hd₁, htd, u_gl, M_top, B₀, hMtop_max, hB₀_max, hB₀_irr, hM_eq⟩ :=
      imprimitive_maxSolvable_structure hp M hM_max hM_irr hImp
    have hd₁_lt : d₁ < d := by rw [← htd]; nlinarith
    have hB₀_ord : 32 * Nat.card B₀ ≤ 32 ^ (11 * d₁) * p ^ (2 * d₁) :=
      ih_ord d₁ hd₁_lt hd₁ B₀ hB₀_max hB₀_irr
    have hB₀_div : Nat.card B₀ ≤ 32 ^ (11 * d₁ - 1) * p ^ (2 * d₁) := by
      have hexp : 32 ^ (11 * d₁) * p ^ (2 * d₁) = 32 * (32 ^ (11 * d₁ - 1) * p ^ (2 * d₁)) := by
        rw [← mul_assoc]
        congr 1
        conv_lhs => rw [show 11 * d₁ = 1 + (11 * d₁ - 1) by omega, pow_add, pow_one]
      rw [hexp] at hB₀_ord
      exact Nat.le_of_mul_le_mul_left hB₀_ord (by decide)
    have hMtop_ord : Nat.card M_top ≤ 32 ^ (t - 1) :=
      solvable_perm_card_le t (by omega) M_top hMtop_max.1
    -- `Nat.card M ≤ Nat.card (linWreathProd hd₁ M_top B₀) = Nat.card M_top * (Nat.card B₀) ^ t`
    let e_full := (blockVecEquivVec (p := p) htd).trans (unitToLinearEquiv u_gl)
    let W := linWreathProd hd₁ M_top B₀
    let f_surj : W → M := fun w =>
      ⟨conjGL e_full w.1.1, by
        rw [hM_eq]
        exact ⟨w.1.1, ⟨w.1, w.2, rfl⟩, rfl⟩⟩
    have hf_surj : Function.Surjective f_surj := by
      rintro ⟨g, hg⟩
      rw [hM_eq] at hg
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hg
      exact ⟨⟨w, hw⟩, rfl⟩
    let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
    let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
    let _ : Finite (EndE p d₁) := Finite.of_equiv _ (endEEquivFun p d₁).symm
    let _ : Finite (GLE p d₁) := Finite.of_injective Units.val Units.val_injective
    let _ : Finite W := Finite.of_equiv _ (linWreathProdEquiv hd₁ M_top B₀)
    have hM_le_W : Nat.card M ≤ Nat.card M_top * (Nat.card B₀) ^ t := by
      let _ : Fintype W := Fintype.ofFinite W
      let _ : Fintype M := Fintype.ofFinite M
      calc Nat.card M = Fintype.card M := Nat.card_eq_fintype_card
        _ ≤ Fintype.card W := Fintype.card_le_of_surjective f_surj hf_surj
        _ = Nat.card W := Nat.card_eq_fintype_card.symm
        _ = Nat.card M_top * (Nat.card B₀) ^ t := card_linWreathProd hd₁ M_top B₀
    calc 32 * Nat.card M
        ≤ 32 * (Nat.card M_top * (Nat.card B₀) ^ t) := Nat.mul_le_mul_left 32 hM_le_W
      _ ≤ 32 * (32 ^ (t - 1) * (32 ^ (11 * d₁ - 1) * p ^ (2 * d₁)) ^ t) :=
          Nat.mul_le_mul_left 32 (Nat.mul_le_mul hMtop_ord (Nat.pow_le_pow_left hB₀_div t))
      _ = (32 ^ 1 * 32 ^ (t - 1) * 32 ^ ((11 * d₁ - 1) * t)) * p ^ (2 * d₁ * t) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, pow_one]
          ring
      _ = 32 ^ (1 + (t - 1) + (11 * d₁ - 1) * t) * p ^ (2 * (t * d₁)) := by
          rw [← pow_add, ← pow_add]
          congr 2
          ring
      _ = 32 ^ (11 * d) * p ^ (2 * d) := by
          have hexp1 : 1 + (t - 1) + (11 * d₁ - 1) * t = 11 * d := by
            rw [Nat.sub_one_mul]
            have h11 : 11 * d₁ * t = 11 * (t * d₁) := by ring
            rw [h11, htd]
            have ht_le : t ≤ 11 * d := by rw [← htd]; nlinarith
            omega
          rw [hexp1, htd]
  · -- Part 2: Count bound
    let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
    let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
    let _ : Finite (Subgroup (GLE p d)) :=
      Finite.of_injective (fun H : Subgroup (GLE p d) => (H : Set (GLE p d))) SetLike.coe_injective
    let Dom := {M : Subgroup (GLE p d) //
      IsMaxSolvable M ∧ IsIrreducibleSubgroup M ∧ HasImprimitiveDecomp M}
    let _ : Finite Dom := Finite.of_injective Subtype.val Subtype.val_injective
    by_cases hDom : Nonempty Dom
    · let Factor := {td₁ : ℕ × ℕ // 2 ≤ td₁.1 ∧ 1 ≤ td₁.2 ∧ td₁.1 * td₁.2 = d}
      let _ : Finite Factor := Finite.of_injective
        (fun td₁ : Factor => (⟨td₁.1.1, by have := td₁.2.2.2; nlinarith [td₁.2.2.1]⟩ : Fin (d + 1)))
        (fun a b h => by
          have h1 : a.1.1 = b.1.1 := congrArg Fin.val h
          have h2 : a.1.2 = b.1.2 := by
            have ha := a.2.2.2; have hb := b.2.2.2; rw [h1] at ha; nlinarith [b.2.1]
          exact Subtype.ext (Prod.ext h1 h2))
      let _ : ∀ t, Finite {G : Subgroup (Equiv.Perm (Fin t)) // IsMaxSolvable G} := fun t => by
        let _ : Finite (Subgroup (Equiv.Perm (Fin t))) :=
          Finite.of_injective
            (fun H : Subgroup (Equiv.Perm (Fin t)) => (H : Set (Equiv.Perm (Fin t))))
            SetLike.coe_injective
        exact Finite.of_injective Subtype.val Subtype.val_injective
      let _ : ∀ d₁, Finite {H : Subgroup (GLE p d₁) // IsMaxSolvable H ∧ IsIrreducibleSubgroup H} :=
        fun d₁ => by
          let _ : Finite (EndE p d₁) := Finite.of_equiv _ (endEEquivFun p d₁).symm
          let _ : Finite (GLE p d₁) := Finite.of_injective Units.val Units.val_injective
          let _ : Finite (Subgroup (GLE p d₁)) :=
            Finite.of_injective (fun H : Subgroup (GLE p d₁) => (H : Set (GLE p d₁)))
              SetLike.coe_injective
          exact Finite.of_injective Subtype.val Subtype.val_injective
      let Code := Σ td₁ : Factor,
        GLE p d ×
        {M_top : Subgroup (Equiv.Perm (Fin td₁.1.1)) // IsMaxSolvable M_top} ×
        {B₀ : Subgroup (GLE p td₁.1.2) // IsMaxSolvable B₀ ∧ IsIrreducibleSubgroup B₀}
      let _ : Finite Code := Finite.instSigma
      let decode (c : Code) : Subgroup (GLE p d) :=
        ((linWreathProd c.1.2.2.1 c.2.2.1.1 c.2.2.2.1).map
          (linWreathSub p c.1.1.1 c.1.1.2).subtype).map
          (conjGL ((blockVecEquivVec c.1.2.2.2).trans (unitToLinearEquiv c.2.1))).toMonoidHom
      have hex_code : ∀ m : Dom, ∃ c : Code, m.1 = decode c := by
        intro m
        obtain ⟨t, d₁, ht2, hd₁, htd, u_gl, M_top, B₀, hMt, hB₀m, hB₀i, heq⟩ :=
          imprimitive_maxSolvable_structure hp m.1 m.2.1 m.2.2.1 m.2.2.2
        exact ⟨⟨⟨(t, d₁), ht2, hd₁, htd⟩, (u_gl, ⟨M_top, hMt⟩, ⟨B₀, hB₀m, hB₀i⟩)⟩, heq⟩
      choose enc henc using hex_code
      have henc_inj : Function.Injective enc := fun x y h =>
        Subtype.ext ((henc x).trans (by rw [h]; exact (henc y).symm))
      obtain ⟨m_wit⟩ := hDom
      have hd2 : 2 ≤ d := by
        let c := enc m_wit
        have := c.1.2.1; have := c.1.2.2.1; have := c.1.2.2.2
        nlinarith
      have hFactor_le : Nat.card Factor ≤ p ^ (d ^ 2) := by
        have hinj : Function.Injective
            (fun td₁ : Factor =>
              (⟨td₁.1.1, by have := td₁.2.2.2; nlinarith [td₁.2.2.1]⟩ : Fin (d + 1))) := by
          intro a b h
          have h1 : a.1.1 = b.1.1 := congrArg Fin.val h
          have h2 : a.1.2 = b.1.2 := by
            have ha := a.2.2.2; have hb := b.2.2.2; rw [h1] at ha; nlinarith [b.2.1]
          exact Subtype.ext (Prod.ext h1 h2)
        calc Nat.card Factor ≤ Nat.card (Fin (d + 1)) := Nat.card_le_card_of_injective _ hinj
          _ = d + 1 := Nat.card_fin (d + 1)
          _ ≤ 2 ^ (d ^ 2) := by
              have h1 : d + 1 ≤ d ^ 2 := by nlinarith
              exact h1.trans (d ^ 2).lt_two_pow_self.le
          _ ≤ p ^ (d ^ 2) := Nat.pow_le_pow_left hp.two_le _
      have hfib : ∀ td₁ : Factor,
          Nat.card (GLE p d ×
            {M_top : Subgroup (Equiv.Perm (Fin td₁.1.1)) // IsMaxSolvable M_top} ×
            {B₀ : Subgroup (GLE p td₁.1.2) // IsMaxSolvable B₀ ∧ IsIrreducibleSubgroup B₀}) ≤
          p ^ (d ^ 2 + 100 * (d ^ 2 - 1) + D₁ * (d ^ 2 / 4)) := by
        intro ⟨⟨t, d₁⟩, ht2, hd₁, htd⟩
        rw [Nat.card_prod, Nat.card_prod]
        have h1 : Nat.card (GLE p d) ≤ p ^ (d ^ 2) := card_gle_le
        have ht_le_d : t ≤ d := by rw [← htd]; nlinarith
        have h2 : Nat.card {M_top : Subgroup (Equiv.Perm (Fin t)) // IsMaxSolvable M_top} ≤
            p ^ (100 * (d ^ 2 - 1)) := by
          calc Nat.card _ ≤ 2 ^ (100 * (t ^ 2 - 1)) := maxSolvable_perm_count_le t (by omega)
            _ ≤ p ^ (100 * (t ^ 2 - 1)) := Nat.pow_le_pow_left hp.two_le _
            _ ≤ p ^ (100 * (d ^ 2 - 1)) := by
                apply Nat.pow_le_pow_right hp.pos
                have htsq : t ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left ht_le_d 2
                omega
        have hd₁_lt : d₁ < d := by rw [← htd]; nlinarith
        have h4d1 : 4 * d₁ ^ 2 ≤ d ^ 2 := by
          have h2d1 : 2 * d₁ ≤ d := by rw [← htd]; nlinarith
          nlinarith
        have hd1_div : d₁ ^ 2 ≤ d ^ 2 / 4 := by omega
        have h3 : Nat.card {B₀ : Subgroup (GLE p d₁) //
            IsMaxSolvable B₀ ∧ IsIrreducibleSubgroup B₀} ≤ p ^ (D₁ * (d ^ 2 / 4)) :=
          (ih_cnt d₁ hd₁_lt hd₁).trans
            (Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left D₁ hd1_div))
        calc Nat.card (GLE p d) * (Nat.card _ * Nat.card _)
            ≤ p ^ (d ^ 2) * (p ^ (100 * (d ^ 2 - 1)) * p ^ (D₁ * (d ^ 2 / 4))) :=
              Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
          _ = p ^ (d ^ 2 + 100 * (d ^ 2 - 1) + D₁ * (d ^ 2 / 4)) := by
              rw [← pow_add, ← pow_add, add_assoc]
      calc Nat.card Dom * 2
          ≤ Nat.card Code * p := Nat.mul_le_mul
            (Nat.card_le_card_of_injective enc henc_inj) hp.two_le
        _ ≤ (Nat.card Factor * p ^ (d ^ 2 + 100 * (d ^ 2 - 1) + D₁ * (d ^ 2 / 4))) * p :=
            Nat.mul_le_mul_right p (card_sigma_le_mul _ hfib)
        _ ≤ (p ^ (d ^ 2) * p ^ (d ^ 2 + 100 * (d ^ 2 - 1) + D₁ * (d ^ 2 / 4))) * p ^ 1 := by
            rw [pow_one]
            exact Nat.mul_le_mul_right p (Nat.mul_le_mul_right _ hFactor_le)
        _ = p ^ (d ^ 2 + (d ^ 2 + 100 * (d ^ 2 - 1) + D₁ * (d ^ 2 / 4)) + 1) := by
            rw [← pow_add, ← pow_add]
        _ ≤ p ^ (D₁ * d ^ 2) := by
            apply Nat.pow_le_pow_right hp.pos
            have hd_sq4 : 4 ≤ d ^ 2 := by nlinarith
            have hsub1 : d ^ 2 - 1 + 1 = d ^ 2 := by omega
            have hle4 : (d ^ 2 / 4) * 4 ≤ d ^ 2 := Nat.div_mul_le_self (d ^ 2) 4
            nlinarith
    · rw [not_nonempty_iff] at hDom
      have hc : Nat.card Dom = 0 := (@Nat.card_eq_zero Dom).mpr (Or.inl hDom)
      rw [hc, zero_mul]
      exact Nat.zero_le _

/- ### Clifford's Theorem via enveloping subalgebra `EnvAlg N ≤ EndE p d` -/

def EnvAlg {p d : ℕ} (N : Subgroup (GLE p d)) : Subalgebra (ZMod p) (EndE p d) :=
  Algebra.adjoin (ZMod p) (Units.val '' (N : Set (GLE p d)))

instance instRingEnvAlg {p d : ℕ} (N : Subgroup (GLE p d)) : Ring (EnvAlg N) :=
  Subalgebra.toRing (EnvAlg N)

lemma unit_val_mem_envAlg {p d : ℕ} {N : Subgroup (GLE p d)} {n : GLE p d} (hn : n ∈ N) :
    n.1 ∈ EnvAlg N :=
  Algebra.subset_adjoin ⟨n, hn, rfl⟩

lemma conj_mem_envAlg {p d : ℕ} {M N : Subgroup (GLE p d)}
    (hN_norm : ∀ n ∈ N, ∀ g ∈ M, g * n * g⁻¹ ∈ N)
    {g : GLE p d} (hg : g ∈ M) {r : EndE p d} (hr : r ∈ EnvAlg N) :
    g.1 * r * g⁻¹.1 ∈ EnvAlg N := by
  let conjHom : EndE p d →ₐ[ZMod p] EndE p d :=
    { toFun := fun x => g.1 * x * g⁻¹.1
      map_one' := by rw [mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      map_mul' := fun x y => by
        calc g.1 * (x * y) * g⁻¹.1
            = g.1 * x * (g⁻¹.1 * g.1) * y * g⁻¹.1 := by
                rw [← Units.val_mul g⁻¹ g, inv_mul_cancel, Units.val_one, mul_one]
                simp only [mul_assoc]
          _ = (g.1 * x * g⁻¹.1) * (g.1 * y * g⁻¹.1) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun x y => by rw [mul_add, add_mul]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
          mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one] }
  have hle : EnvAlg N ≤ (EnvAlg N).comap conjHom := by
    apply Algebra.adjoin_le
    rintro _ ⟨n, hn, rfl⟩
    exact unit_val_mem_envAlg (hN_norm n hn g hg)
  exact hle hr

def envAlgMapSub {p d : ℕ} {M N : Subgroup (GLE p d)}
    (hN_norm : ∀ n ∈ N, ∀ g ∈ M, g * n * g⁻¹ ∈ N)
    (g : GLE p d) (hg : g ∈ M) (W : Submodule (EnvAlg N) (Vec p d)) :
    Submodule (EnvAlg N) (Vec p d) where
  carrier := {v : Vec p d | g⁻¹.1 v ∈ W}
  zero_mem' := by
    change g⁻¹.1 0 ∈ W
    rw [map_zero]
    exact W.zero_mem
  add_mem' := fun {x y} hx hy => by
    change g⁻¹.1 (x + y) ∈ W
    rw [map_add]
    exact W.add_mem hx hy
  smul_mem' := fun r {x} hx => by
    let r' : EnvAlg N := ⟨g⁻¹.1 * r.1 * g.1, conj_mem_envAlg hN_norm (M.inv_mem hg) r.2⟩
    have heq : g⁻¹.1 (r • x) = r' • (g⁻¹.1 x) := by
      change (g⁻¹.1 * r.1) x = (g⁻¹.1 * r.1 * (g.1 * g⁻¹.1)) x
      rw [← Units.val_mul g g⁻¹, mul_inv_cancel, Units.val_one, mul_one]
    change g⁻¹.1 (r • x) ∈ W
    rw [heq]
    exact W.smul_mem r' hx

def envAlgOrderIsoSub {p d : ℕ} {M N : Subgroup (GLE p d)}
    (hN_norm : ∀ n ∈ N, ∀ g ∈ M, g * n * g⁻¹ ∈ N)
    (g : GLE p d) (hg : g ∈ M) :
    Submodule (EnvAlg N) (Vec p d) ≃o Submodule (EnvAlg N) (Vec p d) where
  toFun := envAlgMapSub hN_norm g hg
  invFun := envAlgMapSub hN_norm g⁻¹ (M.inv_mem hg)
  left_inv W := by
    ext v
    change (g⁻¹.1 * g⁻¹⁻¹.1) v ∈ W ↔ v ∈ W
    rw [inv_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
  right_inv W := by
    ext v
    change (g⁻¹⁻¹.1 * g⁻¹.1) v ∈ W ↔ v ∈ W
    rw [inv_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]
  map_rel_iff' := fun {U V} => ⟨fun h v hv => by
    have h1 : g.1 v ∈ envAlgMapSub hN_norm g hg U := by
      change (g⁻¹.1 * g.1) v ∈ U
      rwa [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
    have h2 : g⁻¹.1 (g.1 v) ∈ V := h h1
    change (g⁻¹.1 * g.1) v ∈ V at h2
    rwa [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply] at h2,
    fun h v hv => h hv⟩

lemma envAlgConjLinearEquiv {p d : ℕ} {M N : Subgroup (GLE p d)}
    (hN_norm : ∀ n ∈ N, ∀ g ∈ M, g * n * g⁻¹ ∈ N)
    (g : GLE p d) (hg : g ∈ M) (U V : Submodule (EnvAlg N) (Vec p d))
    (hUV : Nonempty (U ≃ₗ[EnvAlg N] V)) :
    Nonempty (envAlgOrderIsoSub hN_norm g hg U ≃ₗ[EnvAlg N] envAlgOrderIsoSub hN_norm g hg V) := by
  obtain ⟨φ⟩ := hUV
  let fwd (x : envAlgOrderIsoSub hN_norm g hg U) : envAlgOrderIsoSub hN_norm g hg V :=
    ⟨g.1 (φ ⟨g⁻¹.1 x.1, x.2⟩).1, by
      change (g⁻¹.1 * g.1) (φ ⟨g⁻¹.1 x.1, x.2⟩).1 ∈ V
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
      exact (φ ⟨g⁻¹.1 x.1, x.2⟩).2⟩
  let bwd (y : envAlgOrderIsoSub hN_norm g hg V) : envAlgOrderIsoSub hN_norm g hg U :=
    ⟨g.1 (φ.symm ⟨g⁻¹.1 y.1, y.2⟩).1, by
      change (g⁻¹.1 * g.1) (φ.symm ⟨g⁻¹.1 y.1, y.2⟩).1 ∈ U
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
      exact (φ.symm ⟨g⁻¹.1 y.1, y.2⟩).2⟩
  refine ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := fun x => by
      apply Subtype.ext
      have h1 : (⟨g⁻¹.1 (fwd x).1, (fwd x).2⟩ : V) = φ ⟨g⁻¹.1 x.1, x.2⟩ := by
        apply Subtype.ext
        change (g⁻¹.1 * g.1) _ = _
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
      change g.1 (φ.symm ⟨g⁻¹.1 (fwd x).1, (fwd x).2⟩).1 = x.1
      rw [h1, φ.symm_apply_apply]
      change (g.1 * g⁻¹.1) x.1 = x.1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]
    right_inv := fun y => by
      apply Subtype.ext
      have h1 : (⟨g⁻¹.1 (bwd y).1, (bwd y).2⟩ : U) = φ.symm ⟨g⁻¹.1 y.1, y.2⟩ := by
        apply Subtype.ext
        change (g⁻¹.1 * g.1) _ = _
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
      change g.1 (φ ⟨g⁻¹.1 (bwd y).1, (bwd y).2⟩).1 = y.1
      rw [h1, φ.apply_symm_apply]
      change (g.1 * g⁻¹.1) y.1 = y.1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]
    map_add' := fun x₁ x₂ => by
      apply Subtype.ext
      have hadd : (⟨g⁻¹.1 (x₁ + x₂).1, (x₁ + x₂).2⟩ : U) =
          ⟨g⁻¹.1 x₁.1, x₁.2⟩ + ⟨g⁻¹.1 x₂.1, x₂.2⟩ :=
        Subtype.ext (map_add g⁻¹.1 x₁.1 x₂.1)
      change g.1 (φ ⟨g⁻¹.1 (x₁ + x₂).1, (x₁ + x₂).2⟩).1 =
        g.1 (φ ⟨g⁻¹.1 x₁.1, x₁.2⟩).1 + g.1 (φ ⟨g⁻¹.1 x₂.1, x₂.2⟩).1
      rw [hadd, map_add]
      exact map_add g.1 _ _
    map_smul' := fun r x => by
      apply Subtype.ext
      let r' : EnvAlg N := ⟨g⁻¹.1 * r.1 * g.1, conj_mem_envAlg hN_norm (M.inv_mem hg) r.2⟩
      have hsm : (⟨g⁻¹.1 (r • x).1, (r • x).2⟩ : U) = r' • ⟨g⁻¹.1 x.1, x.2⟩ := by
        apply Subtype.ext
        change (g⁻¹.1 * r.1) x.1 = (g⁻¹.1 * r.1 * (g.1 * g⁻¹.1)) x.1
        rw [← Units.val_mul g g⁻¹, mul_inv_cancel, Units.val_one, mul_one]
      change g.1 (φ ⟨g⁻¹.1 (r • x).1, (r • x).2⟩).1 = r.1 (g.1 (φ ⟨g⁻¹.1 x.1, x.2⟩).1)
      rw [hsm, φ.map_smul]
      change (g.1 * g⁻¹.1 * r.1 * g.1) (φ ⟨g⁻¹.1 x.1, x.2⟩).1 =
        (r.1 * g.1) (φ ⟨g⁻¹.1 x.1, x.2⟩).1
      rw [← Units.val_mul g g⁻¹, mul_inv_cancel, Units.val_one, one_mul] }⟩

lemma envAlgMap_isotypic {p d : ℕ} {M N : Subgroup (GLE p d)}
    (hN_norm : ∀ n ∈ N, ∀ g ∈ M, g * n * g⁻¹ ∈ N)
    (g : M) (S : Submodule (EnvAlg N) (Vec p d)) [IsSimpleModule (EnvAlg N) S] :
    envAlgOrderIsoSub hN_norm g.1 g.2 (isotypicComponent (EnvAlg N) (Vec p d) S) =
      isotypicComponent (EnvAlg N) (Vec p d) (envAlgOrderIsoSub hN_norm g.1 g.2 S) := by
  change envAlgOrderIsoSub hN_norm g.1 g.2
      (sSup {m : Submodule (EnvAlg N) (Vec p d) | Nonempty (m ≃ₗ[EnvAlg N] S)}) =
    sSup {m : Submodule (EnvAlg N) (Vec p d) |
      Nonempty (m ≃ₗ[EnvAlg N] envAlgOrderIsoSub hN_norm g.1 g.2 S)}
  apply le_antisymm
  · rw [← (envAlgOrderIsoSub hN_norm g.1 g.2).le_symm_apply]
    refine sSup_le fun u hu => ?_
    rw [(envAlgOrderIsoSub hN_norm g.1 g.2).le_symm_apply]
    exact le_sSup (envAlgConjLinearEquiv hN_norm g.1 g.2 u S hu)
  · refine sSup_le fun m hm => ?_
    rw [← (envAlgOrderIsoSub hN_norm g.1 g.2).symm_apply_le]
    have h1 := envAlgConjLinearEquiv hN_norm g.1⁻¹ (M.inv_mem g.2) m
      (envAlgOrderIsoSub hN_norm g.1 g.2 S) hm
    have hsymm_S : envAlgOrderIsoSub hN_norm g.1⁻¹ (M.inv_mem g.2)
        (envAlgOrderIsoSub hN_norm g.1 g.2 S) = S :=
      (envAlgOrderIsoSub hN_norm g.1 g.2).left_inv S
    rw [hsymm_S] at h1
    exact le_sSup h1

lemma exists_simple_envAlg_submodule {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (N : Subgroup (GLE p d)) :
    ∃ S₀ : Submodule (EnvAlg N) (Vec p d),
      IsAtom S₀ ∧ IsSimpleModule (EnvAlg N) S₀ := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let R_N := EnvAlg N
  let _ : Finite (Submodule R_N (Vec p d)) :=
    Finite.of_injective (fun W : Submodule R_N (Vec p d) => (W : Set (Vec p d))) SetLike.coe_injective
  let _ : Fintype (Submodule R_N (Vec p d)) := Fintype.ofFinite _
  have htop_ne_bot : (⊤ : Submodule R_N (Vec p d)) ≠ ⊥ := by
    intro h
    let v₀ : Vec p d := Pi.single ⟨0, hd⟩ 1
    have hm : v₀ ∈ (⊥ : Submodule R_N (Vec p d)) := h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hm
    have h1 : (1 : ZMod p) = 0 := by simpa [v₀, Pi.zero_apply] using congrFun hm ⟨0, hd⟩
    exact one_ne_zero h1
  let Nonz : Set (Submodule R_N (Vec p d)) := {W | W ≠ ⊥}
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ :=
    Finset.exists_min_image Nonz.toFinset (fun W : Submodule R_N (Vec p d) => Nat.card W)
      ((Set.toFinset_nonempty).mpr ⟨⊤, htop_ne_bot⟩)
  have hS₀_ne : S₀ ≠ ⊥ := (Set.mem_toFinset (s := Nonz)).mp hS₀_mem
  have hS₀_atom : IsAtom S₀ := ⟨hS₀_ne, fun B hB => by
    by_contra hBn
    have hB_in : B ∈ Nonz.toFinset := (Set.mem_toFinset (s := Nonz)).mpr hBn
    have hcard_ge : Nat.card S₀ ≤ Nat.card B := hS₀_min B hB_in
    let inc_B : B → S₀ := fun b => ⟨b.1, hB.le b.2⟩
    have hinc_inj : Function.Injective inc_B := by
      intro a b h
      apply Subtype.ext
      exact congrArg (Subtype.val : S₀ → Vec p d) h
    let _ : Fintype B := Fintype.ofFinite B
    let _ : Fintype S₀ := Fintype.ofFinite S₀
    have hbij : Function.Bijective inc_B := (Fintype.bijective_iff_injective_and_card inc_B).mpr
      ⟨hinc_inj, le_antisymm (Fintype.card_le_of_injective inc_B hinc_inj)
        (by rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card])⟩
    apply hB.ne
    apply le_antisymm hB.le
    intro x hx
    obtain ⟨b, hb⟩ := hbij.2 ⟨x, hx⟩
    have hbx : b.1 = x := congrArg Subtype.val hb
    rw [← hbx]
    exact b.2⟩
  exact ⟨S₀, hS₀_atom, isSimpleModule_iff_isAtom.mpr hS₀_atom⟩

theorem clifford_semisimple {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (M : Subgroup (GLE p d)) (hM_irr : IsIrreducibleSubgroup M)
    (N : Subgroup (GLE p d)) (hN_norm : ∀ n ∈ N, ∀ g ∈ M, g * n * g⁻¹ ∈ N) :
    ∃ S₀ : Submodule (EnvAlg N) (Vec p d),
      IsSimpleModule (EnvAlg N) S₀ ∧
      sSup (Set.range fun g : M => envAlgOrderIsoSub hN_norm g.1 g.2 S₀) = ⊤ ∧
      IsSemisimpleModule (EnvAlg N) (Vec p d) := by
  obtain ⟨S₀, hS₀_atom, hS₀_simple⟩ := exists_simple_envAlg_submodule hp hd N
  let e (g : M) : Submodule (EnvAlg N) (Vec p d) ≃o Submodule (EnvAlg N) (Vec p d) :=
    envAlgOrderIsoSub hN_norm g.1 g.2
  have hS_g_simple : ∀ g : M, IsSimpleModule (EnvAlg N) (e g S₀) := fun g =>
    isSimpleModule_iff_isAtom.mpr (((e g).isAtom_iff (a := S₀)).mpr hS₀_atom)
  have hcomp : ∀ g m : M, e g (e m S₀) = e (g * m) S₀ := by
    intro g m
    ext v
    change m.1⁻¹.1 (g.1⁻¹.1 v) ∈ S₀ ↔ (g.1 * m.1)⁻¹.1 v ∈ S₀
    rw [mul_inv_rev]
    rfl
  let W_sup : Submodule (EnvAlg N) (Vec p d) := sSup (Set.range fun g : M => e g S₀)
  have hWsup_ne_bot : W_sup ≠ ⊥ := by
    intro hbot
    have hmem1 : e 1 S₀ ∈ Set.range (fun g : M => e g S₀) := ⟨1, rfl⟩
    have hle : e 1 S₀ ≤ ⊥ := (le_sSup hmem1).trans hbot.le
    have heq1 : e 1 S₀ = S₀ := by
      ext v
      change (1 : GLE p d)⁻¹.1 v ∈ S₀ ↔ v ∈ S₀
      simp
    exact hS₀_atom.1 (le_bot_iff.mp (heq1 ▸ hle))
  let W_vec : Submodule (ZMod p) (Vec p d) := W_sup.restrictScalars (ZMod p)
  have hWvec_inv : ∀ g ∈ M, W_vec.map g.1 = W_vec := by
    intro g hg
    let gM : M := ⟨g, hg⟩
    have hmap_Wsup : e gM W_sup = W_sup := by
      apply le_antisymm
      · rw [← (e gM).le_symm_apply]
        refine sSup_le ?_
        rintro _ ⟨m, rfl⟩
        rw [(e gM).le_symm_apply, hcomp gM m]
        exact le_sSup ⟨gM * m, rfl⟩
      · refine sSup_le ?_
        rintro _ ⟨m, rfl⟩
        rw [← (e gM).symm_apply_le]
        have hinv : (e gM).symm (e m S₀) = e (gM⁻¹ * m) S₀ := by
          apply (e gM).injective
          rw [(e gM).apply_symm_apply, hcomp gM (gM⁻¹ * m), mul_inv_cancel_left]
        rw [hinv]
        exact le_sSup ⟨gM⁻¹ * m, rfl⟩
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      change g.1 v ∈ W_sup
      rw [← hmap_Wsup]
      change (g⁻¹.1 * g.1) v ∈ W_sup
      rwa [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
    · intro hy
      change y ∈ W_sup at hy
      rw [← hmap_Wsup] at hy
      refine ⟨g⁻¹.1 y, hy, ?_⟩
      change (g.1 * g⁻¹.1) y = y
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]
  have hWvec_ne_bot : W_vec ≠ ⊥ := by
    intro hbot
    apply hWsup_ne_bot
    rw [eq_bot_iff]
    intro v hv
    have hm : v ∈ W_vec := hv
    rw [hbot, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact hm
  have hWvec_top : W_vec = ⊤ := (hM_irr W_vec hWvec_inv).resolve_left hWvec_ne_bot
  have hWsup_top : W_sup = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hm : v ∈ W_vec := hWvec_top.symm ▸ Submodule.mem_top
    exact hm
  have hiSup_top : (⨆ g : M, e g S₀) = ⊤ := by
    rw [← sSup_range]
    exact hWsup_top
  let hSS : IsSemisimpleModule (EnvAlg N) (Vec p d) :=
    isSemisimpleModule_of_isSemisimpleModule_submodule'
      (fun g : M => by have := hS_g_simple g; infer_instance) hiSup_top
  exact ⟨S₀, hS₀_simple, hWsup_top, hSS⟩

set_option maxHeartbeats 600000 in
theorem clifford_isotypic_of_not_imprimitive {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (M : Subgroup (GLE p d)) (hM_irr : IsIrreducibleSubgroup M)
    (hNotImp : ¬ HasImprimitiveDecomp M)
    (N : Subgroup (GLE p d))
    (hN_norm : ∀ n ∈ N, ∀ g ∈ M, g * n * g⁻¹ ∈ N) :
    IsSemisimpleModule (EnvAlg N) (Vec p d) ∧
    IsIsotypic (EnvAlg N) (Vec p d) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let R_N := EnvAlg N
  obtain ⟨S₀, hS₀_simple, hWsup_top, hSS⟩ := clifford_semisimple hp hd M hM_irr N hN_norm
  let _ : IsSemisimpleModule R_N (Vec p d) := hSS
  refine ⟨hSS, ?_⟩
  let s_range : Set (Submodule R_N (Vec p d)) :=
    Set.range (fun g : M => envAlgOrderIsoSub hN_norm g.1 g.2 S₀)
  have hs_range_simple : ∀ m : s_range, IsSimpleModule R_N m.1 := by
    rintro ⟨_, g, rfl⟩
    exact isSimpleModule_iff_isAtom.mpr
      (((envAlgOrderIsoSub hN_norm g.1 g.2).isAtom_iff (a := S₀)).mpr
        (isSimpleModule_iff_isAtom.mp hS₀_simple))
  have hs_sSup_top : sSup s_range = ⊤ := hWsup_top
  let C_set := isotypicComponents R_N (Vec p d)
  let c₀_sub := isotypicComponent R_N (Vec p d) S₀
  have hc₀_mem : c₀_sub ∈ C_set := ⟨S₀, hS₀_simple, rfl⟩
  have hC_trans : ∀ c ∈ C_set, ∃ g : M, envAlgOrderIsoSub hN_norm g.1 g.2 c₀_sub = c := by
    rintro c ⟨S, hS_simp, rfl⟩
    have := hS_simp
    obtain ⟨_, ⟨g, rfl⟩, ⟨e_Sg⟩⟩ :=
      @Submodule.linearEquiv_of_sSup_eq_top R_N (Vec p d) _ _ _ S hS_simp s_range hs_range_simple
        hs_sSup_top
    refine ⟨g, ?_⟩
    have := hS₀_simple
    rw [envAlgMap_isotypic hN_norm g S₀]
    exact e_Sg.symm.isotypicComponent_eq
  by_contra hNotIso
  have hc₀_ne_top : c₀_sub ≠ ⊤ := by
    intro htop
    have := hS₀_simple
    exact hNotIso ((IsIsotypicOfType.of_isotypicComponent_eq_top htop).isIsotypic)
  let _ : Finite (Submodule R_N (Vec p d)) :=
    Finite.of_injective (fun W : Submodule R_N (Vec p d) => (W : Set (Vec p d))) SetLike.coe_injective
  let _ : Fintype C_set := Fintype.ofFinite C_set
  let t := Fintype.card C_set
  have ht2 : 2 ≤ t := by
    by_contra ht_lt2
    have hsub_C : Subsingleton C_set := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hC_eq_singleton : C_set = {c₀_sub} := by
      ext c
      exact ⟨fun hc => Set.mem_singleton_iff.mpr
          (congrArg Subtype.val (hsub_C.elim ⟨c, hc⟩ ⟨c₀_sub, hc₀_mem⟩)),
        fun hc => (Set.mem_singleton_iff.mp hc) ▸ hc₀_mem⟩
    have htop := sSup_isotypicComponents R_N (Vec p d)
    change sSup C_set = ⊤ at htop
    rw [hC_eq_singleton, sSup_singleton] at htop
    exact hc₀_ne_top htop
  let toVecSub (W : Submodule R_N (Vec p d)) : Submodule (ZMod p) (Vec p d) :=
    W.restrictScalars (ZMod p)
  let d₁ := Module.finrank (ZMod p) (toVecSub c₀_sub)
  have hd₁_pos : 1 ≤ d₁ := by
    have := hS₀_simple
    have hlt := bot_lt_isotypicComponent (R := R_N) (M := Vec p d) S₀
    obtain ⟨v, hv_mem, hv_ne⟩ : ∃ v ∈ toVecSub c₀_sub, v ≠ (0 : Vec p d) := by
      by_contra! hall
      apply hlt.ne'
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      exact hall x hx
    let _ : Nontrivial (toVecSub c₀_sub) := ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  let b₀ := Module.Basis.ofVectorSpace (ZMod p) (toVecSub c₀_sub)
  let ι₀ := Module.Basis.ofVectorSpaceIndex (ZMod p) (toVecSub c₀_sub)
  let _ : Fintype ↥ι₀ := Fintype.ofFinite ↥ι₀
  have hι₀_card : Fintype.card ↥ι₀ = d₁ := by
    dsimp only [d₁]
    rw [Module.finrank_eq_card_basis b₀]
  let e_ι₀ : ↥ι₀ ≃ Fin d₁ := Fintype.equivFinOfCardEq hι₀_card
  let eqv_c₀ : Vec p d₁ ≃ₗ[ZMod p] toVecSub c₀_sub :=
    ({ toFun := fun f j => f (e_ι₀ j)
       invFun := fun f i => f (e_ι₀.symm i)
       left_inv := fun f => funext fun i => congrArg f (e_ι₀.apply_symm_apply i)
       right_inv := fun f => funext fun j => congrArg f (e_ι₀.symm_apply_apply j)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Vec p d₁ ≃ₗ[ZMod p] (↥ι₀ → ZMod p)).trans b₀.equivFun.symm
  choose g_c hg_c using fun c : C_set => hC_trans c.1 c.2
  let eqv_c (c : C_set) : Vec p d₁ ≃ₗ[ZMod p] toVecSub c.1 :=
    eqv_c₀.trans
      { toFun := fun x => ⟨(g_c c).1.1 x.1, by
          change (g_c c).1.1 x.1 ∈ c.1
          rw [← hg_c c]
          change ((g_c c).1⁻¹.1 * (g_c c).1.1) x.1 ∈ c₀_sub
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
          exact x.2⟩
        invFun := fun y => ⟨(g_c c).1⁻¹.1 y.1, by
          have hy' : y.1 ∈ envAlgOrderIsoSub hN_norm (g_c c).1 (g_c c).2 c₀_sub :=
            (hg_c c).symm ▸ y.2
          exact hy'⟩
        left_inv := fun x => Subtype.ext (by
          change ((g_c c).1⁻¹.1 * (g_c c).1.1) x.1 = x.1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply])
        right_inv := fun y => Subtype.ext (by
          change ((g_c c).1.1 * (g_c c).1⁻¹.1) y.1 = y.1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply])
        map_add' := fun x₁ x₂ => Subtype.ext (map_add (g_c c).1.1 x₁.1 x₂.1)
        map_smul' := fun r x => Subtype.ext ((g_c c).1.1.map_smul r x.1) }
  let e_C : Fin t ≃ C_set := (Fintype.equivFin C_set).symm
  let fam (i : Fin t) : Submodule (ZMod p) (Vec p d) := toVecSub (e_C i).1
  have hfam_ind : iSupIndep fam := by
    have hind_R := (sSupIndep_iff C_set).mp (sSupIndep_isotypicComponents R_N (Vec p d))
    intro i
    rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hv1, hv2⟩ => ?_, fun h0 => by subst h0; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
    have hv_sup_R : v ∈ ⨆ (c : C_set) (_ : c ≠ e_C i), c.1 := by
      have hle_sup : (⨆ (j : Fin t) (_ : j ≠ i), fam j) ≤
          toVecSub (⨆ (c : C_set) (_ : c ≠ e_C i), c.1) := by
        refine iSup₂_le fun j hj x hx => ?_
        have hne_c : e_C j ≠ e_C i := fun h => hj (e_C.injective h)
        exact le_iSup₂ (f := fun (c : C_set) (_ : c ≠ e_C i) => c.1) (e_C j) hne_c hx
      exact hle_sup hv2
    have hdisj := disjoint_iff.mp (hind_R (e_C i))
    have hmem_inf : v ∈ (e_C i).1 ⊓ (⨆ (c : C_set) (_ : c ≠ e_C i), c.1) := ⟨hv1, hv_sup_R⟩
    rw [hdisj, Submodule.mem_bot] at hmem_inf
    exact hmem_inf
  have hfam_top : (⨆ i : Fin t, fam i) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have htop_R : v ∈ sSup C_set := (sSup_isotypicComponents R_N (Vec p d)).symm ▸ Submodule.mem_top
    rw [sSup_eq_iSup'] at htop_R
    exact Submodule.iSup_induction (fun c : C_set => c.1)
      (motive := fun x : Vec p d => x ∈ ⨆ i, fam i) htop_R
      (fun c x hx => le_iSup fam (e_C.symm c) (by simpa [fam, toVecSub] using hx))
      (Submodule.zero_mem _) (fun _ _ hx hy => Submodule.add_mem _ hx hy)
  let sumMap : BlockVec p t d₁ →ₗ[ZMod p] Vec p d :=
    { toFun := fun f => ∑ i : Fin t, (eqv_c (e_C i) (f i)).1
      map_add' := fun f₁ f₂ => by
        simp only [Pi.add_apply, map_add, Submodule.coe_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        simp only [Pi.smul_apply, map_smul, SetLike.val_smul, Finset.smul_sum, RingHom.id_apply] }
  have hsum_inj : Function.Injective sumMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    funext i₀_idx
    have hsum0 : ∑ i : Fin t, (eqv_c (e_C i) (f i)).1 = 0 := hf
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin t => (eqv_c (e_C i) (f i)).1)
      (Finset.mem_univ i₀_idx)
    rw [hsum0] at hsplit
    have hneg : (eqv_c (e_C i₀_idx) (f i₀_idx)).1 =
        - ∑ i ∈ Finset.univ.erase i₀_idx, (eqv_c (e_C i) (f i)).1 :=
      eq_neg_of_add_eq_zero_left hsplit
    have hmem1 : (eqv_c (e_C i₀_idx) (f i₀_idx)).1 ∈ fam i₀_idx := (eqv_c (e_C i₀_idx) (f i₀_idx)).2
    have hmem2 : (eqv_c (e_C i₀_idx) (f i₀_idx)).1 ∈ ⨆ (j : Fin t) (_ : j ≠ i₀_idx), fam j := by
      rw [hneg]
      apply Submodule.neg_mem
      apply Submodule.sum_mem
      intro j hj
      have hj_ne : j ≠ i₀_idx := (Finset.mem_erase.mp hj).1
      exact le_iSup₂ (f := fun (j : Fin t) (_ : j ≠ i₀_idx) => fam j) j hj_ne
        (eqv_c (e_C j) (f j)).2
    have h0_mem : (eqv_c (e_C i₀_idx) (f i₀_idx)).1 ∈ (⊥ : Submodule (ZMod p) (Vec p d)) :=
      (disjoint_iff.mp (hfam_ind i₀_idx)) ▸ ⟨hmem1, hmem2⟩
    rw [Submodule.mem_bot] at h0_mem
    have hval0 : eqv_c (e_C i₀_idx) (f i₀_idx) = 0 := Subtype.ext h0_mem
    exact (eqv_c (e_C i₀_idx)).injective (hval0.trans (map_zero _).symm)
  have hsum_surj : Function.Surjective sumMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hfam_top]
    refine iSup_le fun i v hv => ?_
    let w := (eqv_c (e_C i)).symm ⟨v, hv⟩
    refine ⟨inclBlock i w, ?_⟩
    change (∑ k : Fin t, (eqv_c (e_C k) (inclBlock i w k)).1) = v
    have hterm : ∀ k : Fin t, (eqv_c (e_C k) (inclBlock i w k)).1 = if k = i then v else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        rw [inclBlock_apply_same, if_pos rfl]
        exact congrArg Subtype.val ((eqv_c (e_C k)).apply_symm_apply ⟨v, hv⟩)
      · rw [inclBlock_apply_ne hk, map_zero, Submodule.coe_zero, if_neg hk]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  let e_imp : BlockVec p t d₁ ≃ₗ[ZMod p] Vec p d := LinearEquiv.ofBijective sumMap ⟨hsum_inj, hsum_surj⟩
  have htd_eq : t * d₁ = d := by
    have hc : p ^ (t * d₁) = p ^ d := by
      calc p ^ (t * d₁) = (p ^ d₁) ^ t := by rw [mul_comm, pow_mul]
        _ = Nat.card (BlockVec p t d₁) := by
            rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_zmod]
        _ = Nat.card (Vec p d) := Nat.card_congr e_imp.toEquiv
        _ = p ^ d := by rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    exact Nat.pow_right_injective hp.one_lt hc
  apply hNotImp
  refine ⟨t, d₁, ht2, hd₁_pos, htd_eq, e_imp, fun g hg => ?_⟩
  have hg_perm_C : ∀ c : C_set, envAlgOrderIsoSub hN_norm g hg c.1 ∈ C_set := by
    rintro ⟨_, S, hS_simp, rfl⟩
    have := hS_simp
    rw [envAlgMap_isotypic hN_norm ⟨g, hg⟩ S]
    exact ⟨envAlgOrderIsoSub hN_norm g hg S,
      isSimpleModule_iff_isAtom.mpr (((envAlgOrderIsoSub hN_norm g hg).isAtom_iff (a := S)).mpr
        (isSimpleModule_iff_isAtom.mp hS_simp)), rfl⟩
  let perm_C : Equiv.Perm C_set :=
    { toFun := fun c => ⟨envAlgOrderIsoSub hN_norm g hg c.1, hg_perm_C c⟩
      invFun := fun c => ⟨envAlgOrderIsoSub hN_norm g⁻¹ (M.inv_mem hg) c.1, by
        obtain ⟨S, hS_simp, hce⟩ := c.2
        have := hS_simp
        rw [hce, envAlgMap_isotypic hN_norm ⟨g⁻¹, M.inv_mem hg⟩ S]
        exact ⟨_, isSimpleModule_iff_isAtom.mpr
          (((envAlgOrderIsoSub hN_norm g⁻¹ (M.inv_mem hg)).isAtom_iff (a := S)).mpr
            (isSimpleModule_iff_isAtom.mp hS_simp)), rfl⟩⟩
      left_inv := fun c => Subtype.ext ((envAlgOrderIsoSub hN_norm g hg).left_inv c.1)
      right_inv := fun c => Subtype.ext ((envAlgOrderIsoSub hN_norm g hg).right_inv c.1) }
  let σ : Equiv.Perm (Fin t) := e_C.trans (perm_C.trans e_C.symm)
  refine ⟨σ, fun i v => ?_⟩
  have he_incl : e_imp (inclBlock i v) = (eqv_c (e_C i) v).1 := by
    change ∑ k : Fin t, (eqv_c (e_C k) (inclBlock i v k)).1 = _
    have hterm : ∀ k : Fin t, (eqv_c (e_C k) (inclBlock i v k)).1 =
        if k = i then (eqv_c (e_C i) v).1 else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk; rw [inclBlock_apply_same, if_pos rfl]
      · rw [inclBlock_apply_ne hk, map_zero, Submodule.coe_zero, if_neg hk]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have himg_mem : g.1 (e_imp (inclBlock i v)) ∈ fam (σ i) := by
    rw [he_incl]
    have hσi : e_C (σ i) = perm_C (e_C i) := e_C.apply_symm_apply _
    change g.1 (eqv_c (e_C i) v).1 ∈ (e_C (σ i)).1
    rw [hσi]
    change (g⁻¹.1 * g.1) (eqv_c (e_C i) v).1 ∈ (e_C i).1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Module.End.one_apply]
    exact (eqv_c (e_C i) v).2
  let w_out : Vec p d₁ := (eqv_c (e_C (σ i))).symm ⟨g.1 (e_imp (inclBlock i v)), himg_mem⟩
  have he_out : e_imp (inclBlock (σ i) w_out) = g.1 (e_imp (inclBlock i v)) := by
    change ∑ k : Fin t, (eqv_c (e_C k) (inclBlock (σ i) w_out k)).1 = _
    have hterm : ∀ k : Fin t, (eqv_c (e_C k) (inclBlock (σ i) w_out k)).1 =
        if k = σ i then g.1 (e_imp (inclBlock i v)) else 0 := by
      intro k
      by_cases hk : k = σ i
      · subst hk
        rw [inclBlock_apply_same, if_pos rfl]
        exact congrArg Subtype.val ((eqv_c (e_C (σ i))).apply_symm_apply _)
      · rw [inclBlock_apply_ne hk, map_zero, Submodule.coe_zero, if_neg hk]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hconj_eq : (conjGL e_imp.symm g).1 (inclBlock i v) = inclBlock (σ i) w_out := by
    change e_imp.symm (g.1 (e_imp (inclBlock i v))) = _
    rw [← he_out, e_imp.symm_apply_apply]
  rw [hconj_eq]
  change inclBlock (σ i) w_out = inclBlock (σ i) (inclBlock (σ i) w_out (σ i))
  rw [inclBlock_apply_same]


/- ### Section 4A: Homogeneous Normal Subgroup Structure and Order Bound -/

def joinNorm {α : Type*} [Group α] (M B : Subgroup α)
    (hB_norm : ∀ b ∈ B, ∀ m ∈ M, m * b * m⁻¹ ∈ B) : Subgroup α where
  carrier := {x | ∃ m ∈ M, ∃ b ∈ B, m * b = x}
  one_mem' := ⟨1, M.one_mem, 1, B.one_mem, mul_one 1⟩
  mul_mem' := by
    rintro _ _ ⟨m₁, hm₁, b₁, hb₁, rfl⟩ ⟨m₂, hm₂, b₂, hb₂, rfl⟩
    refine ⟨m₁ * m₂, M.mul_mem hm₁ hm₂, (m₂⁻¹ * b₁ * m₂) * b₂,
      B.mul_mem (by simpa [mul_assoc] using hB_norm b₁ hb₁ m₂⁻¹ (M.inv_mem hm₂)) hb₂, ?_⟩
    group
  inv_mem' := by
    rintro _ ⟨m, hm, b, hb, rfl⟩
    refine ⟨m⁻¹, M.inv_mem hm, m * b⁻¹ * m⁻¹, hB_norm b⁻¹ (B.inv_mem hb) m hm, ?_⟩
    group

lemma isSolvable_joinNorm {α : Type*} [Group α] (M B : Subgroup α)
    (hB_norm : ∀ b ∈ B, ∀ m ∈ M, m * b * m⁻¹ ∈ B)
    (hM_sol : Group.IsSolvable M) (hB_sol : Group.IsSolvable B) :
    Group.IsSolvable (joinNorm M B hB_norm) := by
  let J := joinNorm M B hB_norm
  let _ : Group.IsSolvable M := hM_sol
  let _ : Group.IsSolvable B := hB_sol
  let B_J : Subgroup J := B.subgroupOf J
  have hBJ_norm : B_J.Normal := by
    refine ⟨fun x hx y => ?_⟩
    obtain ⟨m, hm, b, hb, hy_eq⟩ := y.2
    change y.1 * x.1 * y.1⁻¹ ∈ B
    rw [← hy_eq]
    have h1 : (m * b) * x.1 * (m * b)⁻¹ = m * (b * x.1 * b⁻¹) * m⁻¹ := by group
    rw [h1]
    exact hB_norm _ (B.mul_mem (B.mul_mem hb hx) (B.inv_mem hb)) m hm
  let _ : B_J.Normal := hBJ_norm
  have hB_le_J : B ≤ J := fun b hb => ⟨1, M.one_mem, b, hb, one_mul b⟩
  let incB : B →* B_J :=
    { toFun := fun b => ⟨⟨b.1, hB_le_J b.2⟩, b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hincB_surj : Function.Surjective incB := fun x => ⟨⟨x.1.1, x.2⟩, rfl⟩
  let _ : Group.IsSolvable B_J := Group.isSolvable_of_surjective hincB_surj
  let incM : M →* J :=
    { toFun := fun m => ⟨m.1, ⟨m.1, m.2, 1, B.one_mem, mul_one m.1⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let πM : M →* J ⧸ B_J := (QuotientGroup.mk' B_J).comp incM
  have hπM_surj : Function.Surjective πM := by
    intro q
    refine QuotientGroup.induction_on q (fun y => ?_)
    obtain ⟨m, hm, b, hb, hy_eq⟩ := y.2
    refine ⟨⟨m, hm⟩, ?_⟩
    change QuotientGroup.mk (s := B_J) (incM ⟨m, hm⟩) = QuotientGroup.mk (s := B_J) y
    rw [QuotientGroup.eq]
    change m⁻¹ * y.1 ∈ B
    rw [← hy_eq, inv_mul_cancel_left]
    exact hb
  let _ : Group.IsSolvable (J ⧸ B_J) := Group.isSolvable_of_surjective hπM_surj
  exact Group.isSolvable_of_ker_le_range B_J.subtype (QuotientGroup.mk' B_J)
    (fun x hx => by
      have hx' : x ∈ B_J := (QuotientGroup.eq_one_iff x).mp hx
      exact ⟨⟨x, hx'⟩, rfl⟩)

def IsNormAb {p d : ℕ} (M A : Subgroup (GLE p d)) : Prop :=
  A ≤ M ∧ IsMulCommutative A ∧ ∀ a ∈ A, ∀ g ∈ M, g * a * g⁻¹ ∈ A

noncomputable def maxNormAb {p d : ℕ} (hp : p.Prime) (M : Subgroup (GLE p d)) : Subgroup (GLE p d) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Finite (Subgroup (GLE p d)) :=
    Finite.of_injective (fun H : Subgroup (GLE p d) => (H : Set (GLE p d))) SetLike.coe_injective
  let S : Set (Subgroup (GLE p d)) := {A | IsNormAb M A}
  let _ : Fintype S := Fintype.ofFinite S
  have hbot : (⊥ : Subgroup (GLE p d)) ∈ S :=
    ⟨bot_le, ⟨⟨fun a b => Subsingleton.elim (a * b) (b * a)⟩⟩,
      fun a ha g _ => by rw [Subgroup.mem_bot.mp ha, mul_one, mul_inv_cancel]; exact Subgroup.one_mem ⊥⟩
  exact (Finset.exists_max_image S.toFinset (fun A : Subgroup (GLE p d) => Nat.card A)
    (Set.toFinset_nonempty.mpr ⟨⊥, hbot⟩)).choose

lemma maxNormAb_spec {p d : ℕ} (hp : p.Prime) (M : Subgroup (GLE p d)) :
    IsNormAb M (maxNormAb hp M) ∧
    ∀ A : Subgroup (GLE p d), IsNormAb M A → Nat.card A ≤ Nat.card (maxNormAb hp M) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Finite (Subgroup (GLE p d)) :=
    Finite.of_injective (fun H : Subgroup (GLE p d) => (H : Set (GLE p d))) SetLike.coe_injective
  let S : Set (Subgroup (GLE p d)) := {A | IsNormAb M A}
  let _ : Fintype S := Fintype.ofFinite S
  have hbot : (⊥ : Subgroup (GLE p d)) ∈ S :=
    ⟨bot_le, ⟨⟨fun a b => Subsingleton.elim (a * b) (b * a)⟩⟩,
      fun a ha g _ => by rw [Subgroup.mem_bot.mp ha, mul_one, mul_inv_cancel]; exact Subgroup.one_mem ⊥⟩
  have hspec := (Finset.exists_max_image S.toFinset (fun A : Subgroup (GLE p d) => Nat.card A)
    (Set.toFinset_nonempty.mpr ⟨⊥, hbot⟩)).choose_spec
  change maxNormAb hp M ∈ S.toFinset ∧
    ∀ A ∈ S.toFinset, Nat.card A ≤ Nat.card (maxNormAb hp M) at hspec
  exact ⟨(Set.mem_toFinset (s := S)).mp hspec.1,
    fun A hA => hspec.2 A ((Set.mem_toFinset (s := S)).mpr hA)⟩

lemma eq_maxNormAb_of_norm_comm {p d : ℕ} (hp : p.Prime) {M B : Subgroup (GLE p d)}
    (hM_max : IsMaxSolvable M) (hA_le_B : maxNormAb hp M ≤ B)
    (hB_comm : IsMulCommutative B)
    (hB_norm : ∀ b ∈ B, ∀ g ∈ M, g * b * g⁻¹ ∈ B) :
    B = maxNormAb hp M := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : IsMulCommutative B := hB_comm
  have hB_sol : Group.IsSolvable B := by
    let : CommGroup B :=
      { (inferInstance : Group B) with mul_comm := fun x y => hB_comm.is_comm.comm x y }
    infer_instance
  let J := joinNorm M B hB_norm
  have hJ_sol : Group.IsSolvable J := isSolvable_joinNorm M B hB_norm hM_max.1 hB_sol
  have hM_le_J : M ≤ J := fun m hm => ⟨m, hm, 1, B.one_mem, mul_one m⟩
  have hJ_eq_M : J = M := hM_max.2 J hJ_sol hM_le_J
  have hB_le_M : B ≤ M := hJ_eq_M ▸ (fun b hb => ⟨1, M.one_mem, b, hb, one_mul b⟩)
  have hB_normAb : IsNormAb M B := ⟨hB_le_M, hB_comm, hB_norm⟩
  have hcard_le : Nat.card B ≤ Nat.card (maxNormAb hp M) := (maxNormAb_spec hp M).2 B hB_normAb
  let inc : maxNormAb hp M → B := fun a => ⟨a.1, hA_le_B a.2⟩
  have hinc_inj : Function.Injective inc := by
    intro x y h
    apply Subtype.ext
    exact congrArg (Subtype.val : B → GLE p d) h
  let _ : Fintype (maxNormAb hp M) := Fintype.ofFinite _
  let _ : Fintype B := Fintype.ofFinite _
  have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
    ⟨hinc_inj, le_antisymm
      (Fintype.card_le_of_injective inc hinc_inj)
      (by rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card])⟩
  apply le_antisymm _ hA_le_B
  intro b hb
  obtain ⟨a, ha⟩ := hbij.2 ⟨b, hb⟩
  have hab : a.1 = b := congrArg Subtype.val ha
  rw [← hab]
  exact a.2

/- ### Trivial `O_p(M)` -/

lemma trivial_of_norm_pgroup {p d : ℕ} (hp : p.Prime)
    {M P₀ : Subgroup (GLE p d)} (hM_irr : IsIrreducibleSubgroup M)
    (hP₀_norm : ∀ x ∈ P₀, ∀ g ∈ M, g * x * g⁻¹ ∈ P₀)
    (hP₀_pg : IsPGroup p P₀) : P₀ = ⊥ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let act : MulAction P₀ (Vec p d) :=
    { smul := fun x v => x.1.1 v
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let _ : MulAction P₀ (Vec p d) := act
  let W_fix : Submodule (ZMod p) (Vec p d) :=
    { carrier := MulAction.fixedPoints P₀ (Vec p d)
      zero_mem' := fun x => map_zero x.1.1
      add_mem' := fun {u v} hu hv x => by
        have hux : x.1.1 u = u := hu x
        have hvx : x.1.1 v = v := hv x
        change x.1.1 (u + v) = u + v
        rw [map_add, hux, hvx]
      smul_mem' := fun c {v} hv x => by
        have hvx : x.1.1 v = v := hv x
        change x.1.1 (c • v) = c • v
        rw [map_smul, hvx] }
  have hW_inv : ∀ g ∈ M, W_fix.map g.1 = W_fix := by
    intro g hg
    have hsub : ∀ h ∈ M, W_fix.map h.1 ≤ W_fix := by
      rintro h hh _ ⟨v, hv, rfl⟩ x
      let x' : P₀ := ⟨h⁻¹ * x.1 * h, by simpa [mul_assoc] using hP₀_norm x.1 x.2 h⁻¹ (M.inv_mem hh)⟩
      have hvx : (h⁻¹ * x.1 * h).1 v = v := hv x'
      calc x.1.1 (h.1 v) = (h.1 * (h⁻¹ * x.1 * h).1) v := by
            change (x.1.1 * h.1) v = ((h.1 * h⁻¹.1) * x.1.1 * h.1) v
            rw [← Units.val_mul h h⁻¹, mul_inv_cancel, Units.val_one, one_mul]
        _ = h.1 ((h⁻¹ * x.1 * h).1 v) := rfl
        _ = h.1 v := by rw [hvx]
    apply le_antisymm (hsub g hg)
    intro y hy
    refine ⟨g⁻¹.1 y, hsub g⁻¹ (M.inv_mem hg) ⟨y, hy, rfl⟩, ?_⟩
    change (g.1 * g⁻¹.1) y = y
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Module.End.one_apply]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [eq_bot_iff]
    intro x _
    rw [Subgroup.mem_bot]
    apply Units.ext; apply LinearMap.ext; intro v
    funext i; exact Fin.elim0 i
  · have hmod := IsPGroup.card_modEq_card_fixedPoints hP₀_pg (Vec p d)
    have hcard_V : Nat.card (Vec p d) = p ^ d := by
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rw [hcard_V] at hmod
    have hdvd_V : p ∣ p ^ d := dvd_pow_self p (by omega)
    have hdvd_fix : p ∣ Nat.card (MulAction.fixedPoints P₀ (Vec p d)) :=
      (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hdvd_V
    have hpos_fix : 0 < Nat.card (MulAction.fixedPoints P₀ (Vec p d)) := by
      let _ : Nonempty (MulAction.fixedPoints P₀ (Vec p d)) := ⟨⟨0, W_fix.zero_mem⟩⟩
      exact Nat.card_pos
    have hge_p : p ≤ Nat.card (MulAction.fixedPoints P₀ (Vec p d)) :=
      Nat.le_of_dvd hpos_fix hdvd_fix
    have hW_ne_bot : W_fix ≠ ⊥ := by
      intro hbot
      have hcard1 : Nat.card W_fix = 1 := by rw [hbot]; exact Nat.card_unique
      change Nat.card (MulAction.fixedPoints P₀ (Vec p d)) = 1 at hcard1
      have := hp.two_le
      omega
    have hW_top : W_fix = ⊤ := (hM_irr W_fix hW_inv).resolve_left hW_ne_bot
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    apply Units.ext; apply LinearMap.ext; intro v
    have hv : v ∈ W_fix := hW_top.symm ▸ Submodule.mem_top
    exact hv ⟨x, hx⟩

lemma not_dvd_card_of_norm_nilpotent {p d : ℕ} (hp : p.Prime)
    {M N : Subgroup (GLE p d)} (hM_irr : IsIrreducibleSubgroup M)
    (hN_norm : ∀ x ∈ N, ∀ g ∈ M, g * x * g⁻¹ ∈ N)
    (hN_nil : Group.IsNilpotent N) : ¬ p ∣ Nat.card N := by
  classical
  have hfp : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Group.IsNilpotent N := hN_nil
  intro hdvd
  let Q : Sylow p N := Classical.arbitrary (Sylow p N)
  have hall_norm : ∀ (q : ℕ) (_ : Fact q.Prime) (S : Sylow q N), (S : Subgroup N).Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := N)).out 0 3).mp hN_nil
  have hQ_norm_N : (Q : Subgroup N).Normal := hall_norm p hfp Q
  have hQ_char : (Q : Subgroup N).Characteristic := Sylow.characteristic_of_normal Q hQ_norm_N
  let P₀ : Subgroup (GLE p d) := (Q : Subgroup N).map N.subtype
  have hP₀_norm : ∀ x ∈ P₀, ∀ g ∈ M, g * x * g⁻¹ ∈ P₀ := by
    rintro _ ⟨x, hxQ, rfl⟩ g hg
    let conjN : N ≃* N :=
      { toFun := fun n => ⟨g * n.1 * g⁻¹, hN_norm n.1 n.2 g hg⟩
        invFun := fun n => ⟨g⁻¹ * n.1 * g, by
          simpa [mul_assoc] using hN_norm n.1 n.2 g⁻¹ (M.inv_mem hg)⟩
        left_inv := fun n => Subtype.ext (by group)
        right_inv := fun n => Subtype.ext (by group)
        map_mul' := fun n₁ n₂ => Subtype.ext (by
          change g * (n₁.1 * n₂.1) * g⁻¹ = (g * n₁.1 * g⁻¹) * (g * n₂.1 * g⁻¹)
          group) }
    have hx' : conjN x ∈ (Q : Subgroup N) := by
      change x ∈ Subgroup.comap conjN.toMonoidHom (Q : Subgroup N)
      rwa [hQ_char.fixed conjN]
    exact ⟨conjN x, hx', rfl⟩
  have hP₀_pg : IsPGroup p P₀ := Q.2.map N.subtype
  have hP₀_bot : P₀ = ⊥ := trivial_of_norm_pgroup hp hM_irr hP₀_norm hP₀_pg
  have hQ_card1 : Nat.card (Q : Subgroup N) ≤ 1 := by
    have hinj : Function.Injective (fun q : (Q : Subgroup N) => (⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩ : P₀)) := by
      intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (Subtype.val : P₀ → GLE p d) h
    calc Nat.card (Q : Subgroup N) ≤ Nat.card P₀ := Nat.card_le_card_of_injective _ hinj
      _ = 1 := by rw [hP₀_bot]; exact Nat.card_unique
  have hQ_card_eq : Nat.card (Q : Subgroup N) = p ^ (Nat.card N).factorization p :=
    Q.card_eq_multiplicity
  have hfac_pos : 1 ≤ (Nat.card N).factorization p :=
    (hp.dvd_iff_one_le_factorization (Nat.card_pos.ne')).mp hdvd
  have hp_le : p ≤ Nat.card (Q : Subgroup N) := by
    rw [hQ_card_eq]
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (Nat.card N).factorization p := Nat.pow_le_pow_right hp.pos hfac_pos
  have := hp.two_le
  omega

/- ### Commutativity, Field `K = EnvAlg A`, and Galois Action on `K` -/

lemma envAlg_mul_comm_of_comm {p d : ℕ} (A : Subgroup (GLE p d)) (hA_comm : IsMulCommutative A) :
    ∀ x y : EnvAlg A, x * y = y * x := by
  have hgen_comm : ∀ a ∈ Units.val '' (A : Set (GLE p d)),
      ∀ b ∈ Units.val '' (A : Set (GLE p d)), a * b = b * a := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have huv : (⟨u, hu⟩ : A) * ⟨v, hv⟩ = ⟨v, hv⟩ * ⟨u, hu⟩ := hA_comm.is_comm.comm _ _
    exact congrArg Units.val (congrArg Subtype.val huv)
  have hgen_all : ∀ a ∈ Units.val '' (A : Set (GLE p d)), ∀ y ∈ EnvAlg A, a * y = y * a := by
    intro a ha
    let C_a : Subalgebra (ZMod p) (EndE p d) :=
      { carrier := {y : EndE p d | a * y = y * a}
        mul_mem' := fun {y₁ y₂} h₁ h₂ => by
          change a * (y₁ * y₂) = (y₁ * y₂) * a
          calc a * (y₁ * y₂) = (a * y₁) * y₂ := (mul_assoc _ _ _).symm
            _ = (y₁ * a) * y₂ := by rw [h₁]
            _ = y₁ * (a * y₂) := mul_assoc _ _ _
            _ = (y₁ * y₂) * a := by rw [h₂, mul_assoc]
        one_mem' := by change a * 1 = 1 * a; rw [mul_one, one_mul]
        add_mem' := fun {y₁ y₂} h₁ h₂ => by
          change a * (y₁ + y₂) = (y₁ + y₂) * a
          rw [mul_add, add_mul, h₁, h₂]
        zero_mem' := by change a * 0 = 0 * a; rw [mul_zero, zero_mul]
        algebraMap_mem' := fun c => by
          change a * (algebraMap (ZMod p) (EndE p d) c) = (algebraMap (ZMod p) (EndE p d) c) * a
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] }
    have hle : EnvAlg A ≤ C_a := Algebra.adjoin_le (fun b hb => hgen_comm a ha b hb)
    exact fun y hy => hle hy
  intro x y
  apply Subtype.ext
  change x.1 * y.1 = y.1 * x.1
  let C_y : Subalgebra (ZMod p) (EndE p d) :=
    { carrier := {z : EndE p d | z * y.1 = y.1 * z}
      mul_mem' := fun {z₁ z₂} h₁ h₂ => by
        change (z₁ * z₂) * y.1 = y.1 * (z₁ * z₂)
        calc (z₁ * z₂) * y.1 = z₁ * (z₂ * y.1) := mul_assoc _ _ _
          _ = z₁ * (y.1 * z₂) := by rw [h₂]
          _ = (z₁ * y.1) * z₂ := (mul_assoc _ _ _).symm
          _ = y.1 * (z₁ * z₂) := by rw [h₁, mul_assoc]
      one_mem' := by change 1 * y.1 = y.1 * 1; rw [one_mul, mul_one]
      add_mem' := fun {z₁ z₂} h₁ h₂ => by
        change (z₁ + z₂) * y.1 = y.1 * (z₁ + z₂)
        rw [add_mul, mul_add, h₁, h₂]
      zero_mem' := by change 0 * y.1 = y.1 * 0; rw [zero_mul, mul_zero]
      algebraMap_mem' := fun c => by
        change (algebraMap (ZMod p) (EndE p d) c) * y.1 = y.1 * (algebraMap (ZMod p) (EndE p d) c)
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] }
  have hle : EnvAlg A ≤ C_y := Algebra.adjoin_le (fun a ha => hgen_all a ha y.1 y.2)
  exact hle x.2

set_option synthInstance.maxHeartbeats 80000 in
lemma isField_envAlg_of_homogeneous {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (M : Subgroup (GLE p d)) (hM_irr : IsIrreducibleSubgroup M)
    (hNotImp : ¬ HasImprimitiveDecomp M)
    (A : Subgroup (GLE p d)) (hA_comm : IsMulCommutative A)
    (hA_norm : ∀ a ∈ A, ∀ g ∈ M, g * a * g⁻¹ ∈ A) : IsField (EnvAlg A) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (EnvAlg A) := Finite.of_injective Subtype.val Subtype.val_injective
  obtain ⟨hSS, hIso⟩ := clifford_isotypic_of_not_imprimitive hp hd M hM_irr hNotImp A hA_norm
  let _ : IsSemisimpleModule (EnvAlg A) (Vec p d) := hSS
  obtain ⟨S₀, _, hS₀_simp⟩ := exists_simple_envAlg_submodule hp hd A
  have := hS₀_simp
  have hmul_comm := envAlg_mul_comm_of_comm A hA_comm
  let resS₀ : EnvAlg A →+* Module.End (EnvAlg A) S₀ :=
    { toFun := fun k =>
        { toFun := fun (x : S₀) => (k • x : S₀)
          map_add' := fun x y => smul_add k x y
          map_smul' := fun r x => by
            change k • (r • x) = r • (k • x)
            rw [← mul_smul, ← mul_smul, hmul_comm k r] }
      map_one' := LinearMap.ext fun x => one_smul _ x
      map_mul' := fun k₁ k₂ => LinearMap.ext fun x => mul_smul k₁ k₂ x
      map_zero' := LinearMap.ext fun x => zero_smul _ x
      map_add' := fun k₁ k₂ => LinearMap.ext fun x => add_smul k₁ k₂ x }
  let _ : Module.Finite (EnvAlg A) (Vec p d) := Module.Finite.of_finite
  obtain ⟨_, ⟨e_iso⟩⟩ := (hIso S₀).linearEquiv_fun
  have hres_inj : Function.Injective resS₀ := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have hk_S₀ : ∀ x : S₀, k • x = 0 := fun x => LinearMap.congr_fun hk x
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    have h1 : e_iso (k • v) = 0 := by
      rw [e_iso.map_smul]
      funext i
      exact hk_S₀ (e_iso v i)
    exact e_iso.injective (h1.trans e_iso.map_zero.symm)
  have hno_zd : NoZeroDivisors (EnvAlg A) :=
    { eq_zero_or_eq_zero_of_mul_eq_zero := fun {a b} hab => by
        by_contra! hne
        obtain ⟨ha0, hb0⟩ := hne
        have hfb_ne : resS₀ b ≠ 0 := fun h => hb0 (hres_inj (h.trans (map_zero resS₀).symm))
        obtain ⟨x₀, hx₀⟩ : ∃ x : S₀, resS₀ b x ≠ 0 := by
          by_contra! hall
          exact hfb_ne (LinearMap.ext hall)
        have hker_ne_top : LinearMap.ker (resS₀ a) ≠ ⊤ := by
          intro htop
          apply ha0
          apply hres_inj
          rw [map_zero]
          apply LinearMap.ext
          intro x
          have hx : x ∈ LinearMap.ker (resS₀ a) := htop.symm ▸ Submodule.mem_top
          exact hx
        have hker_bot : LinearMap.ker (resS₀ a) = ⊥ :=
          (hS₀_simp.eq_bot_or_eq_top (LinearMap.ker (resS₀ a))).resolve_right hker_ne_top
        have hmem_ker : resS₀ b x₀ ∈ LinearMap.ker (resS₀ a) := by
          change (resS₀ a * resS₀ b) x₀ = 0
          rw [← map_mul, hab, map_zero, LinearMap.zero_apply]
        rw [hker_bot, Submodule.mem_bot] at hmem_ker
        exact hx₀ hmem_ker }
  have hnontriv : Nontrivial (EnvAlg A) := by
    refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
    let v₀ : Vec p d := Pi.single ⟨0, hd⟩ 1
    have hv := LinearMap.congr_fun (congrArg Subtype.val h10) v₀
    have h1 : (1 : ZMod p) = 0 := by simpa [v₀, Pi.zero_apply] using congrFun hv ⟨0, hd⟩
    exact one_ne_zero h1
  let _ : NoZeroDivisors (EnvAlg A) := hno_zd
  let _ : Nontrivial (EnvAlg A) := hnontriv
  let _ : IsDomain (EnvAlg A) := NoZeroDivisors.to_isDomain (EnvAlg A)
  exact Finite.isDomain_to_isField (EnvAlg A)

noncomputable abbrev mkFieldEnvAlg {p d : ℕ} (N : Subgroup (GLE p d)) (h : IsField (EnvAlg N)) :
    Field (EnvAlg N) :=
  { (inferInstance : Ring (EnvAlg N)), h.toField with }

def envAlgUnitsToGLE {p d : ℕ} (N : Subgroup (GLE p d)) : (EnvAlg N)ˣ →* GLE p d where
  toFun u :=
    { val := u.1.1
      inv := u⁻¹.1.1
      val_inv := congrArg Subtype.val u.val_inv
      inv_val := congrArg Subtype.val u.inv_val }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma envAlgUnitsToGLE_injective {p d : ℕ} (N : Subgroup (GLE p d)) :
    Function.Injective (envAlgUnitsToGLE N) :=
  fun _ _ h => Units.ext (Subtype.ext (congrArg Units.val h))

lemma maxNormAb_eq_envAlgUnits {p d : ℕ} (hp : p.Prime) (_hd : 1 ≤ d)
    (M : Subgroup (GLE p d)) (hM_max : IsMaxSolvable M) :
    maxNormAb hp M = (envAlgUnitsToGLE (maxNormAb hp M)).range := by
  let A := maxNormAb hp M
  obtain ⟨⟨_, hA_comm, hA_norm⟩, _⟩ := maxNormAb_spec hp M
  let B := (envAlgUnitsToGLE A).range
  have hA_le_B : A ≤ B := fun a ha =>
    ⟨{ val := ⟨a.1, unit_val_mem_envAlg ha⟩
       inv := ⟨a⁻¹.1, unit_val_mem_envAlg (A.inv_mem ha)⟩
       val_inv := Subtype.ext a.val_inv
       inv_val := Subtype.ext a.inv_val }, rfl⟩
  have hB_comm : IsMulCommutative B :=
    ⟨⟨fun x y => by
      obtain ⟨u, hu⟩ := x.2
      obtain ⟨v, hv⟩ := y.2
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hu, ← hv, ← map_mul, ← map_mul]
      congr 1
      apply Units.ext
      exact envAlg_mul_comm_of_comm A hA_comm u.1 v.1⟩⟩
  have hB_norm : ∀ b ∈ B, ∀ g ∈ M, g * b * g⁻¹ ∈ B := by
    rintro _ ⟨u, rfl⟩ g hg
    have hu_vi : u.1.1 * u⁻¹.1.1 = 1 :=
      congrArg Subtype.val (congrArg Units.val (mul_inv_cancel u))
    have hu_iv : u⁻¹.1.1 * u.1.1 = 1 :=
      congrArg Subtype.val (congrArg Units.val (inv_mul_cancel u))
    refine ⟨{
      val := ⟨g.1 * u.1.1 * g⁻¹.1, conj_mem_envAlg hA_norm hg u.1.2⟩
      inv := ⟨g.1 * u⁻¹.1.1 * g⁻¹.1, conj_mem_envAlg hA_norm hg u⁻¹.1.2⟩
      val_inv := Subtype.ext (by
        calc (g.1 * u.1.1 * g⁻¹.1) * (g.1 * u⁻¹.1.1 * g⁻¹.1)
            = g.1 * u.1.1 * (g⁻¹.1 * g.1) * u⁻¹.1.1 * g⁻¹.1 := by simp only [mul_assoc]
          _ = g.1 * (u.1.1 * u⁻¹.1.1) * g⁻¹.1 := by
              rw [← Units.val_mul g⁻¹ g, inv_mul_cancel, Units.val_one, mul_one]
              simp only [mul_assoc]
          _ = 1 := by rw [hu_vi, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one])
      inv_val := Subtype.ext (by
        calc (g.1 * u⁻¹.1.1 * g⁻¹.1) * (g.1 * u.1.1 * g⁻¹.1)
            = g.1 * u⁻¹.1.1 * (g⁻¹.1 * g.1) * u.1.1 * g⁻¹.1 := by simp only [mul_assoc]
          _ = g.1 * (u⁻¹.1.1 * u.1.1) * g⁻¹.1 := by
              rw [← Units.val_mul g⁻¹ g, inv_mul_cancel, Units.val_one, mul_one]
              simp only [mul_assoc]
          _ = 1 := by rw [hu_iv, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]) }, ?_⟩
    apply Units.ext
    rfl
  exact (eq_maxNormAb_of_norm_comm hp hM_max hA_le_B hB_comm hB_norm).symm

/-- Conjugation action of `M` on `EnvAlg A`, with kernel `C_M = M ⊓ centralizer A` and
quotient of size `≤ f = Module.finrank (ZMod p) (EnvAlg A)` generated by 1 element. -/
lemma galois_quotient_bound_and_gen {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (M : Subgroup (GLE p d)) (hM_irr : IsIrreducibleSubgroup M)
    (hNotImp : ¬ HasImprimitiveDecomp M)
    (A : Subgroup (GLE p d)) (hA_comm : IsMulCommutative A)
    (hA_norm : ∀ a ∈ A, ∀ g ∈ M, g * a * g⁻¹ ∈ A) :
    haveI : Fact p.Prime := ⟨hp⟩
    let C_M := M ⊓ Subgroup.centralizer (A : Set (GLE p d))
    let f := Module.finrank (ZMod p) (EnvAlg A)
    (∀ g ∈ C_M, ∀ k : EnvAlg A, g.1 * k.1 = k.1 * g.1) ∧
    (∀ c ∈ C_M, ∀ g ∈ M, g * c * g⁻¹ ∈ C_M) ∧
    Nat.card M = Nat.card (M ⧸ C_M.subgroupOf M) * Nat.card C_M ∧
    Nat.card (M ⧸ C_M.subgroupOf M) ≤ f ∧
    ∃ g₀ ∈ M, M = C_M ⊔ Subgroup.zpowers g₀ := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Finite (EnvAlg A) := Finite.of_injective Subtype.val Subtype.val_injective
  let hField : Field (EnvAlg A) :=
    mkFieldEnvAlg A (isField_envAlg_of_homogeneous hp hd M hM_irr hNotImp A hA_comm hA_norm)
  let _ : Field (EnvAlg A) := hField
  let C_M : Subgroup (GLE p d) := M ⊓ Subgroup.centralizer (A : Set (GLE p d))
  let f := Module.finrank (ZMod p) (EnvAlg A)
  have hCM_comm_K : ∀ g ∈ C_M, ∀ k : EnvAlg A, g.1 * k.1 = k.1 * g.1 := by
    intro g ⟨_, hgC⟩ k
    let S_g : Subalgebra (ZMod p) (EndE p d) :=
      { carrier := {x : EndE p d | g.1 * x = x * g.1}
        mul_mem' := fun {x₁ x₂} h₁ h₂ => by
          change g.1 * (x₁ * x₂) = (x₁ * x₂) * g.1
          calc g.1 * (x₁ * x₂) = (g.1 * x₁) * x₂ := (mul_assoc _ _ _).symm
            _ = (x₁ * g.1) * x₂ := by rw [h₁]
            _ = x₁ * (g.1 * x₂) := mul_assoc _ _ _
            _ = (x₁ * x₂) * g.1 := by rw [h₂, mul_assoc]
        one_mem' := by change g.1 * 1 = 1 * g.1; rw [mul_one, one_mul]
        add_mem' := fun {x₁ x₂} h₁ h₂ => by
          change g.1 * (x₁ + x₂) = (x₁ + x₂) * g.1
          rw [mul_add, add_mul, h₁, h₂]
        zero_mem' := by change g.1 * 0 = 0 * g.1; rw [mul_zero, zero_mul]
        algebraMap_mem' := fun c => by
          change g.1 * (algebraMap (ZMod p) (EndE p d) c) = (algebraMap (ZMod p) (EndE p d) c) * g.1
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] }
    have hle : EnvAlg A ≤ S_g := Algebra.adjoin_le (by
      rintro _ ⟨a, ha, rfl⟩
      have hga : a * g = g * a := hgC a ha
      exact (congrArg Units.val hga).symm)
    exact hle k.2
  have hCM_norm : ∀ c ∈ C_M, ∀ g ∈ M, g * c * g⁻¹ ∈ C_M := by
    intro c ⟨hcM, hcC⟩ g hg
    refine ⟨M.mul_mem (M.mul_mem hg hcM) (M.inv_mem hg), fun a ha => ?_⟩
    have ha' : g⁻¹ * a * g ∈ A := by
      simpa [mul_assoc] using hA_norm a ha g⁻¹ (M.inv_mem hg)
    have hc' := hcC (g⁻¹ * a * g) ha'
    calc a * (g * c * g⁻¹) = g * ((g⁻¹ * a * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * a * g)) * g⁻¹ := by rw [hc']
      _ = (g * c * g⁻¹) * a := by group
  -- Conjugation action `galHom : M →* (EnvAlg A ≃ₐ[ZMod p] EnvAlg A)`
  let conjAlg (g : M) : EnvAlg A ≃ₐ[ZMod p] EnvAlg A :=
    { toFun := fun k => ⟨g.1.1 * k.1 * g.1⁻¹.1, conj_mem_envAlg hA_norm g.2 k.2⟩
      invFun := fun k => ⟨g.1⁻¹.1 * k.1 * g.1.1, by
        simpa using conj_mem_envAlg hA_norm (M.inv_mem g.2) k.2⟩
      left_inv := fun k => Subtype.ext (by
        calc g.1⁻¹.1 * (g.1.1 * k.1 * g.1⁻¹.1) * g.1.1
            = (g.1⁻¹.1 * g.1.1) * k.1 * (g.1⁻¹.1 * g.1.1) := by simp only [mul_assoc]
          _ = k.1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one])
      right_inv := fun k => Subtype.ext (by
        calc g.1.1 * (g.1⁻¹.1 * k.1 * g.1.1) * g.1⁻¹.1
            = (g.1.1 * g.1⁻¹.1) * k.1 * (g.1.1 * g.1⁻¹.1) := by simp only [mul_assoc]
          _ = k.1 := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one])
      map_mul' := fun x y => Subtype.ext (by
        change g.1.1 * (x.1 * y.1) * g.1⁻¹.1 = (g.1.1 * x.1 * g.1⁻¹.1) * (g.1.1 * y.1 * g.1⁻¹.1)
        calc g.1.1 * (x.1 * y.1) * g.1⁻¹.1
            = g.1.1 * x.1 * (g.1⁻¹.1 * g.1.1) * y.1 * g.1⁻¹.1 := by
                rw [← Units.val_mul g.1⁻¹ g.1, inv_mul_cancel, Units.val_one, mul_one]
                simp only [mul_assoc]
          _ = (g.1.1 * x.1 * g.1⁻¹.1) * (g.1.1 * y.1 * g.1⁻¹.1) := by simp only [mul_assoc])
      map_add' := fun x y => Subtype.ext (by
        change g.1.1 * (x.1 + y.1) * g.1⁻¹.1 = g.1.1 * x.1 * g.1⁻¹.1 + g.1.1 * y.1 * g.1⁻¹.1
        rw [mul_add, add_mul])
      commutes' := fun c => Subtype.ext (by
        change g.1.1 * (algebraMap (ZMod p) (EndE p d) c) * g.1⁻¹.1 = algebraMap (ZMod p) (EndE p d) c
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
          mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]) }
  let galHom : M →* (EnvAlg A ≃ₐ[ZMod p] EnvAlg A) :=
    { toFun := conjAlg
      map_one' := AlgEquiv.ext fun k => Subtype.ext (by
        change (1 : GLE p d).1 * k.1 * (1 : GLE p d)⁻¹.1 = k.1
        simp)
      map_mul' := fun g₁ g₂ => AlgEquiv.ext fun k => Subtype.ext (by
        change (g₁.1 * g₂.1).1 * k.1 * (g₁.1 * g₂.1)⁻¹.1 =
          g₁.1.1 * (g₂.1.1 * k.1 * g₂.1⁻¹.1) * g₁.1⁻¹.1
        rw [mul_inv_rev]
        simp only [Units.val_mul, mul_assoc]) }
  let C_sub := C_M.subgroupOf M
  have hker_eq : galHom.ker = C_sub := by
    ext g
    simp only [MonoidHom.mem_ker, C_sub, Subgroup.mem_subgroupOf]
    constructor
    · intro hg
      refine ⟨g.2, fun a ha => ?_⟩
      have hk := congrArg Subtype.val (AlgEquiv.congr_fun hg ⟨a.1, unit_val_mem_envAlg ha⟩)
      change g.1.1 * a.1 * g.1⁻¹.1 = a.1 at hk
      apply Units.ext
      calc a.1 * g.1.1 = (g.1.1 * a.1 * g.1⁻¹.1) * g.1.1 := by rw [hk]
        _ = g.1.1 * a.1 * (g.1⁻¹.1 * g.1.1) := by simp only [mul_assoc]
        _ = g.1.1 * a.1 := by
            rw [← Units.val_mul g.1⁻¹ g.1, inv_mul_cancel, Units.val_one, mul_one]
    · intro hgC
      apply AlgEquiv.ext
      intro k
      apply Subtype.ext
      change g.1.1 * k.1 * g.1⁻¹.1 = k.1
      rw [hCM_comm_K g.1 hgC k, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hCsub_norm : C_sub.Normal := by rw [← hker_eq]; exact galHom.normal_ker
  let _ : C_sub.Normal := hCsub_norm
  have hcard_mul : Nat.card M = Nat.card (M ⧸ C_sub) * Nat.card C_M := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup C_sub
    have heq_CM : Nat.card C_sub = Nat.card C_M :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rwa [heq_CM] at h1
  -- `QuotientGroup.kerLift galHom` embeds `M ⧸ galHom.ker` into `Gal(EnvAlg A / ZMod p)`!
  have hquot_le : Nat.card (M ⧸ C_sub) ≤ f := by
    rw [← hker_eq]
    have hbij_gal := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (EnvAlg A)
    have hcard_gal : Nat.card (EnvAlg A ≃ₐ[ZMod p] EnvAlg A) = f := by
      calc Nat.card (EnvAlg A ≃ₐ[ZMod p] EnvAlg A)
          = Nat.card (Fin f) := (Nat.card_congr (Equiv.ofBijective _ hbij_gal)).symm
        _ = f := Nat.card_fin f
    calc Nat.card (M ⧸ galHom.ker)
        ≤ Nat.card (EnvAlg A ≃ₐ[ZMod p] EnvAlg A) :=
          Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective galHom)
      _ = f := hcard_gal
  -- `galHom.range` is a subgroup of the cyclic group `EnvAlg A ≃ₐ[ZMod p] EnvAlg A`, hence cyclic!
  have hcyc_gal : IsCyclic (EnvAlg A ≃ₐ[ZMod p] EnvAlg A) := inferInstance
  let _ : IsCyclic galHom.range := Subgroup.isCyclic galHom.range
  obtain ⟨γ₀, hγ₀_gen⟩ := IsCyclic.exists_generator (α := galHom.range)
  obtain ⟨g₀_M, hg₀_eq⟩ := γ₀.2
  have hgen_M : M = C_M ⊔ Subgroup.zpowers g₀_M.1 := by
    apply le_antisymm
    · intro m hm
      obtain ⟨k_int, hk_int⟩ := hγ₀_gen ⟨galHom ⟨m, hm⟩, ⟨⟨m, hm⟩, rfl⟩⟩
      have hmap_eq : galHom (g₀_M ^ k_int) = galHom ⟨m, hm⟩ := by
        rw [map_zpow, hg₀_eq]
        exact congrArg Subtype.val hk_int
      have hker_mem : ⟨m, hm⟩ * (g₀_M ^ k_int)⁻¹ ∈ galHom.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hmap_eq, mul_inv_cancel]
      rw [hker_eq] at hker_mem
      have hc_mem : m * (g₀_M.1 ^ k_int)⁻¹ ∈ C_M := hker_mem
      have hm_prod : m = (m * (g₀_M.1 ^ k_int)⁻¹) * (g₀_M.1 ^ k_int) := by group
      rw [hm_prod]
      exact Subgroup.mul_mem_sup hc_mem ⟨k_int, rfl⟩
    · exact sup_le inf_le_left (Subgroup.zpowers_le.mpr g₀_M.2)
  exact ⟨hCM_comm_K, hCM_norm, hcard_mul, hquot_le, g₀_M.1, g₀_M.2, hgen_M⟩

/- ### Maximal `M`-normalized nilpotent subgroup `F_C ≤ C_M`, `F_C / A` abelian, and Order Bound -/

lemma nilpotent_sup_of_commute {α : Type*} [Group α]
    (F B : Subgroup α) [Group.IsNilpotent F] [Group.IsNilpotent B]
    (hcomm : ∀ f ∈ F, ∀ b ∈ B, f * b = b * f) :
    Group.IsNilpotent ↥(F ⊔ B) := by
  let φ : F × B →* ↥(F ⊔ B) :=
    { toFun := fun x => ⟨x.1.1 * x.2.1,
        mul_mem (Subgroup.mem_sup_left x.1.2) (Subgroup.mem_sup_right x.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by
        apply Subtype.ext
        have hc : y.1.1 * x.2.1 = x.2.1 * y.1.1 := hcomm y.1.1 y.1.2 x.2.1 x.2.2
        change (x.1.1 * y.1.1) * (x.2.1 * y.2.1) = (x.1.1 * x.2.1) * (y.1.1 * y.2.1)
        calc (x.1.1 * y.1.1) * (x.2.1 * y.2.1)
            = x.1.1 * (y.1.1 * x.2.1) * y.2.1 := by group
          _ = x.1.1 * (x.2.1 * y.1.1) * y.2.1 := by rw [hc]
          _ = (x.1.1 * x.2.1) * (y.1.1 * y.2.1) := by group }
  let ψ : F × B →* α := (F ⊔ B).subtype.comp φ
  have hle : F ⊔ B ≤ ψ.range := by
    refine sup_le ?_ ?_
    · intro f hf; exact ⟨(⟨f, hf⟩, 1), by simp [ψ, φ]⟩
    · intro b hb; exact ⟨(1, ⟨b, hb⟩), by simp [ψ, φ]⟩
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨x, hx⟩ := hle y.2
    exact ⟨x, Subtype.ext hx⟩
  exact Group.nilpotent_of_surjective φ hsurj

lemma exists_abelian_min_normal_le {Q : Type*} [Group Q] [Finite Q] [Group.IsSolvable Q]
    (K : Subgroup Q) [hK : K.Normal] (hne : K ≠ ⊥) :
    ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ N ≤ K ∧ IsMulCommutative N := by
  classical
  let _ : Finite (Subgroup Q) :=
    Finite.of_injective (fun H : Subgroup Q => (H : Set Q)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup Q → Subgroup Q → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  let S := {N : Subgroup Q | N.Normal ∧ N ≠ ⊥ ∧ N ≤ K}
  obtain ⟨N, ⟨hNn, hNne, hNK⟩, hmin⟩ := wf.has_min S ⟨K, hK, hne, le_rfl⟩
  let _ : N.Normal := hNn
  have hlt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hNne
  have hcomm_eq : ⁅N, N⁆ = ⊥ := by
    by_contra hcb
    exact hmin ⁅N, N⁆ ⟨inferInstance, hcb, hlt.le.trans hNK⟩ hlt
  exact ⟨N, hNn, hNne, hNK, Subgroup.commutator_self_eq_bot_iff.mp hcomm_eq⟩

lemma nilpotent_of_commutator_le_center {G : Type*} [Group G]
    (h : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center G) :
    Group.IsNilpotent G := by
  apply Group.of_quotient_center_nilpotent
  let QZ := G ⧸ Subgroup.center G
  have hcomm : ∀ u v : QZ, u * v = v * u := by
    intro u v
    refine QuotientGroup.induction_on u (fun x => QuotientGroup.induction_on v (fun y => ?_))
    change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
    rw [QuotientGroup.eq]
    have hz := h y⁻¹ x⁻¹
    have heq : y⁻¹ * x⁻¹ * y⁻¹⁻¹ * x⁻¹⁻¹ = (x * y)⁻¹ * (y * x) := by group
    rwa [heq] at hz
  letI : CommGroup QZ := { (inferInstance : Group QZ) with mul_comm := hcomm }
  infer_instance

lemma exists_fc_of_homogeneous {p d : ℕ} (hp : p.Prime)
    (M : Subgroup (GLE p d)) (hM_max : IsMaxSolvable M) :
    let A := maxNormAb hp M
    let C_M := M ⊓ Subgroup.centralizer (A : Set (GLE p d))
    ∃ F_C : Subgroup (GLE p d),
      A ≤ F_C ∧ F_C ≤ C_M ∧ Group.IsNilpotent F_C ∧
      (∀ x ∈ F_C, ∀ g ∈ M, g * x * g⁻¹ ∈ F_C) ∧
      (∀ F' : Subgroup (GLE p d), F' ≤ C_M → Group.IsNilpotent F' →
        (∀ x ∈ F', ∀ g ∈ M, g * x * g⁻¹ ∈ F') → F_C ≤ F' → F' = F_C) ∧
      C_M ⊓ Subgroup.centralizer (F_C : Set (GLE p d)) ≤ F_C ∧
      F_C ⊓ Subgroup.centralizer (F_C : Set (GLE p d)) = A := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Finite (Subgroup (GLE p d)) :=
    Finite.of_injective (fun H : Subgroup (GLE p d) => (H : Set (GLE p d))) SetLike.coe_injective
  let A := maxNormAb hp M
  obtain ⟨⟨hA_le_M, hA_comm, hA_norm⟩, _⟩ := maxNormAb_spec hp M
  let C_M := M ⊓ Subgroup.centralizer (A : Set (GLE p d))
  have hA_le_CM : A ≤ C_M := fun a ha => ⟨hA_le_M ha, fun b hb =>
    congrArg Subtype.val (hA_comm.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)⟩
  have hCM_norm : ∀ c ∈ C_M, ∀ g ∈ M, g * c * g⁻¹ ∈ C_M := by
    intro c ⟨hcM, hcC⟩ g hg
    refine ⟨M.mul_mem (M.mul_mem hg hcM) (M.inv_mem hg), fun a ha => ?_⟩
    have ha' : g⁻¹ * a * g ∈ A := by simpa [mul_assoc] using hA_norm a ha g⁻¹ (M.inv_mem hg)
    have hc' := hcC (g⁻¹ * a * g) ha'
    calc a * (g * c * g⁻¹) = g * ((g⁻¹ * a * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * a * g)) * g⁻¹ := by rw [hc']
      _ = (g * c * g⁻¹) * a := by group
  have hA_nil : Group.IsNilpotent A := by
    letI : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_comm.is_comm.comm }
    infer_instance
  let S : Set (Subgroup (GLE p d)) :=
    {F | F ≤ C_M ∧ Group.IsNilpotent F ∧ ∀ x ∈ F, ∀ g ∈ M, g * x * g⁻¹ ∈ F}
  let _ : Fintype S := Fintype.ofFinite S
  have hA_in_S : A ∈ S := ⟨hA_le_CM, hA_nil, hA_norm⟩
  obtain ⟨F_C, hFC_in_fin, hFC_max⟩ :=
    Finset.exists_max_image S.toFinset (fun F : Subgroup (GLE p d) => Nat.card F)
      (Set.toFinset_nonempty.mpr ⟨A, hA_in_S⟩)
  obtain ⟨hFC_le_CM, hFC_nil, hFC_norm⟩ := (Set.mem_toFinset (s := S)).mp hFC_in_fin
  let _ : Group.IsNilpotent F_C := hFC_nil
  have eq_of_le_S : ∀ F' ∈ S, F_C ≤ F' → F' = F_C := by
    intro F' hF' hle
    have hcard_le : Nat.card F' ≤ Nat.card F_C := hFC_max F' ((Set.mem_toFinset (s := S)).mpr hF')
    let inc : F_C → F' := fun x => ⟨x.1, hle x.2⟩
    have hinc_inj : Function.Injective inc := by
      intro x y h; apply Subtype.ext; exact congrArg (Subtype.val : F' → GLE p d) h
    let _ : Fintype F_C := Fintype.ofFinite _
    let _ : Fintype F' := Fintype.ofFinite _
    have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
      ⟨hinc_inj, le_antisymm (Fintype.card_le_of_injective inc hinc_inj)
        (by rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card])⟩
    apply le_antisymm _ hle
    intro y hy
    obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
    have hxy : x.1 = y := congrArg Subtype.val hx
    rw [← hxy]; exact x.2
  have hA_le_FC : A ≤ F_C := by
    let _ : Group.IsNilpotent A := hA_nil
    have hcomm_FA : ∀ x ∈ F_C, ∀ a ∈ A, x * a = a * x := fun x hx a ha =>
      ((hFC_le_CM hx).2 a ha).symm
    have hsup_nil : Group.IsNilpotent ↥(F_C ⊔ A) := nilpotent_sup_of_commute F_C A hcomm_FA
    have hsup_norm : ∀ y ∈ F_C ⊔ A, ∀ g ∈ M, g * y * g⁻¹ ∈ F_C ⊔ A := by
      intro y hy g hg
      let C_conj : Subgroup (GLE p d) :=
        { carrier := {z | g * z * g⁻¹ ∈ F_C ⊔ A}
          one_mem' := by simp
          mul_mem' := fun {z₁ z₂} h₁ h₂ => by
            have heq : g * (z₁ * z₂) * g⁻¹ = (g * z₁ * g⁻¹) * (g * z₂ * g⁻¹) := by group
            change g * (z₁ * z₂) * g⁻¹ ∈ F_C ⊔ A
            rw [heq]; exact mul_mem h₁ h₂
          inv_mem' := fun {z} hz => by
            have heq : g * z⁻¹ * g⁻¹ = (g * z * g⁻¹)⁻¹ := by group
            change g * z⁻¹ * g⁻¹ ∈ F_C ⊔ A
            rw [heq]; exact inv_mem hz }
      have hle_conj : F_C ⊔ A ≤ C_conj := sup_le
        (fun x hx => Subgroup.mem_sup_left (hFC_norm x hx g hg))
        (fun a ha => Subgroup.mem_sup_right (hA_norm a ha g hg))
      exact hle_conj hy
    have hsup_S : F_C ⊔ A ∈ S := ⟨sup_le hFC_le_CM hA_le_CM, hsup_nil, hsup_norm⟩
    exact le_sup_right.trans (eq_of_le_S (F_C ⊔ A) hsup_S le_sup_left).le
  let C₀ := C_M ⊓ Subgroup.centralizer (F_C : Set (GLE p d))
  have hC₀_le_FC : C₀ ≤ F_C := by
    by_contra hnotle
    let _ : Group.IsSolvable M := hM_max.1
    let FC_M := F_C.subgroupOf M
    have hFCM_norm : FC_M.Normal := ⟨fun x hx g => hFC_norm x.1 hx g.1 g.2⟩
    let _ : FC_M.Normal := hFCM_norm
    let C₀_M := C₀.subgroupOf M
    have hC₀M_norm : C₀_M.Normal := ⟨fun x ⟨hxCM, hxCF⟩ g => by
      refine ⟨hCM_norm x.1 hxCM g.1 g.2, fun f hf => ?_⟩
      have hf' : g.1⁻¹ * f * g.1 ∈ F_C := by
        simpa [mul_assoc] using hFC_norm f hf g.1⁻¹ (M.inv_mem g.2)
      have hc' : (g.1⁻¹ * f * g.1) * x.1 = x.1 * (g.1⁻¹ * f * g.1) := hxCF (g.1⁻¹ * f * g.1) hf'
      calc f * (g.1 * x.1 * g.1⁻¹) = g.1 * ((g.1⁻¹ * f * g.1) * x.1) * g.1⁻¹ := by group
        _ = g.1 * (x.1 * (g.1⁻¹ * f * g.1)) * g.1⁻¹ := by rw [hc']
        _ = (g.1 * x.1 * g.1⁻¹) * f := by group⟩
    let _ : C₀_M.Normal := hC₀M_norm
    let π := QuotientGroup.mk' FC_M
    let K_q := C₀_M.map π
    have hKq_norm : K_q.Normal := ⟨fun y hy q => by
      obtain ⟨c, hc, rfl⟩ := hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective FC_M q
      exact ⟨g * c * g⁻¹, hC₀M_norm.conj_mem c hc g, by simp [π, map_mul, map_inv]⟩⟩
    let _ : K_q.Normal := hKq_norm
    have hKq_ne : K_q ≠ ⊥ := by
      intro hbot
      apply hnotle
      intro c hc
      have hcM : c ∈ M := hc.1.1
      have hmem : π ⟨c, hcM⟩ ∈ K_q := ⟨⟨c, hcM⟩, hc, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact (QuotientGroup.eq_one_iff (⟨c, hcM⟩ : M)).mp hmem
    obtain ⟨N_q, hNq_norm, hNq_ne, hNq_le, hNq_comm⟩ := exists_abelian_min_normal_le K_q hKq_ne
    let B_M : Subgroup M := C₀_M ⊓ N_q.comap π
    let B : Subgroup (GLE p d) := B_M.map M.subtype
    have hB_le_C₀ : B ≤ C₀ := by rintro _ ⟨b, hb, rfl⟩; exact hb.1
    have hB_norm : ∀ x ∈ B, ∀ g ∈ M, g * x * g⁻¹ ∈ B := by
      rintro _ ⟨b, ⟨hbC₀, hbNq⟩, rfl⟩ g hg
      let gM : M := ⟨g, hg⟩
      refine ⟨gM * b * gM⁻¹, ⟨hC₀M_norm.conj_mem b hbC₀ gM, ?_⟩, rfl⟩
      change π (gM * b * gM⁻¹) ∈ N_q
      rw [map_mul, map_mul, map_inv]
      exact hNq_norm.conj_mem (π b) hbNq (π gM)
    have hB_nil : Group.IsNilpotent B := by
      apply nilpotent_of_commutator_le_center
      intro x y
      obtain ⟨xM, ⟨_, hxN⟩, hxe⟩ := x.2
      obtain ⟨yM, ⟨_, hyN⟩, hye⟩ := y.2
      have hxy_comm : (⟨π xM, hxN⟩ : N_q) * ⟨π yM, hyN⟩ = ⟨π yM, hyN⟩ * ⟨π xM, hxN⟩ :=
        hNq_comm.is_comm.comm _ _
      have hπ_eq : π xM * π yM = π yM * π xM := congrArg Subtype.val hxy_comm
      have hmem_FC : (x * y * x⁻¹ * y⁻¹ : B).1 ∈ F_C := by
        have hxe' : xM.1 = x.1 := hxe
        have hye' : yM.1 = y.1 := hye
        have hval : (x * y * x⁻¹ * y⁻¹ : B).1 = (xM * yM * xM⁻¹ * yM⁻¹ : M).1 := by
          change x.1 * y.1 * x.1⁻¹ * y.1⁻¹ = xM.1 * yM.1 * xM.1⁻¹ * yM.1⁻¹
          rw [← hxe', ← hye']
        rw [hval]
        change xM * yM * xM⁻¹ * yM⁻¹ ∈ FC_M
        rw [← QuotientGroup.eq_one_iff]
        change π (xM * yM * xM⁻¹ * yM⁻¹) = 1
        simp only [map_mul, map_inv, hπ_eq]
        group
      rw [Subgroup.mem_center_iff]
      intro z
      apply Subtype.ext
      exact ((hB_le_C₀ z.2).2 _ hmem_FC).symm
    let _ : Group.IsNilpotent B := hB_nil
    have hFB_nil : Group.IsNilpotent ↥(F_C ⊔ B) :=
      nilpotent_sup_of_commute F_C B (fun f hf b hb => (hB_le_C₀ hb).2 f hf)
    have hFB_norm : ∀ y ∈ F_C ⊔ B, ∀ g ∈ M, g * y * g⁻¹ ∈ F_C ⊔ B := by
      intro y hy g hg
      let C_conj : Subgroup (GLE p d) :=
        { carrier := {z | g * z * g⁻¹ ∈ F_C ⊔ B}
          one_mem' := by simp
          mul_mem' := fun {z₁ z₂} h₁ h₂ => by
            have heq : g * (z₁ * z₂) * g⁻¹ = (g * z₁ * g⁻¹) * (g * z₂ * g⁻¹) := by group
            change g * (z₁ * z₂) * g⁻¹ ∈ F_C ⊔ B
            rw [heq]; exact mul_mem h₁ h₂
          inv_mem' := fun {z} hz => by
            have heq : g * z⁻¹ * g⁻¹ = (g * z * g⁻¹)⁻¹ := by group
            change g * z⁻¹ * g⁻¹ ∈ F_C ⊔ B
            rw [heq]; exact inv_mem hz }
      have hle_conj : F_C ⊔ B ≤ C_conj := sup_le
        (fun x hx => Subgroup.mem_sup_left (hFC_norm x hx g hg))
        (fun b hb => Subgroup.mem_sup_right (hB_norm b hb g hg))
      exact hle_conj hy
    have hFB_S : F_C ⊔ B ∈ S :=
      ⟨sup_le hFC_le_CM (hB_le_C₀.trans inf_le_left), hFB_nil, hFB_norm⟩
    have hB_le_FC : B ≤ F_C := le_sup_right.trans (eq_of_le_S (F_C ⊔ B) hFB_S le_sup_left).le
    apply hNq_ne
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨cM, hcC₀, rfl⟩ := hNq_le hq
    have hcB : cM.1 ∈ B := ⟨cM, ⟨hcC₀, hq⟩, rfl⟩
    have hcFC : cM ∈ FC_M := hB_le_FC hcB
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff cM).mpr hcFC
  let Z_FC := F_C ⊓ Subgroup.centralizer (F_C : Set (GLE p d))
  have hA_le_ZFC : A ≤ Z_FC := fun a ha =>
    ⟨hA_le_FC ha, fun x hx => ((hFC_le_CM hx).2 a ha).symm⟩
  have hZFC_comm : IsMulCommutative Z_FC :=
    ⟨⟨fun x y => Subtype.ext (y.2.2 x.1 x.2.1)⟩⟩
  have hZFC_norm : ∀ z ∈ Z_FC, ∀ g ∈ M, g * z * g⁻¹ ∈ Z_FC := by
    intro z ⟨hzF, hzC⟩ g hg
    refine ⟨hFC_norm z hzF g hg, fun x hx => ?_⟩
    have hx' : g⁻¹ * x * g ∈ F_C := by simpa [mul_assoc] using hFC_norm x hx g⁻¹ (M.inv_mem hg)
    have hz' := hzC (g⁻¹ * x * g) hx'
    calc x * (g * z * g⁻¹) = g * ((g⁻¹ * x * g) * z) * g⁻¹ := by group
      _ = g * (z * (g⁻¹ * x * g)) * g⁻¹ := by rw [hz']
      _ = (g * z * g⁻¹) * x := by group
  have hZFC_eq_A : Z_FC = A := eq_maxNormAb_of_norm_comm hp hM_max hA_le_ZFC hZFC_comm hZFC_norm
  exact ⟨F_C, hA_le_FC, hFC_le_CM, hFC_nil, hFC_norm,
    fun F' h1 h2 h3 hle => eq_of_le_S F' ⟨h1, h2, h3⟩ hle, hC₀_le_FC, hZFC_eq_A⟩

lemma inf_center_ne_bot_of_normal_nilpotent {G : Type*} [Group G] [Group.IsNilpotent G]
    (N : Subgroup G) [hN : N.Normal] (hne : N ≠ ⊥) :
    N ⊓ Subgroup.center G ≠ ⊥ := by
  obtain ⟨n, hn_top⟩ := (inferInstance : Group.IsNilpotent G)
  have hmain : ∀ k : ℕ, N ⊓ Subgroup.upperCentralSeries G k ≠ ⊥ → N ⊓ Subgroup.center G ≠ ⊥ := by
    intro k
    induction k with
    | zero =>
      intro h0
      rw [Subgroup.upperCentralSeries_zero, inf_bot_eq] at h0
      exact (h0 rfl).elim
    | succ k ih =>
      intro hk1
      by_cases hk : N ⊓ Subgroup.upperCentralSeries G k = ⊥
      · intro hbot
        apply hk1
        rw [eq_bot_iff]
        intro x ⟨hxN, hxk1⟩
        have hx_cent : x ∈ Subgroup.center G := by
          rw [Subgroup.mem_center_iff]
          intro g
          have hcomm_mem : x * g * x⁻¹ * g⁻¹ ∈ N ⊓ Subgroup.upperCentralSeries G k := by
            refine ⟨?_, (Subgroup.mem_upperCentralSeries_succ_iff.mp hxk1) g⟩
            have heq : x * g * x⁻¹ * g⁻¹ = x * (g * x⁻¹ * g⁻¹) := by group
            rw [heq]
            exact N.mul_mem hxN (hN.conj_mem x⁻¹ (N.inv_mem hxN) g)
          rw [hk, Subgroup.mem_bot] at hcomm_mem
          calc g * x = (x * g * x⁻¹ * g⁻¹)⁻¹ * (x * g) := by group
            _ = 1⁻¹ * (x * g) := by rw [hcomm_mem]
            _ = x * g := by group
        have hmem_z : x ∈ N ⊓ Subgroup.center G := ⟨hxN, hx_cent⟩
        rwa [hbot] at hmem_z
      · exact ih hk
  apply hmain n
  rwa [hn_top, inf_top_eq]

lemma card_monoidHom_into_cyclic_le {Q C : Type*} [CommGroup Q] [Finite Q]
    [CommGroup C] [Finite C] [IsCyclic C] :
    Nat.card (Q →* C) ≤ Nat.card Q := by
  classical
  obtain ⟨ι, hfin_ι, n, hn_gt1, ⟨eQ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Q
  let _ : Fintype ι := hfin_ι
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Finite (Q →* C) :=
    Finite.of_injective (fun φ : Q →* C => (φ : Q → C)) DFunLike.coe_injective
  let Root (i : ι) := {c : C // c ^ (n i) = 1}
  let toRoots (φ : Q →* C) : ∀ i : ι, Root i := fun i =>
    ⟨φ (eQ.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))), by
      rw [← map_pow, ← map_pow, ← Pi.mulSingle_pow]
      have hpow0 : (Multiplicative.ofAdd (1 : ZMod (n i))) ^ (n i) = 1 := by
        change Multiplicative.ofAdd ((n i) • (1 : ZMod (n i))) = 1
        simp
      rw [hpow0, Pi.mulSingle_one, map_one, map_one]⟩
  have htoRoots_inj : Function.Injective toRoots := by
    intro φ₁ φ₂ h
    ext q
    obtain ⟨f, rfl⟩ := eQ.symm.surjective q
    have hf_prod : f = ∏ i : ι, Pi.mulSingle i (f i) := by
      funext j
      rw [Finset.prod_apply]
      have hterm : ∀ i : ι,
          Pi.mulSingle (M := fun k => Multiplicative (ZMod (n k))) i (f i) j =
            if i = j then f j else 1 := fun i => by
        by_cases hij : j = i
        · subst hij
          rw [Pi.mulSingle_eq_same, if_pos rfl]
        · rw [Pi.mulSingle_eq_of_ne hij, if_neg (Ne.symm hij)]
      simp_rw [hterm]
      simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]
    rw [hf_prod, map_prod eQ.symm, map_prod φ₁, map_prod φ₂]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hni_pos : 0 < n i := by have := hn_gt1 i; omega
    have : NeZero (n i) := ⟨hni_pos.ne'⟩
    let m_val : ℕ := (Multiplicative.toAdd (f i)).val
    have hfi_pow : f i = (Multiplicative.ofAdd (1 : ZMod (n i))) ^ m_val := by
      change f i = Multiplicative.ofAdd (m_val • (1 : ZMod (n i)))
      simp [m_val]
    rw [hfi_pow, Pi.mulSingle_pow, map_pow, map_pow, map_pow]
    have hi_eq : (toRoots φ₁ i).1 = (toRoots φ₂ i).1 := congrArg Subtype.val (congrFun h i)
    exact congrArg (· ^ m_val) hi_eq
  have hcard_roots : ∀ i : ι, Nat.card (Root i) ≤ n i := by
    intro i
    have hni_pos : 0 < n i := by have := hn_gt1 i; omega
    let S_fin : Finset C := Finset.univ.filter (fun c : C => c ^ (n i) = 1)
    have hle_fin : S_fin.card ≤ n i := IsCyclic.card_pow_eq_one_le hni_pos
    have heq_card : Nat.card (Root i) = S_fin.card := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_congr
        { toFun := fun (x : Root i) => (⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩ : S_fin)
          invFun := fun (y : S_fin) => (⟨y.1, (Finset.mem_filter.mp y.2).2⟩ : Root i)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }).trans (Fintype.card_coe S_fin)
    rwa [heq_card]
  calc Nat.card (Q →* C)
      ≤ Nat.card (∀ i : ι, Root i) := Nat.card_le_card_of_injective toRoots htoRoots_inj
    _ = ∏ i : ι, Nat.card (Root i) := Nat.card_pi
    _ ≤ ∏ i : ι, n i := Finset.prod_le_prod' fun i _ => hcard_roots i
    _ = ∏ i : ι, Nat.card (Multiplicative (ZMod (n i))) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hni_pos : 0 < n i := by have := hn_gt1 i; omega
        have : NeZero (n i) := ⟨hni_pos.ne'⟩
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    _ = Nat.card (∀ i : ι, Multiplicative (ZMod (n i))) := Nat.card_pi.symm
    _ = Nat.card Q := Nat.card_congr eQ.symm

/-- `F_C / A` is abelian: `[F_C, F_C] ≤ A`! -/
lemma fc_commutator_le_maxNormAb {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (M : Subgroup (GLE p d)) (hM_max : IsMaxSolvable M)
    (hM_irr : IsIrreducibleSubgroup M) (hNotImp : ¬ HasImprimitiveDecomp M)
    (F_C : Subgroup (GLE p d))
    (hA_le_FC : maxNormAb hp M ≤ F_C)
    (hFC_le_CM : F_C ≤ M ⊓ Subgroup.centralizer ((maxNormAb hp M) : Set (GLE p d)))
    (hFC_nil : Group.IsNilpotent F_C)
    (hFC_norm : ∀ x ∈ F_C, ∀ g ∈ M, g * x * g⁻¹ ∈ F_C) :
    ∀ x ∈ F_C, ∀ y ∈ F_C, x * y * x⁻¹ * y⁻¹ ∈ maxNormAb hp M := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Finite (EnvAlg (maxNormAb hp M)) := Finite.of_injective Subtype.val Subtype.val_injective
  let A := maxNormAb hp M
  obtain ⟨⟨_, hA_comm, hA_norm⟩, _⟩ := maxNormAb_spec hp M
  have hA_cent_FC : ∀ a ∈ A, ∀ y ∈ F_C, a * y = y * a := fun a ha y hy =>
    (hFC_le_CM hy).2 a ha
  -- Define `E₂ := {x ∈ F_C | ∀ y ∈ F_C, x * y * x⁻¹ * y⁻¹ ∈ A}` (preimage of `Z(F_C / A)`)
  let E₂ : Subgroup (GLE p d) :=
    { carrier := {x | x ∈ F_C ∧ ∀ y ∈ F_C, x * y * x⁻¹ * y⁻¹ ∈ A}
      one_mem' := ⟨F_C.one_mem, fun y _ => by simp⟩
      mul_mem' := fun {x₁ x₂} ⟨hx₁F, hx₁⟩ ⟨hx₂F, hx₂⟩ => ⟨F_C.mul_mem hx₁F hx₂F, fun y hy => by
        have c₂ := hx₂ y hy
        have c₁ := hx₁ y hy
        have hcomm_c₂ := hA_cent_FC _ c₂ x₁ hx₁F
        have hrew : (x₁ * x₂) * y * (x₁ * x₂)⁻¹ * y⁻¹ =
            (x₁ * (x₂ * y * x₂⁻¹ * y⁻¹)) * (y * x₁⁻¹ * y⁻¹) := by group
        have hrew2 : ((x₂ * y * x₂⁻¹ * y⁻¹) * x₁) * (y * x₁⁻¹ * y⁻¹) =
            (x₂ * y * x₂⁻¹ * y⁻¹) * (x₁ * y * x₁⁻¹ * y⁻¹) := by group
        rw [hrew, ← hcomm_c₂, hrew2]
        exact A.mul_mem c₂ c₁⟩
      inv_mem' := fun {x} ⟨hxF, hx⟩ => ⟨F_C.inv_mem hxF, fun y hy => by
        have c := A.inv_mem (hx y hy)
        have hc_eq : (x * y * x⁻¹ * y⁻¹)⁻¹ = y * x * y⁻¹ * x⁻¹ := by group
        rw [hc_eq] at c
        have hcomm_c := hA_cent_FC _ c x⁻¹ (F_C.inv_mem hxF)
        have hrew : x⁻¹ * y * x⁻¹⁻¹ * y⁻¹ = x⁻¹ * (y * x * y⁻¹ * x⁻¹) * x := by group
        have hrew2 : ((y * x * y⁻¹ * x⁻¹) * x⁻¹) * x = y * x * y⁻¹ * x⁻¹ := by group
        rw [hrew, ← hcomm_c, hrew2]
        exact c⟩ }
  have hA_le_E₂ : A ≤ E₂ := fun a ha =>
    ⟨hA_le_FC ha, fun y hy => by
      have h1 : a * y * a⁻¹ * y⁻¹ = (a * y) * (y * a)⁻¹ := by group
      rw [h1, hA_cent_FC a ha y hy, mul_inv_cancel]
      exact A.one_mem⟩
  have hE₂_le_FC : E₂ ≤ F_C := fun _ h => h.1
  have hE₂_norm : ∀ x ∈ E₂, ∀ g ∈ M, g * x * g⁻¹ ∈ E₂ := by
    intro x ⟨hxF, hx⟩ g hg
    refine ⟨hFC_norm x hxF g hg, fun y hy => ?_⟩
    have hy' : g⁻¹ * y * g ∈ F_C := by simpa [mul_assoc] using hFC_norm y hy g⁻¹ (M.inv_mem hg)
    have hc := hA_norm _ (hx _ hy') g hg
    have heq : g * (x * (g⁻¹ * y * g) * x⁻¹ * (g⁻¹ * y * g)⁻¹) * g⁻¹ =
        (g * x * g⁻¹) * y * (g * x * g⁻¹)⁻¹ * y⁻¹ := by group
    rwa [heq] at hc
  let C_E₂ : Subgroup (GLE p d) := F_C ⊓ Subgroup.centralizer (E₂ : Set (GLE p d))
  -- `E₂ ⊓ C_E₂` is abelian, contains `A`, and is normalized by `M`, hence `= A`!
  have hZ_E₂_eq_A : E₂ ⊓ C_E₂ = A := by
    apply eq_maxNormAb_of_norm_comm hp hM_max
    · exact fun a ha => ⟨hA_le_E₂ ha, hA_le_FC ha, fun e he => (hA_cent_FC a ha e he.1).symm⟩
    · exact ⟨⟨fun u v => Subtype.ext (v.2.2.2 u.1 u.2.1)⟩⟩
    · intro z ⟨hzE, hzF, hzC⟩ g hg
      refine ⟨hE₂_norm z hzE g hg, hFC_norm z hzF g hg, fun e he => ?_⟩
      have he' : g⁻¹ * e * g ∈ E₂ := by simpa [mul_assoc] using hE₂_norm e he g⁻¹ (M.inv_mem hg)
      have hz' := hzC (g⁻¹ * e * g) he'
      calc e * (g * z * g⁻¹) = g * ((g⁻¹ * e * g) * z) * g⁻¹ := by group
        _ = g * (z * (g⁻¹ * e * g)) * g⁻¹ := by rw [hz']
        _ = (g * z * g⁻¹) * e := by group
  -- Show `C_E₂ ≤ A` using `inf_center_ne_bot_of_normal_nilpotent` on `F_C ⧸ A_F`!
  let _ : Group.IsNilpotent F_C := hFC_nil
  let A_F := A.subgroupOf F_C
  have hAF_norm : A_F.Normal := ⟨fun a ha y => by
    change y.1 * a.1 * y.1⁻¹ ∈ A
    rw [← hA_cent_FC a.1 ha y.1 y.2, mul_inv_cancel_right]
    exact ha⟩
  let _ : A_F.Normal := hAF_norm
  let Q_F := F_C ⧸ A_F
  let _ : Group.IsNilpotent Q_F :=
    Group.nilpotent_of_surjective (QuotientGroup.mk' A_F) (QuotientGroup.mk'_surjective A_F)
  have hCE₂_le_A : C_E₂ ≤ A := by
    by_contra hnot
    let CE₂_F := C_E₂.subgroupOf F_C
    have hCE₂F_norm : CE₂_F.Normal := ⟨fun c ⟨hcF, hcC⟩ y => by
      refine ⟨F_C.mul_mem (F_C.mul_mem y.2 hcF) (F_C.inv_mem y.2), fun e he => ?_⟩
      have he' : y.1⁻¹ * e * y.1 ∈ E₂ := by
        simpa [mul_assoc] using hE₂_norm e he y.1⁻¹ (M.inv_mem (hFC_le_CM y.2).1)
      have hc' : (y.1⁻¹ * e * y.1) * c.1 = c.1 * (y.1⁻¹ * e * y.1) := hcC (y.1⁻¹ * e * y.1) he'
      calc e * (y.1 * c.1 * y.1⁻¹) = y.1 * ((y.1⁻¹ * e * y.1) * c.1) * y.1⁻¹ := by group
        _ = y.1 * (c.1 * (y.1⁻¹ * e * y.1)) * y.1⁻¹ := by rw [hc']
        _ = (y.1 * c.1 * y.1⁻¹) * e := by group⟩
    let _ : CE₂_F.Normal := hCE₂F_norm
    let πF := QuotientGroup.mk' A_F
    let N_q := CE₂_F.map πF
    have hNq_norm : N_q.Normal := ⟨fun q hq y => by
      obtain ⟨c, hc, rfl⟩ := hq
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective A_F y
      exact ⟨u * c * u⁻¹, hCE₂F_norm.conj_mem c hc u, by simp [πF, map_mul, map_inv]⟩⟩
    let _ : N_q.Normal := hNq_norm
    have hNq_ne : N_q ≠ ⊥ := by
      intro hbot
      apply hnot
      intro c hc
      have hmem : πF ⟨c, hc.1⟩ ∈ N_q := ⟨⟨c, hc.1⟩, hc, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact (QuotientGroup.eq_one_iff (⟨c, hc.1⟩ : F_C)).mp hmem
    have hinf_ne := inf_center_ne_bot_of_normal_nilpotent N_q hNq_ne
    apply hinf_ne
    rw [eq_bot_iff]
    intro q ⟨⟨c, hcCE₂, hcq⟩, hq_cent⟩
    rw [← hcq] at hq_cent ⊢
    have hc_E₂ : c.1 ∈ E₂ := by
      refine ⟨c.2, fun y hy => ?_⟩
      have hcent_y := Subgroup.mem_center_iff.mp hq_cent (πF ⟨y⁻¹, F_C.inv_mem hy⟩)
      rw [← map_mul, ← map_mul] at hcent_y
      change QuotientGroup.mk (s := A_F) (⟨y⁻¹, F_C.inv_mem hy⟩ * c) =
        QuotientGroup.mk (s := A_F) (c * ⟨y⁻¹, F_C.inv_mem hy⟩) at hcent_y
      rw [QuotientGroup.eq] at hcent_y
      have hc0 : (⟨y⁻¹, F_C.inv_mem hy⟩ * c)⁻¹ * (c * ⟨y⁻¹, F_C.inv_mem hy⟩) ∈ A_F := hcent_y
      have hc1 : c.1⁻¹ * y * c.1 * y⁻¹ ∈ A := by
        have heq : (y⁻¹ * c.1)⁻¹ * (c.1 * y⁻¹) = c.1⁻¹ * y * c.1 * y⁻¹ := by group
        change (y⁻¹ * c.1)⁻¹ * (c.1 * y⁻¹) ∈ A at hc0
        rwa [heq] at hc0
      have hc_comm := hA_cent_FC _ hc1 c.1 c.2
      have hc2 : (c.1 * y * c.1⁻¹ * y⁻¹)⁻¹ = c.1 * (c.1⁻¹ * y * c.1 * y⁻¹) * c.1⁻¹ := by group
      have hc3 : c.1 * (c.1⁻¹ * y * c.1 * y⁻¹) * c.1⁻¹ = c.1⁻¹ * y * c.1 * y⁻¹ := by
        rw [← hc_comm, mul_inv_cancel_right]
      have hinv_A : (c.1 * y * c.1⁻¹ * y⁻¹)⁻¹ ∈ A := by rw [hc2, hc3]; exact hc1
      simpa using A.inv_mem hinv_A
    have hc_A : c.1 ∈ A := hZ_E₂_eq_A ▸ ⟨hc_E₂, hcCE₂⟩
    rw [Subgroup.mem_bot]
    exact (QuotientGroup.eq_one_iff c).mpr hc_A
  -- Now embed `F_C ⧸ A_F` into `(E₂_F ⧸ A_E₂) →* A`!
  let A_E₂ := A.subgroupOf E₂
  have hAE₂_norm : A_E₂.Normal := ⟨fun a ha e => by
    change e.1 * a.1 * e.1⁻¹ ∈ A
    rw [← hA_cent_FC a.1 ha e.1 e.2.1, mul_inv_cancel_right]
    exact ha⟩
  let _ : A_E₂.Normal := hAE₂_norm
  let Q_E₂ := E₂ ⧸ A_E₂
  have hQE₂_comm : ∀ u v : Q_E₂, u * v = v * u := by
    intro u v
    refine QuotientGroup.induction_on u (fun x => QuotientGroup.induction_on v (fun y => ?_))
    change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
    rw [QuotientGroup.eq]
    change (x.1 * y.1)⁻¹ * (y.1 * x.1) ∈ A
    have hx_inv : x.1⁻¹ ∈ E₂ := E₂.inv_mem x.2
    have hc := A.inv_mem (hx_inv.2 y.1⁻¹ (F_C.inv_mem y.2.1))
    have heq : (x.1⁻¹ * y.1⁻¹ * (x.1⁻¹)⁻¹ * (y.1⁻¹)⁻¹)⁻¹ = (x.1 * y.1)⁻¹ * (y.1 * x.1) := by group
    rwa [heq] at hc
  let _ : CommGroup Q_E₂ := { (inferInstance : Group Q_E₂) with mul_comm := hQE₂_comm }
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_comm.is_comm.comm }
  let _ : Field (EnvAlg A) :=
    mkFieldEnvAlg A (isField_envAlg_of_homogeneous hp hd M hM_irr hNotImp A hA_comm hA_norm)
  have hA_eq_units := maxNormAb_eq_envAlgUnits hp hd M hM_max
  have hA_cyc : IsCyclic A := by
    let surjA : (EnvAlg A)ˣ →* A :=
      { toFun := fun u => ⟨envAlgUnitsToGLE A u, by
          change envAlgUnitsToGLE A u ∈ maxNormAb hp M
          rw [hA_eq_units]
          exact ⟨u, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x y) }
    have hsurjA : Function.Surjective surjA := fun a => by
      have ha' : a.1 ∈ maxNormAb hp M := a.2
      rw [hA_eq_units] at ha'
      obtain ⟨u, hu⟩ := ha'
      exact ⟨u, Subtype.ext hu⟩
    exact isCyclic_of_surjective surjA hsurjA
  let _ : IsCyclic A := hA_cyc
  -- Pairing `pairHom : F_C →* (Q_E₂ →* A)` sending `x ↦ (mk e ↦ ⟨x * e * x⁻¹ * e⁻¹, ...⟩)`
  let pairToE₂ (x : F_C) : E₂ →* A :=
    { toFun := fun e => ⟨x.1 * e.1 * x.1⁻¹ * e.1⁻¹, by
        have hc := A.inv_mem (e.2.2 x.1 x.2)
        have heq : (e.1 * x.1 * e.1⁻¹ * x.1⁻¹)⁻¹ = x.1 * e.1 * x.1⁻¹ * e.1⁻¹ := by group
        rwa [heq] at hc⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun e₁ e₂ => Subtype.ext (by
        change x.1 * (e₁.1 * e₂.1) * x.1⁻¹ * (e₁.1 * e₂.1)⁻¹ =
          (x.1 * e₁.1 * x.1⁻¹ * e₁.1⁻¹) * (x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹)
        have hc₂ : x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹ ∈ A := by
          have hc := A.inv_mem (e₂.2.2 x.1 x.2)
          have heq : (e₂.1 * x.1 * e₂.1⁻¹ * x.1⁻¹)⁻¹ = x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹ := by group
          rwa [heq] at hc
        have hcomm₂ := hA_cent_FC _ hc₂ e₁.1 e₁.2.1
        calc x.1 * (e₁.1 * e₂.1) * x.1⁻¹ * (e₁.1 * e₂.1)⁻¹
            = (x.1 * e₁.1 * x.1⁻¹) * ((x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹) * e₁.1⁻¹) := by group
          _ = (x.1 * e₁.1 * x.1⁻¹) * (e₁.1⁻¹ * (x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹)) := by
                have hcomm_inv : (x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹) * e₁.1⁻¹ =
                    e₁.1⁻¹ * (x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹) := by
                  calc (x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹) * e₁.1⁻¹
                      = e₁.1⁻¹ * (e₁.1 * (x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹)) * e₁.1⁻¹ := by group
                    _ = e₁.1⁻¹ * ((x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹) * e₁.1) * e₁.1⁻¹ := by rw [← hcomm₂]
                    _ = e₁.1⁻¹ * (x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹) := by group
                rw [hcomm_inv]
          _ = (x.1 * e₁.1 * x.1⁻¹ * e₁.1⁻¹) * (x.1 * e₂.1 * x.1⁻¹ * e₂.1⁻¹) := by group) }
  have hker_AE₂ : ∀ x : F_C, A_E₂ ≤ (pairToE₂ x).ker := by
    intro x e he
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    change x.1 * e.1 * x.1⁻¹ * e.1⁻¹ = 1
    rw [← hA_cent_FC e.1 he x.1 x.2]
    group
  let pairHom : F_C →* (Q_E₂ →* A) :=
    { toFun := fun x => QuotientGroup.lift A_E₂ (pairToE₂ x) (hker_AE₂ x)
      map_one' := by
        apply MonoidHom.ext; intro q; refine QuotientGroup.induction_on q (fun e => ?_)
        apply Subtype.ext
        change (1 : GLE p d) * e.1 * (1 : GLE p d)⁻¹ * e.1⁻¹ = 1
        group
      map_mul' := fun x₁ x₂ => by
        apply MonoidHom.ext; intro q; refine QuotientGroup.induction_on q (fun e => ?_)
        apply Subtype.ext
        change (x₁.1 * x₂.1) * e.1 * (x₁.1 * x₂.1)⁻¹ * e.1⁻¹ =
          (x₁.1 * e.1 * x₁.1⁻¹ * e.1⁻¹) * (x₂.1 * e.1 * x₂.1⁻¹ * e.1⁻¹)
        have hc₂ : x₂.1 * e.1 * x₂.1⁻¹ * e.1⁻¹ ∈ A := (pairToE₂ x₂ e).2
        have hcomm₂ := hA_cent_FC _ hc₂ x₁.1 x₁.2
        calc (x₁.1 * x₂.1) * e.1 * (x₁.1 * x₂.1)⁻¹ * e.1⁻¹
            = (x₁.1 * (x₂.1 * e.1 * x₂.1⁻¹ * e.1⁻¹)) * (e.1 * x₁.1⁻¹ * e.1⁻¹) := by group
          _ = ((x₂.1 * e.1 * x₂.1⁻¹ * e.1⁻¹) * x₁.1) * (e.1 * x₁.1⁻¹ * e.1⁻¹) := by rw [← hcomm₂]
          _ = (x₂.1 * e.1 * x₂.1⁻¹ * e.1⁻¹) * (x₁.1 * e.1 * x₁.1⁻¹ * e.1⁻¹) := by group
          _ = (x₁.1 * e.1 * x₁.1⁻¹ * e.1⁻¹) * (x₂.1 * e.1 * x₂.1⁻¹ * e.1⁻¹) :=
                congrArg Subtype.val (hA_comm.is_comm.comm ⟨_, hc₂⟩ (pairToE₂ x₁ e)) }
  have hpair_ker : pairHom.ker = A_F := by
    ext x
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hx
      have hx_CE₂ : x.1 ∈ C_E₂ := ⟨x.2, fun e he => by
        have h1 := congrArg Subtype.val (DFunLike.congr_fun hx (QuotientGroup.mk' A_E₂ ⟨e, he⟩))
        change x.1 * e * x.1⁻¹ * e⁻¹ = 1 at h1
        calc e * x.1 = (x.1 * e * x.1⁻¹ * e⁻¹)⁻¹ * (x.1 * e) := by group
          _ = 1⁻¹ * (x.1 * e) := by rw [h1]
          _ = x.1 * e := by group⟩
      exact hCE₂_le_A hx_CE₂
    · intro hxA
      apply MonoidHom.ext; intro q; refine QuotientGroup.induction_on q (fun e => ?_)
      apply Subtype.ext
      change x.1 * e.1 * x.1⁻¹ * e.1⁻¹ = 1
      rw [hA_cent_FC x.1 hxA e.1 e.2.1]
      group
  let _ : Finite (Q_E₂ →* A) :=
    Finite.of_injective (fun φ : Q_E₂ →* A => (φ : Q_E₂ → A)) DFunLike.coe_injective
  have hQF_le_QE₂ : Nat.card Q_F ≤ Nat.card Q_E₂ := by
    dsimp only [Q_F]
    rw [← hpair_ker]
    calc Nat.card (F_C ⧸ pairHom.ker)
        ≤ Nat.card (Q_E₂ →* A) :=
          Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective pairHom)
      _ ≤ Nat.card Q_E₂ := card_monoidHom_into_cyclic_le
  -- Since `Nat.card F_C = Nat.card Q_F * Nat.card A` and `Nat.card E₂ = Nat.card Q_E₂ * Nat.card A`:
  have hcard_FC_le : Nat.card F_C ≤ Nat.card E₂ := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup A_F
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup A_E₂
    have heq1 : Nat.card A_F = Nat.card A := Nat.card_congr
      { toFun := fun a => ⟨a.1.1, a.2⟩, invFun := fun a => ⟨⟨a.1, hA_le_FC a.2⟩, a.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have heq2 : Nat.card A_E₂ = Nat.card A := Nat.card_congr
      { toFun := fun a => ⟨a.1.1, a.2⟩, invFun := fun a => ⟨⟨a.1, hA_le_E₂ a.2⟩, a.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [heq1] at h1
    rw [heq2] at h2
    rw [h1, h2]
    exact Nat.mul_le_mul_right _ hQF_le_QE₂
  let incE : E₂ → F_C := fun e => ⟨e.1, e.2.1⟩
  have hincE_inj : Function.Injective incE := by
    intro a b h; apply Subtype.ext; exact congrArg (Subtype.val : F_C → GLE p d) h
  let _ : Fintype E₂ := Fintype.ofFinite _
  let _ : Fintype F_C := Fintype.ofFinite _
  have hbijE : Function.Bijective incE := (Fintype.bijective_iff_injective_and_card incE).mpr
    ⟨hincE_inj, le_antisymm (Fintype.card_le_of_injective incE hincE_inj)
      (by rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card])⟩
  intro x hx y hy
  obtain ⟨e, he⟩ := hbijE.2 ⟨x, hx⟩
  have hex : e.1 = x := congrArg Subtype.val he
  rw [← hex]
  exact e.2.2 y hy

/-- `C_M / F_C` embeds into `MulAut (F_C / A)`! -/
lemma cm_quotient_le_aut_fc_quot {p d : ℕ} (hp : p.Prime)
    (M : Subgroup (GLE p d))
    (F_C : Subgroup (GLE p d))
    (hA_le_FC : maxNormAb hp M ≤ F_C)
    (hFC_le_CM : F_C ≤ M ⊓ Subgroup.centralizer ((maxNormAb hp M) : Set (GLE p d)))
    (hFC_norm : ∀ x ∈ F_C, ∀ g ∈ M, g * x * g⁻¹ ∈ F_C)
    (hFC_max : ∀ F' : Subgroup (GLE p d),
      F' ≤ M ⊓ Subgroup.centralizer ((maxNormAb hp M) : Set (GLE p d)) →
      Group.IsNilpotent F' → (∀ x ∈ F', ∀ g ∈ M, g * x * g⁻¹ ∈ F') → F_C ≤ F' → F' = F_C)
    (hC₀_le_FC : (M ⊓ Subgroup.centralizer ((maxNormAb hp M) : Set (GLE p d))) ⊓
      Subgroup.centralizer (F_C : Set (GLE p d)) ≤ F_C)
    (hZFC_eq_A : F_C ⊓ Subgroup.centralizer (F_C : Set (GLE p d)) = maxNormAb hp M)
    (hFC_comm_A : ∀ x ∈ F_C, ∀ y ∈ F_C, x * y * x⁻¹ * y⁻¹ ∈ maxNormAb hp M) :
    let A := maxNormAb hp M
    let C_M := M ⊓ Subgroup.centralizer (A : Set (GLE p d))
    let A_F := A.subgroupOf F_C
    haveI : A_F.Normal := ⟨fun a ha y => by
      change y.1 * a.1 * y.1⁻¹ ∈ A
      rw [← (hFC_le_CM y.2).2 a.1 ha, mul_inv_cancel_right]
      exact ha⟩
    Nat.card C_M = Nat.card (C_M ⧸ F_C.subgroupOf C_M) * Nat.card F_C ∧
    Nat.card (C_M ⧸ F_C.subgroupOf C_M) ≤ Nat.card (MulAut (F_C ⧸ A_F)) := by
  classical
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let A := maxNormAb hp M
  obtain ⟨⟨_, _, hA_norm⟩, _⟩ := maxNormAb_spec hp M
  let C_M := M ⊓ Subgroup.centralizer (A : Set (GLE p d))
  let A_F := A.subgroupOf F_C
  have hAF_norm : A_F.Normal := ⟨fun a ha y => by
    change y.1 * a.1 * y.1⁻¹ ∈ A
    rw [← (hFC_le_CM y.2).2 a.1 ha, mul_inv_cancel_right]
    exact ha⟩
  letI : A_F.Normal := hAF_norm
  let FC_CM := F_C.subgroupOf C_M
  have hFCCM_norm : FC_CM.Normal := ⟨fun x hx c => hFC_norm x.1 hx c.1 c.2.1⟩
  let _ : FC_CM.Normal := hFCCM_norm
  have hcard_CM : Nat.card C_M = Nat.card (C_M ⧸ FC_CM) * Nat.card F_C := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup FC_CM
    have heq : Nat.card FC_CM = Nat.card F_C := Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun y => ⟨⟨y.1, hFC_le_CM y.2⟩, y.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rwa [heq] at h1
  -- Conjugation action `autHom : C_M →* MulAut (F_C ⧸ A_F)`
  let conjFC (c : C_M) : F_C ≃* F_C :=
    { toFun := fun x => ⟨c.1 * x.1 * c.1⁻¹, hFC_norm x.1 x.2 c.1 c.2.1⟩
      invFun := fun x => ⟨c.1⁻¹ * x.1 * c.1, by
        simpa [mul_assoc] using hFC_norm x.1 x.2 c.1⁻¹ (M.inv_mem c.2.1)⟩
      left_inv := fun x => Subtype.ext (by group)
      right_inv := fun x => Subtype.ext (by group)
      map_mul' := fun x y => Subtype.ext (by
        change c.1 * (x.1 * y.1) * c.1⁻¹ = (c.1 * x.1 * c.1⁻¹) * (c.1 * y.1 * c.1⁻¹); group) }
  have hconj_AF : ∀ c : C_M, A_F.comap (conjFC c).toMonoidHom = A_F := by
    intro c
    ext x
    change c.1 * x.1 * c.1⁻¹ ∈ A ↔ x.1 ∈ A
    constructor
    · intro hx
      have h1 := hA_norm _ hx c.1⁻¹ (M.inv_mem c.2.1)
      have heq : c.1⁻¹ * (c.1 * x.1 * c.1⁻¹) * c.1⁻¹⁻¹ = x.1 := by group
      rwa [heq] at h1
    · intro hx
      exact hA_norm x.1 hx c.1 c.2.1
  let autHom : C_M →* MulAut (F_C ⧸ A_F) :=
    { toFun := fun c => QuotientGroup.congr A_F A_F (conjFC c) (by
        ext y
        simp only [Subgroup.mem_map]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [← hconj_AF c] at hx
          exact hx
        · intro hy
          refine ⟨(conjFC c).symm y, ?_, (conjFC c).apply_symm_apply y⟩
          change c.1⁻¹ * y.1 * c.1 ∈ A
          simpa [mul_assoc] using hA_norm y.1 hy c.1⁻¹ (M.inv_mem c.2.1))
      map_one' := MulEquiv.ext fun q => QuotientGroup.induction_on q (fun x => by
        apply congrArg (QuotientGroup.mk (s := A_F))
        apply Subtype.ext
        change (1 : GLE p d) * x.1 * (1 : GLE p d)⁻¹ = x.1
        group)
      map_mul' := fun c₁ c₂ => MulEquiv.ext fun q => QuotientGroup.induction_on q (fun x => by
        apply congrArg (QuotientGroup.mk (s := A_F))
        apply Subtype.ext
        change (c₁.1 * c₂.1) * x.1 * (c₁.1 * c₂.1)⁻¹ = c₁.1 * (c₂.1 * x.1 * c₂.1⁻¹) * c₁.1⁻¹
        group) }
  have hFC_le_ker : FC_CM ≤ autHom.ker := by
    intro c hc
    rw [MonoidHom.mem_ker]
    apply MulEquiv.ext
    intro q
    refine QuotientGroup.induction_on q (fun x => ?_)
    change QuotientGroup.mk (s := A_F) ⟨c.1 * x.1 * c.1⁻¹, _⟩ = QuotientGroup.mk (s := A_F) x
    rw [QuotientGroup.eq]
    change (c.1 * x.1 * c.1⁻¹)⁻¹ * x.1 ∈ A
    have hcomm := hFC_comm_A c.1 hc x.1⁻¹ (F_C.inv_mem x.2)
    have heq : c.1 * x.1⁻¹ * c.1⁻¹ * (x.1⁻¹)⁻¹ = (c.1 * x.1 * c.1⁻¹)⁻¹ * x.1 := by group
    rwa [heq] at hcomm
  let K_triv := autHom.ker.map C_M.subtype
  have hFC_le_Kt : F_C ≤ K_triv := fun x hx =>
    ⟨⟨x, hFC_le_CM hx⟩, hFC_le_ker (show ⟨x, hFC_le_CM hx⟩ ∈ FC_CM from hx), rfl⟩
  have hKt_le_CM : K_triv ≤ C_M := by rintro _ ⟨c, _, rfl⟩; exact c.2
  have hKt_comm_FC : ∀ k ∈ K_triv, ∀ x ∈ F_C, k * x * k⁻¹ * x⁻¹ ∈ A := by
    rintro _ ⟨c, hc_ker, rfl⟩ x hx
    change autHom c = 1 at hc_ker
    have h1 := MulEquiv.congr_fun hc_ker (QuotientGroup.mk (s := A_F) ⟨x⁻¹, F_C.inv_mem hx⟩)
    change QuotientGroup.mk (s := A_F) ⟨c.1 * x⁻¹ * c.1⁻¹, _⟩ =
      QuotientGroup.mk (s := A_F) ⟨x⁻¹, F_C.inv_mem hx⟩ at h1
    rw [QuotientGroup.eq] at h1
    have h1' : (c.1 * x⁻¹ * c.1⁻¹)⁻¹ * x⁻¹ ∈ A := h1
    have heq : (c.1 * x⁻¹ * c.1⁻¹)⁻¹ * x⁻¹ = c.1 * x * c.1⁻¹ * x⁻¹ := by group
    rwa [heq] at h1'
  have hKt_norm : ∀ k ∈ K_triv, ∀ g ∈ M, g * k * g⁻¹ ∈ K_triv := by
    intro k hk g hg
    have hk_CM : k ∈ C_M := hKt_le_CM hk
    have hgk_CM : g * k * g⁻¹ ∈ C_M := by
      refine ⟨M.mul_mem (M.mul_mem hg hk_CM.1) (M.inv_mem hg), fun a ha => ?_⟩
      have ha' : g⁻¹ * a * g ∈ A := by simpa [mul_assoc] using hA_norm a ha g⁻¹ (M.inv_mem hg)
      have hc' := hk_CM.2 (g⁻¹ * a * g) ha'
      calc a * (g * k * g⁻¹) = g * ((g⁻¹ * a * g) * k) * g⁻¹ := by group
        _ = g * (k * (g⁻¹ * a * g)) * g⁻¹ := by rw [hc']
        _ = (g * k * g⁻¹) * a := by group
    refine ⟨⟨g * k * g⁻¹, hgk_CM⟩, ?_, rfl⟩
    change autHom ⟨g * k * g⁻¹, hgk_CM⟩ = 1
    apply MulEquiv.ext
    intro q
    refine QuotientGroup.induction_on q (fun x => ?_)
    change QuotientGroup.mk (s := A_F) ⟨(g * k * g⁻¹) * x.1 * (g * k * g⁻¹)⁻¹, _⟩ =
      QuotientGroup.mk (s := A_F) x
    rw [QuotientGroup.eq]
    change ((g * k * g⁻¹) * x.1 * (g * k * g⁻¹)⁻¹)⁻¹ * x.1 ∈ A
    have hx' : g⁻¹ * x.1⁻¹ * g ∈ F_C := by
      simpa [mul_assoc] using hFC_norm x.1⁻¹ (F_C.inv_mem x.2) g⁻¹ (M.inv_mem hg)
    have hc_A := hA_norm _ (hKt_comm_FC k hk _ hx') g hg
    have heq : g * (k * (g⁻¹ * x.1⁻¹ * g) * k⁻¹ * (g⁻¹ * x.1⁻¹ * g)⁻¹) * g⁻¹ =
        ((g * k * g⁻¹) * x.1 * (g * k * g⁻¹)⁻¹)⁻¹ * x.1 := by group
    rwa [heq] at hc_A
  have hKt_nil : Group.IsNilpotent K_triv := by
    apply nilpotent_of_commutator_le_center
    intro k₁ k₂
    have heq_conj_all : ∀ y ∈ F_C,
        (k₁.1 * k₂.1) * y * (k₁.1 * k₂.1)⁻¹ = (k₂.1 * k₁.1) * y * (k₂.1 * k₁.1)⁻¹ := by
      intro y hy
      have ha₁ : k₁.1 * y * k₁.1⁻¹ * y⁻¹ ∈ A := hKt_comm_FC k₁.1 k₁.2 y hy
      have ha₂ : k₂.1 * y * k₂.1⁻¹ * y⁻¹ ∈ A := hKt_comm_FC k₂.1 k₂.2 y hy
      obtain ⟨a₁, ha₁A, ha₁_eq⟩ : ∃ a₁ ∈ A, k₁.1 * y * k₁.1⁻¹ = a₁ * y :=
        ⟨k₁.1 * y * k₁.1⁻¹ * y⁻¹, ha₁, by group⟩
      obtain ⟨a₂, ha₂A, ha₂_eq⟩ : ∃ a₂ ∈ A, k₂.1 * y * k₂.1⁻¹ = a₂ * y :=
        ⟨k₂.1 * y * k₂.1⁻¹ * y⁻¹, ha₂, by group⟩
      have hk₁_a₂ : k₁.1 * a₂ * k₁.1⁻¹ = a₂ := by
        rw [← (hKt_le_CM k₁.2).2 a₂ ha₂A, mul_inv_cancel_right]
      have hk₂_a₁ : k₂.1 * a₁ * k₂.1⁻¹ = a₁ := by
        rw [← (hKt_le_CM k₂.2).2 a₁ ha₁A, mul_inv_cancel_right]
      have ha₁₂_comm : a₁ * a₂ = a₂ * a₁ :=
        congrArg Subtype.val ((maxNormAb_spec hp M).1.2.1.is_comm.comm ⟨a₁, ha₁A⟩ ⟨a₂, ha₂A⟩)
      have h12 : (k₁.1 * k₂.1) * y * (k₁.1 * k₂.1)⁻¹ = (a₂ * a₁) * y := by
        calc (k₁.1 * k₂.1) * y * (k₁.1 * k₂.1)⁻¹
            = k₁.1 * (k₂.1 * y * k₂.1⁻¹) * k₁.1⁻¹ := by group
          _ = k₁.1 * (a₂ * y) * k₁.1⁻¹ := by rw [ha₂_eq]
          _ = (k₁.1 * a₂ * k₁.1⁻¹) * (k₁.1 * y * k₁.1⁻¹) := by group
          _ = (a₂ * a₁) * y := by rw [hk₁_a₂, ha₁_eq, mul_assoc]
      have h21 : (k₂.1 * k₁.1) * y * (k₂.1 * k₁.1)⁻¹ = (a₂ * a₁) * y := by
        calc (k₂.1 * k₁.1) * y * (k₂.1 * k₁.1)⁻¹
            = k₂.1 * (k₁.1 * y * k₁.1⁻¹) * k₂.1⁻¹ := by group
          _ = k₂.1 * (a₁ * y) * k₂.1⁻¹ := by rw [ha₁_eq]
          _ = (k₂.1 * a₁ * k₂.1⁻¹) * (k₂.1 * y * k₂.1⁻¹) := by group
          _ = (a₁ * a₂) * y := by rw [hk₂_a₁, ha₂_eq, mul_assoc]
          _ = (a₂ * a₁) * y := by rw [ha₁₂_comm]
      exact h12.trans h21.symm
    have hcent_FC : (k₁ * k₂ * k₁⁻¹ * k₂⁻¹ : K_triv).1 ∈
        C_M ⊓ Subgroup.centralizer (F_C : Set (GLE p d)) := by
      refine ⟨hKt_le_CM (k₁ * k₂ * k₁⁻¹ * k₂⁻¹).2, fun x hx => ?_⟩
      let y := (k₂.1 * k₁.1)⁻¹ * x * (k₂.1 * k₁.1)
      have hy_FC : y ∈ F_C := by
        have hinv_M : (k₂.1 * k₁.1)⁻¹ ∈ M :=
          M.inv_mem (M.mul_mem (hKt_le_CM k₂.2).1 (hKt_le_CM k₁.2).1)
        simpa [y, mul_assoc] using hFC_norm x hx (k₂.1 * k₁.1)⁻¹ hinv_M
      have hy_eq := heq_conj_all y hy_FC
      have hy_lhs : (k₁.1 * k₂.1) * y * (k₁.1 * k₂.1)⁻¹ =
          (k₁.1 * k₂.1 * k₁.1⁻¹ * k₂.1⁻¹) * x * (k₁.1 * k₂.1 * k₁.1⁻¹ * k₂.1⁻¹)⁻¹ := by
        dsimp only [y]; group
      have hy_rhs : (k₂.1 * k₁.1) * y * (k₂.1 * k₁.1)⁻¹ = x := by
        dsimp only [y]; group
      rw [hy_lhs, hy_rhs] at hy_eq
      change x * (k₁.1 * k₂.1 * k₁.1⁻¹ * k₂.1⁻¹) = (k₁.1 * k₂.1 * k₁.1⁻¹ * k₂.1⁻¹) * x
      calc x * (k₁.1 * k₂.1 * k₁.1⁻¹ * k₂.1⁻¹)
          = ((k₁.1 * k₂.1 * k₁.1⁻¹ * k₂.1⁻¹) * x * (k₁.1 * k₂.1 * k₁.1⁻¹ * k₂.1⁻¹)⁻¹) *
              (k₁.1 * k₂.1 * k₁.1⁻¹ * k₂.1⁻¹) := by rw [hy_eq]
        _ = (k₁.1 * k₂.1 * k₁.1⁻¹ * k₂.1⁻¹) * x := by group
    have hmem_FC : (k₁ * k₂ * k₁⁻¹ * k₂⁻¹ : K_triv).1 ∈ F_C := hC₀_le_FC hcent_FC
    have hmem_ZFC : (k₁ * k₂ * k₁⁻¹ * k₂⁻¹ : K_triv).1 ∈
        F_C ⊓ Subgroup.centralizer (F_C : Set (GLE p d)) := ⟨hmem_FC, hcent_FC.2⟩
    have hmem_A : (k₁ * k₂ * k₁⁻¹ * k₂⁻¹ : K_triv).1 ∈ A := by
      dsimp only [A]; rwa [← hZFC_eq_A]
    rw [Subgroup.mem_center_iff]
    intro k₃
    apply Subtype.ext
    exact ((hKt_le_CM k₃.2).2 _ hmem_A).symm
  have hKt_eq_FC : K_triv = F_C := hFC_max K_triv hKt_le_CM hKt_nil hKt_norm hFC_le_Kt
  have hker_eq : autHom.ker = FC_CM := by
    apply le_antisymm _ hFC_le_ker
    intro c hc
    have hc_Kt : c.1 ∈ K_triv := ⟨c, hc, rfl⟩
    rw [hKt_eq_FC] at hc_Kt
    exact hc_Kt
  refine ⟨hcard_CM, ?_⟩
  change Nat.card (C_M ⧸ FC_CM) ≤ Nat.card (MulAut (F_C ⧸ A_F))
  rw [← hker_eq]
  exact Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective autHom)

/-- Abstract Artin minimal-support linear independence of coset representatives mod center. -/
lemma artin_linear_indep_eval_zero {K G E : Type*} [Ring K] [Group G] [Ring E]
    (hK : IsField K) (hE : Nontrivial E)
    (scal : K →+* E) (hscal_comm : ∀ (k : K) (φ : E), scal k * φ = φ * scal k)
    (ρ : G →* Eˣ)
    (Z : Subgroup G) [Z.Normal] [Fintype (G ⧸ Z)]
    (hZ_cent : ∀ g : G, (∀ y : G, y * g = g * y) → g ∈ Z)
    (q_rep : G ⧸ Z → G) (hq_mk : ∀ q, QuotientGroup.mk (s := Z) (q_rep q) = q)
    (hconj_scal : ∀ (y : G) (q₁ q₀ : G ⧸ Z),
      (y * (q_rep q₁ * (q_rep q₀)⁻¹) ≠ (q_rep q₁ * (q_rep q₀)⁻¹) * y) →
      ∃ μ : G ⧸ Z → K, μ q₁ ≠ μ q₀ ∧
        ∀ q, (ρ y).1 * (ρ (q_rep q)).1 * (ρ y⁻¹).1 = scal (μ q) * (ρ (q_rep q)).1) :
    ∀ c : (G ⧸ Z) → K, (∑ q : G ⧸ Z, scal (c q) * (ρ (q_rep q)).1) = 0 → c = 0 := by
  classical
  let _ : Nontrivial E := hE
  intro c hc_sum
  funext q_target
  change c q_target = 0
  by_contra hq_target
  have hSupp_ne : ∃ s : Finset (G ⧸ Z), s.Nonempty ∧
      ∃ c' : (G ⧸ Z) → K, (∀ q, c' q ≠ 0 → q ∈ s) ∧
        (∃ q ∈ s, c' q ≠ 0) ∧ ∑ q ∈ s, scal (c' q) * (ρ (q_rep q)).1 = 0 :=
    ⟨Finset.univ.filter (fun q => c q ≠ 0),
     ⟨q_target, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_target⟩⟩,
     c, fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
     ⟨q_target, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_target⟩, hq_target⟩,
     by
       rw [← hc_sum]
       refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
       have hcq0 : c q = 0 := by simpa using hnot
       rw [hcq0, map_zero, zero_mul]⟩
  obtain ⟨s_w, hs_w⟩ := hSupp_ne
  let P (s : Finset (G ⧸ Z)) : Prop := s.Nonempty ∧
    ∃ c' : (G ⧸ Z) → K, (∀ q, c' q ≠ 0 → q ∈ s) ∧
      (∃ q ∈ s, c' q ≠ 0) ∧ ∑ q ∈ s, scal (c' q) * (ρ (q_rep q)).1 = 0
  let validFin : Finset (Finset (G ⧸ Z)) := Finset.univ.filter P
  have hs_w_mem : s_w ∈ validFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_w⟩
  obtain ⟨s_min, hs_min_in, hs_min_card⟩ :=
    Finset.exists_min_image validFin Finset.card ⟨s_w, hs_w_mem⟩
  obtain ⟨_, c₀, _, ⟨q₀, hq₀_in, hcq₀_ne⟩, hsum₀⟩ := (Finset.mem_filter.mp hs_min_in).2
  have hρ_ne_zero : ∀ g : G, (ρ g).1 ≠ 0 := fun g => (ρ g).ne_zero
  have hex_other : ∃ q₁ ∈ s_min, q₁ ≠ q₀ ∧ c₀ q₁ ≠ 0 := by
    by_contra! hall_zero
    have hsum_single :
        ∑ q ∈ s_min, scal (c₀ q) * (ρ (q_rep q)).1 = scal (c₀ q₀) * (ρ (q_rep q₀)).1 := by
      rw [← Finset.add_sum_erase s_min _ hq₀_in]
      have herase0 : ∑ q ∈ s_min.erase q₀, scal (c₀ q) * (ρ (q_rep q)).1 = 0 :=
        Finset.sum_eq_zero fun q hq => by
          obtain ⟨hq_ne, hq_mem⟩ := Finset.mem_erase.mp hq
          rw [hall_zero q hq_mem hq_ne, map_zero, zero_mul]
      rw [herase0, add_zero]
    rw [hsum_single] at hsum₀
    obtain ⟨k_inv, hk_inv⟩ := hK.mul_inv_cancel hcq₀_ne
    have hk_inv' : k_inv * c₀ q₀ = 1 := (hK.mul_comm k_inv (c₀ q₀)).trans hk_inv
    have hρ0 : (ρ (q_rep q₀)).1 = 0 := by
      calc (ρ (q_rep q₀)).1 = scal 1 * (ρ (q_rep q₀)).1 := by rw [map_one, one_mul]
        _ = scal (k_inv * c₀ q₀) * (ρ (q_rep q₀)).1 := by rw [hk_inv']
        _ = scal k_inv * (scal (c₀ q₀) * (ρ (q_rep q₀)).1) := by rw [map_mul, mul_assoc]
        _ = 0 := by rw [hsum₀, mul_zero]
    exact hρ_ne_zero (q_rep q₀) hρ0
  obtain ⟨q₁, hq₁_in, hq₁_ne, hcq₁_ne⟩ := hex_other
  have hnot_Z : q_rep q₁ * (q_rep q₀)⁻¹ ∉ Z := by
    intro hmZ
    apply hq₁_ne
    rw [← hq_mk q₁, ← hq_mk q₀, QuotientGroup.eq]
    have hconjZ : (q_rep q₀)⁻¹ * (q_rep q₁ * (q_rep q₀)⁻¹)⁻¹ * ((q_rep q₀)⁻¹)⁻¹ ∈ Z :=
      ‹Z.Normal›.conj_mem _ (Z.inv_mem hmZ) (q_rep q₀)⁻¹
    have heq : (q_rep q₀)⁻¹ * (q_rep q₁ * (q_rep q₀)⁻¹)⁻¹ * ((q_rep q₀)⁻¹)⁻¹ =
        (q_rep q₁)⁻¹ * q_rep q₀ := by group
    rwa [heq] at hconjZ
  have hnot_cent : ¬ ∀ y : G, y * (q_rep q₁ * (q_rep q₀)⁻¹) = (q_rep q₁ * (q_rep q₀)⁻¹) * y :=
    fun hc => hnot_Z (hZ_cent _ hc)
  obtain ⟨y, hy_ncomm⟩ : ∃ y : G, y * (q_rep q₁ * (q_rep q₀)⁻¹) ≠ (q_rep q₁ * (q_rep q₀)⁻¹) * y := by
    by_contra hall; exact hnot_cent fun y => by_contra fun hy => hall ⟨y, hy⟩
  obtain ⟨μ_K, hμ_ne, hconj_ρ⟩ := hconj_scal y q₁ q₀ hy_ncomm
  let s_new := s_min.erase q₀
  let c_new (q : G ⧸ Z) : K := if q ∈ s_new then c₀ q * (μ_K q - μ_K q₀) else 0
  have hconj_sum : ∑ q ∈ s_min, scal (c₀ q * μ_K q) * (ρ (q_rep q)).1 = 0 := by
    calc ∑ q ∈ s_min, scal (c₀ q * μ_K q) * (ρ (q_rep q)).1
        = ∑ q ∈ s_min, scal (c₀ q) * ((ρ y).1 * (ρ (q_rep q)).1 * (ρ y⁻¹).1) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [map_mul, mul_assoc, hconj_ρ q]
      _ = (ρ y).1 * (∑ q ∈ s_min, scal (c₀ q) * (ρ (q_rep q)).1) * (ρ y⁻¹).1 := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            calc scal (c₀ q) * ((ρ y).1 * (ρ (q_rep q)).1 * (ρ y⁻¹).1)
                = (scal (c₀ q) * (ρ y).1) * (ρ (q_rep q)).1 * (ρ y⁻¹).1 := by simp only [mul_assoc]
              _ = ((ρ y).1 * scal (c₀ q)) * (ρ (q_rep q)).1 * (ρ y⁻¹).1 := by
                    rw [hscal_comm (c₀ q) (ρ y).1]
              _ = (ρ y).1 * (scal (c₀ q) * (ρ (q_rep q)).1) * (ρ y⁻¹).1 := by simp only [mul_assoc]
      _ = 0 := by rw [hsum₀, mul_zero, zero_mul]
  have hdiff_sum : ∑ q ∈ s_min, scal (c₀ q * (μ_K q - μ_K q₀)) * (ρ (q_rep q)).1 = 0 := by
    have hscal0 : scal (μ_K q₀) * (∑ q ∈ s_min, scal (c₀ q) * (ρ (q_rep q)).1) = 0 := by
      rw [hsum₀, mul_zero]
    rw [Finset.mul_sum] at hscal0
    calc ∑ q ∈ s_min, scal (c₀ q * (μ_K q - μ_K q₀)) * (ρ (q_rep q)).1
        = ∑ q ∈ s_min, (scal (c₀ q * μ_K q) * (ρ (q_rep q)).1 -
            scal (μ_K q₀) * (scal (c₀ q) * (ρ (q_rep q)).1)) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [mul_sub, map_sub, sub_mul, hK.mul_comm (c₀ q) (μ_K q₀)]
            have hmul0 : scal (μ_K q₀ * c₀ q) * (ρ (q_rep q)).1 =
                scal (μ_K q₀) * (scal (c₀ q) * (ρ (q_rep q)).1) := by rw [map_mul, mul_assoc]
            rw [hmul0]
      _ = (∑ q ∈ s_min, scal (c₀ q * μ_K q) * (ρ (q_rep q)).1) -
          ∑ q ∈ s_min, scal (μ_K q₀) * (scal (c₀ q) * (ρ (q_rep q)).1) := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hconj_sum, hscal0, sub_self]
  have hs_new_sum : ∑ q ∈ s_new, scal (c_new q) * (ρ (q_rep q)).1 = 0 := by
    rw [← Finset.add_sum_erase s_min _ hq₀_in] at hdiff_sum
    simp only [sub_self, mul_zero, map_zero, zero_mul, zero_add] at hdiff_sum
    rw [← hdiff_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    dsimp only [c_new]
    rw [if_pos hq]
  have hq₁_new : q₁ ∈ s_new := Finset.mem_erase.mpr ⟨hq₁_ne, hq₁_in⟩
  have hcq₁_new_ne : c_new q₁ ≠ 0 := by
    dsimp only [c_new]
    rw [if_pos hq₁_new]
    intro hmul0
    obtain ⟨k_inv, hk_inv⟩ := hK.mul_inv_cancel hcq₁_ne
    have hk_inv' : k_inv * c₀ q₁ = 1 := (hK.mul_comm k_inv (c₀ q₁)).trans hk_inv
    have hsub0 : μ_K q₁ - μ_K q₀ = 0 := by
      calc μ_K q₁ - μ_K q₀ = 1 * (μ_K q₁ - μ_K q₀) := (one_mul _).symm
        _ = (k_inv * c₀ q₁) * (μ_K q₁ - μ_K q₀) := by rw [hk_inv']
        _ = k_inv * (c₀ q₁ * (μ_K q₁ - μ_K q₀)) := mul_assoc _ _ _
        _ = 0 := by rw [hmul0, mul_zero]
    exact hμ_ne (sub_eq_zero.mp hsub0)
  have hs_new_mem : s_new ∈ validFin := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨q₁, hq₁_new⟩, c_new,
     fun q hq => by by_contra hnot; simp [c_new, hnot] at hq,
     ⟨q₁, hq₁_new, hcq₁_new_ne⟩, hs_new_sum⟩
  have hle_card := hs_min_card s_new hs_new_mem
  have hlt_card : s_new.card < s_min.card := Finset.card_erase_lt_of_mem hq₀_in
  omega

set_option maxHeartbeats 600000 in
/-- Artin scalar linear independence: `s := |F_C / A| ≤ m₀ ^ 2` where `Vec p d ≃ₗ[EnvAlg F_C] Fin t₀ → S`
and `m₀ = Module.finrank (EnvAlg A) S`, `f * (t₀ * m₀) = d`! -/
lemma artin_fc_quotient_bound {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (M : Subgroup (GLE p d)) (hM_max : IsMaxSolvable M)
    (hM_irr : IsIrreducibleSubgroup M) (hNotImp : ¬ HasImprimitiveDecomp M)
    (F_C : Subgroup (GLE p d))
    (hA_le_FC : maxNormAb hp M ≤ F_C)
    (hFC_le_CM : F_C ≤ M ⊓ Subgroup.centralizer ((maxNormAb hp M) : Set (GLE p d)))
    (hFC_norm : ∀ x ∈ F_C, ∀ g ∈ M, g * x * g⁻¹ ∈ F_C)
    (hZFC_eq_A : F_C ⊓ Subgroup.centralizer (F_C : Set (GLE p d)) = maxNormAb hp M)
    (hFC_comm_A : ∀ x ∈ F_C, ∀ y ∈ F_C, x * y * x⁻¹ * y⁻¹ ∈ maxNormAb hp M) :
    let A := maxNormAb hp M
    let A_F := A.subgroupOf F_C
    haveI : A_F.Normal := ⟨fun a ha y => by
      change y.1 * a.1 * y.1⁻¹ ∈ A
      rw [← (hFC_le_CM y.2).2 a.1 ha, mul_inv_cancel_right]
      exact ha⟩
    ∃ (t₀ m₀ : ℕ) (S : Submodule (EnvAlg F_C) (Vec p d)),
      1 ≤ t₀ ∧ 1 ≤ m₀ ∧
      IsSimpleModule (EnvAlg F_C) S ∧
      Nonempty (Vec p d ≃ₗ[EnvAlg F_C] (Fin t₀ → S)) ∧
      Module.finrank (ZMod p) (EnvAlg A) * (t₀ * m₀) = d ∧
      Nat.card (F_C ⧸ A_F) ≤ m₀ ^ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let A := maxNormAb hp M
  obtain ⟨⟨_, hA_comm, hA_norm⟩, _⟩ := maxNormAb_spec hp M
  let _ : Finite (EnvAlg A) := Finite.of_injective Subtype.val Subtype.val_injective
  have hK_isField : IsField (EnvAlg A) :=
    isField_envAlg_of_homogeneous hp hd M hM_irr hNotImp A hA_comm hA_norm
  let A_F := A.subgroupOf F_C
  have hAF_norm : A_F.Normal := ⟨fun a ha y => by
    change y.1 * a.1 * y.1⁻¹ ∈ A
    rw [← (hFC_le_CM y.2).2 a.1 ha, mul_inv_cancel_right]
    exact ha⟩
  let _ : A_F.Normal := hAF_norm
  obtain ⟨hSS_FC, hIso_FC⟩ := clifford_isotypic_of_not_imprimitive hp hd M hM_irr hNotImp F_C hFC_norm
  let _ : IsSemisimpleModule (EnvAlg F_C) (Vec p d) := hSS_FC
  let _ : Module.Finite (EnvAlg F_C) (Vec p d) := Module.Finite.of_finite
  have hnontriv_V : Nontrivial (Vec p d) := by
    refine ⟨⟨Pi.single ⟨0, hd⟩ 1, 0, fun h => ?_⟩⟩
    have h1 : (1 : ZMod p) = 0 := by simpa [Pi.zero_apply] using congrFun h ⟨0, hd⟩
    exact one_ne_zero h1
  let _ : Nontrivial (Vec p d) := hnontriv_V
  obtain ⟨t₀, ht₀_nez, S, hS_simp, ⟨e_FC⟩⟩ := hIso_FC.linearEquiv_fun
  have ht₀_pos : 1 ≤ t₀ := Nat.one_le_iff_ne_zero.mpr ht₀_nez.out
  have hEnv_le : EnvAlg A ≤ EnvAlg F_C :=
    Algebra.adjoin_mono (Set.image_mono (show (A : Set (GLE p d)) ⊆ F_C from hA_le_FC))
  let incAlg : EnvAlg A →+* EnvAlg F_C := (Subalgebra.inclusion hEnv_le).toRingHom
  let modK_S : Module (EnvAlg A) S := Module.compHom S incAlg
  let _ : Module (EnvAlg A) S := modK_S
  have hST_Z_K : IsScalarTower (ZMod p) (EnvAlg A) S :=
    ⟨fun c k s => Subtype.ext (by
      change ((c • k).1) s.1 = c • (k.1 s.1)
      rfl)⟩
  let _ : IsScalarTower (ZMod p) (EnvAlg A) S := hST_Z_K
  let _ : Finite S := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Module.Finite (EnvAlg A) S := Module.Finite.of_finite
  let _ : Module.Finite (ZMod p) (EnvAlg A) := Module.Finite.of_finite
  let _ : Module.Finite (ZMod p) S := Module.Finite.of_finite
  have hnontriv_S : Nontrivial S := by
    have := hS_simp
    exact IsSimpleModule.nontrivial (EnvAlg F_C) S
  let _ : Nontrivial S := hnontriv_S
  let m₀ := Module.finrank (EnvAlg A) S
  have hm₀_pos : 1 ≤ m₀ := by
    let _ : Field (EnvAlg A) := mkFieldEnvAlg A hK_isField
    exact Module.finrank_pos
  let f := Module.finrank (ZMod p) (EnvAlg A)
  have hdim_eq : f * (t₀ * m₀) = d := by
    let _ : Field (EnvAlg A) := mkFieldEnvAlg A hK_isField
    have hfin_S : Module.finrank (ZMod p) S = f * m₀ :=
      (Module.finrank_mul_finrank (ZMod p) (EnvAlg A) S).symm
    let S_Z : Submodule (ZMod p) (Vec p d) := S.restrictScalars (ZMod p)
    let e_Z : Vec p d ≃ₗ[ZMod p] (Fin t₀ → S_Z) :=
      { toFun := fun v i => ⟨(e_FC v i).1, (e_FC v i).2⟩
        invFun := fun g => e_FC.symm (fun i => ⟨(g i).1, (g i).2⟩)
        left_inv := fun v => e_FC.symm_apply_apply v
        right_inv := fun g => funext fun i => Subtype.ext
          (congrArg Subtype.val (congrFun (e_FC.apply_symm_apply _) i))
        map_add' := fun u v => funext fun i => Subtype.ext
          (congrArg Subtype.val (congrFun (e_FC.map_add u v) i))
        map_smul' := fun c v => funext fun i => Subtype.ext
          (congrArg Subtype.val (congrFun (e_FC.map_smul (algebraMap (ZMod p) (EnvAlg F_C) c) v) i)) }
    have hfin_V : Module.finrank (ZMod p) (Vec p d) = d := by
      rw [Module.finrank_pi_fintype]; simp [Module.finrank_self]
    have h1 := LinearEquiv.finrank_eq e_Z
    rw [hfin_V, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, show Module.finrank (ZMod p) S_Z = f * m₀ from hfin_S] at h1
    linarith
  obtain ⟨hCM_comm_K, _, _, _, _⟩ :=
    galois_quotient_bound_and_gen hp hd M hM_irr hNotImp A hA_comm hA_norm
  let ρ_lin (x : F_C) : Module.End (EnvAlg A) S :=
    { toFun := fun s => ⟨x.1.1 s.1, by
        change (⟨x.1.1, unit_val_mem_envAlg x.2⟩ : EnvAlg F_C) • s.1 ∈ S
        exact S.smul_mem _ s.2⟩
      map_add' := fun s₁ s₂ => Subtype.ext (map_add x.1.1 s₁.1 s₂.1)
      map_smul' := fun k s => Subtype.ext (by
        change (x.1.1 * k.1) s.1 = (k.1 * x.1.1) s.1
        rw [hCM_comm_K x.1 (hFC_le_CM x.2) k]) }
  let ρ_u : F_C →* (Module.End (EnvAlg A) S)ˣ :=
    { toFun := fun x =>
        { val := ρ_lin x
          inv := ρ_lin x⁻¹
          val_inv := LinearMap.ext fun s => Subtype.ext (by
            change (x.1.1 * (x⁻¹).1.1) s.1 = s.1
            rw [Subgroup.coe_inv, ← Units.val_mul x.1 x.1⁻¹, mul_inv_cancel, Units.val_one, Module.End.one_apply])
          inv_val := LinearMap.ext fun s => Subtype.ext (by
            change ((x⁻¹).1.1 * x.1.1) s.1 = s.1
            rw [Subgroup.coe_inv, ← Units.val_mul x.1⁻¹ x.1, inv_mul_cancel, Units.val_one, Module.End.one_apply]) }
      map_one' := Units.ext (LinearMap.ext fun _ => rfl)
      map_mul' := fun _ _ => Units.ext (LinearMap.ext fun _ => rfl) }
  let scalS : EnvAlg A →+* Module.End (EnvAlg A) S :=
    { toFun := fun k =>
        { toFun := fun s => ⟨k.1 s.1, by
            change (incAlg k) • s.1 ∈ S
            exact S.smul_mem _ s.2⟩
          map_add' := fun s₁ s₂ => Subtype.ext (map_add k.1 s₁.1 s₂.1)
          map_smul' := fun k' s => Subtype.ext (by
            have hkk' : k.1 * k'.1 = k'.1 * k.1 :=
              congrArg Subtype.val (envAlg_mul_comm_of_comm A hA_comm k k')
            change (k.1 * k'.1) s.1 = (k'.1 * k.1) s.1
            rw [hkk']) }
      map_one' := LinearMap.ext fun _ => rfl
      map_mul' := fun _ _ => LinearMap.ext fun _ => rfl
      map_zero' := LinearMap.ext fun _ => rfl
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hscalS_comm : ∀ (k : EnvAlg A) (φ : Module.End (EnvAlg A) S),
      scalS k * φ = φ * scalS k := fun k φ =>
    LinearMap.ext fun s => (φ.map_smul k s).symm
  let Q_F := F_C ⧸ A_F
  let _ : Fintype Q_F := Fintype.ofFinite Q_F
  let q_rep (q : Q_F) : F_C := Quotient.out q
  have hq_mk : ∀ q : Q_F, QuotientGroup.mk (s := A_F) (q_rep q) = q := Quotient.out_eq
  have hZ_cent : ∀ g : F_C, (∀ y : F_C, y * g = g * y) → g ∈ A_F := by
    intro g hg
    have hg_cent : g.1 ∈ F_C ⊓ Subgroup.centralizer (F_C : Set (GLE p d)) :=
      ⟨g.2, fun y hy => congrArg Subtype.val (hg ⟨y, hy⟩)⟩
    rwa [hZFC_eq_A] at hg_cent
  have hconj_scal : ∀ (y : F_C) (q₁ q₀ : Q_F),
      (y * (q_rep q₁ * (q_rep q₀)⁻¹) ≠ (q_rep q₁ * (q_rep q₀)⁻¹) * y) →
      ∃ μ : Q_F → EnvAlg A, μ q₁ ≠ μ q₀ ∧
        ∀ q, (ρ_u y).1 * (ρ_u (q_rep q)).1 * (ρ_u y⁻¹).1 = scalS (μ q) * (ρ_u (q_rep q)).1 := by
    intro y q₁ q₀ hy_ncomm
    let μ_K (q : Q_F) : EnvAlg A :=
      ⟨(y * q_rep q * y⁻¹ * (q_rep q)⁻¹ : F_C).1.1,
       unit_val_mem_envAlg (hFC_comm_A y.1 y.2 (q_rep q).1 (q_rep q).2)⟩
    refine ⟨μ_K, ?_, fun q => ?_⟩
    · intro hμ_eq
      apply hy_ncomm
      apply Subtype.ext
      have h1 : y.1 * (q_rep q₁).1 * y.1⁻¹ * (q_rep q₁).1⁻¹ =
          y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹ :=
        Units.ext (congrArg Subtype.val hμ_eq)
      have hy1 : y.1 * (q_rep q₁).1 * y.1⁻¹ =
          (y.1 * (q_rep q₁).1 * y.1⁻¹ * (q_rep q₁).1⁻¹) * (q_rep q₁).1 := by group
      have hy0 : y.1 * (q_rep q₀).1⁻¹ * y.1⁻¹ =
          (q_rep q₀).1⁻¹ * (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹)⁻¹ := by group
      have ha₀_comm : (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹) * (q_rep q₁).1 =
          (q_rep q₁).1 * (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹) :=
        (hFC_le_CM (q_rep q₁).2).2 _ (hFC_comm_A y.1 y.2 (q_rep q₀).1 (q_rep q₀).2)
      have hc_inv : (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹) * (q_rep q₀).1⁻¹ =
          (q_rep q₀).1⁻¹ * (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹) :=
        (hFC_le_CM (F_C.inv_mem (q_rep q₀).2)).2 _ (hFC_comm_A y.1 y.2 (q_rep q₀).1 (q_rep q₀).2)
      have hconj_diff : y.1 * ((q_rep q₁).1 * (q_rep q₀).1⁻¹) * y.1⁻¹ =
          (q_rep q₁).1 * (q_rep q₀).1⁻¹ := by
        calc y.1 * ((q_rep q₁).1 * (q_rep q₀).1⁻¹) * y.1⁻¹
            = (y.1 * (q_rep q₁).1 * y.1⁻¹) * (y.1 * (q_rep q₀).1⁻¹ * y.1⁻¹) := by group
          _ = ((y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹) * (q_rep q₁).1) *
              ((q_rep q₀).1⁻¹ * (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹)⁻¹) := by
                rw [hy1, hy0, h1]
          _ = ((q_rep q₁).1 * (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹)) *
              ((q_rep q₀).1⁻¹ * (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹)⁻¹) := by rw [ha₀_comm]
          _ = (q_rep q₁).1 * ((y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹) * (q_rep q₀).1⁻¹) *
              (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹)⁻¹ := by group
          _ = (q_rep q₁).1 * ((q_rep q₀).1⁻¹ * (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹)) *
              (y.1 * (q_rep q₀).1 * y.1⁻¹ * (q_rep q₀).1⁻¹)⁻¹ := by rw [hc_inv]
          _ = (q_rep q₁).1 * (q_rep q₀).1⁻¹ := by group
      change y.1 * ((q_rep q₁).1 * (q_rep q₀).1⁻¹) = ((q_rep q₁).1 * (q_rep q₀).1⁻¹) * y.1
      calc y.1 * ((q_rep q₁).1 * (q_rep q₀).1⁻¹)
          = (y.1 * ((q_rep q₁).1 * (q_rep q₀).1⁻¹) * y.1⁻¹) * y.1 := by group
        _ = ((q_rep q₁).1 * (q_rep q₀).1⁻¹) * y.1 := by rw [hconj_diff]
    · apply LinearMap.ext; intro s; apply Subtype.ext
      change (y.1.1 * (q_rep q).1.1 * (y⁻¹).1.1) s.1 =
        ((y.1 * (q_rep q).1 * y.1⁻¹ * (q_rep q).1⁻¹).1 * (q_rep q).1.1) s.1
      rw [Subgroup.coe_inv]
      have hgrp : y.1 * (q_rep q).1 * y.1⁻¹ =
          (y.1 * (q_rep q).1 * y.1⁻¹ * (q_rep q).1⁻¹) * (q_rep q).1 := by group
      have hval := congrArg Units.val hgrp
      simpa only [Units.val_mul] using LinearMap.congr_fun hval s.1
  have hEnd_nontriv : Nontrivial (Module.End (EnvAlg A) S) := by
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
    exact ⟨⟨1, 0, fun h10 => hs₀ (LinearMap.congr_fun h10 s₀)⟩⟩
  have heval_zero : ∀ c : Q_F → EnvAlg A, ∑ q : Q_F, scalS (c q) * (ρ_u (q_rep q)).1 = 0 → c = 0 :=
    artin_linear_indep_eval_zero (K := EnvAlg A) (G := F_C) (E := Module.End (EnvAlg A) S)
      hK_isField hEnd_nontriv scalS hscalS_comm ρ_u A_F hZ_cent q_rep hq_mk hconj_scal
  let evalQF : (Q_F → EnvAlg A) →+ Module.End (EnvAlg A) S :=
    { toFun := fun c => ∑ q : Q_F, scalS (c q) * (ρ_u (q_rep q)).1
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by simp [map_add, add_mul, Finset.sum_add_distrib] }
  have heval_inj : Function.Injective evalQF :=
    (injective_iff_map_eq_zero evalQF).mpr heval_zero
  have hcard_le : Nat.card Q_F ≤ m₀ ^ 2 := by
    let _ : Field (EnvAlg A) := mkFieldEnvAlg A hK_isField
    let bS := Module.Basis.ofVectorSpace (EnvAlg A) S
    let ιS := Module.Basis.ofVectorSpaceIndex (EnvAlg A) S
    let _ : Fintype ↥ιS := Fintype.ofFinite ↥ιS
    have hιS_card : Fintype.card ↥ιS = m₀ := (Module.finrank_eq_card_basis bS).symm
    let endToMat : Module.End (EnvAlg A) S → (↥ιS → ↥ιS → EnvAlg A) :=
      fun φ i => bS.equivFun (φ (bS i))
    have hendToMat_inj : Function.Injective endToMat := by
      intro φ₁ φ₂ h
      have hbasis : ∀ i : ↥ιS, φ₁ (bS i) = φ₂ (bS i) := fun i =>
        bS.equivFun.injective (congrFun h i)
      exact bS.ext hbasis
    let qK := Nat.card (EnvAlg A)
    have hqK_gt1 : 1 < qK := by
      let _ : Nontrivial (EnvAlg A) := hK_isField.nontrivial
      exact Finite.one_lt_card
    have hpow_le : qK ^ (Nat.card Q_F) ≤ qK ^ (m₀ ^ 2) := by
      calc qK ^ (Nat.card Q_F)
          = Nat.card (Q_F → EnvAlg A) := (Nat.card_fun).symm
        _ ≤ Nat.card (↥ιS → ↥ιS → EnvAlg A) :=
            Nat.card_le_card_of_injective (endToMat ∘ evalQF) (hendToMat_inj.comp heval_inj)
        _ = qK ^ (m₀ ^ 2) := by
            rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := ↥ιS), hιS_card, ← pow_mul, sq]
    exact (Nat.pow_le_pow_iff_right hqK_gt1).mp hpow_le
  exact ⟨t₀, m₀, S, ht₀_pos, hm₀_pos, hS_simp, ⟨e_FC⟩, hdim_eq, hcard_le⟩

lemma exp_two_order_bound (L : ℕ) : 5 + (2 * L + 2) ^ 2 ≤ 55 * 2 ^ L := by
  induction L with
  | zero => decide
  | succ k ih =>
    have hk_pow : k + 1 ≤ 2 ^ k := k.lt_two_pow_self
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h2]
    nlinarith

/-- Homogeneous order bound: `32 * Nat.card M ≤ 32 ^ (11 * d) * p ^ (2 * d)`. -/
theorem homogeneous_order_bound {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (M : Subgroup (GLE p d)) (hM_max : IsMaxSolvable M)
    (hM_irr : IsIrreducibleSubgroup M) (hNotImp : ¬ HasImprimitiveDecomp M) :
    32 * Nat.card M ≤ 32 ^ (11 * d) * p ^ (2 * d) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let A := maxNormAb hp M
  obtain ⟨⟨_, hA_comm, hA_norm⟩, _⟩ := maxNormAb_spec hp M
  let _ : Finite (EnvAlg A) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Field (EnvAlg A) :=
    mkFieldEnvAlg A (isField_envAlg_of_homogeneous hp hd M hM_irr hNotImp A hA_comm hA_norm)
  obtain ⟨_, _, hM_card, hM_quot_le, _⟩ :=
    galois_quotient_bound_and_gen hp hd M hM_irr hNotImp A hA_comm hA_norm
  obtain ⟨F_C, hA_le_FC, hFC_le_CM, hFC_nil, hFC_norm, hFC_max, hC₀_le_FC, hZFC_eq_A⟩ :=
    exists_fc_of_homogeneous hp M hM_max
  have hFC_comm_A := fc_commutator_le_maxNormAb hp hd M hM_max hM_irr hNotImp
    F_C hA_le_FC hFC_le_CM hFC_nil hFC_norm
  obtain ⟨hCM_card, hCM_quot_le⟩ := cm_quotient_le_aut_fc_quot hp M F_C hA_le_FC hFC_le_CM
    hFC_norm hFC_max hC₀_le_FC hZFC_eq_A hFC_comm_A
  obtain ⟨t₀, m₀, _, ht₀_pos, hm₀_pos, _, _, hdim_eq, hs_le_m₀⟩ :=
    artin_fc_quotient_bound hp hd M hM_max hM_irr hNotImp F_C hA_le_FC hFC_le_CM hFC_norm
      hZFC_eq_A hFC_comm_A
  let f := Module.finrank (ZMod p) (EnvAlg A)
  have hf_le_d : f ≤ d := by
    have htm_pos : 1 ≤ t₀ * m₀ := Nat.mul_pos ht₀_pos hm₀_pos
    nlinarith [hdim_eq]
  have hm₀_le_d : m₀ ≤ d := by
    have hf_pos : 1 ≤ f := by
      by_contra hf0
      dsimp only [f, A] at hf0
      have h0 : Module.finrank (ZMod p) (EnvAlg (maxNormAb hp M)) = 0 := by omega
      rw [h0, zero_mul] at hdim_eq
      omega
    have hft_pos : 1 ≤ f * t₀ := Nat.mul_pos hf_pos ht₀_pos
    nlinarith [hdim_eq]
  have hcard_K : Nat.card (EnvAlg A) = p ^ f := by
    let bK := Module.Basis.ofVectorSpace (ZMod p) (EnvAlg A)
    let ιK := Module.Basis.ofVectorSpaceIndex (ZMod p) (EnvAlg A)
    let _ : Fintype ↥ιK := Fintype.ofFinite ↥ιK
    have hιK : Fintype.card ↥ιK = f := (Module.finrank_eq_card_basis bK).symm
    calc Nat.card (EnvAlg A) = Nat.card (↥ιK → ZMod p) := Nat.card_congr bK.equivFun.toEquiv
      _ = (Nat.card (ZMod p)) ^ (Fintype.card ↥ιK) := by
          rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥ιK)]
      _ = p ^ f := by rw [Nat.card_zmod, hιK]
  have hA_card_le : Nat.card A ≤ p ^ f := by
    dsimp only [A]
    rw [maxNormAb_eq_envAlgUnits hp hd M hM_max]
    have hinj : Function.Injective (fun x : (envAlgUnitsToGLE A).range =>
        (Units.val (Classical.choose x.2) : EnvAlg A)) := by
      intro x y h
      have hu : Classical.choose x.2 = Classical.choose y.2 := Units.val_injective h
      apply Subtype.ext
      rw [← Classical.choose_spec x.2, ← Classical.choose_spec y.2, hu]
    calc Nat.card (envAlgUnitsToGLE A).range ≤ Nat.card (EnvAlg A) :=
          Nat.card_le_card_of_injective _ hinj
      _ = p ^ f := hcard_K
  let A_F := A.subgroupOf F_C
  have hAF_norm : A_F.Normal := ⟨fun a ha y => by
    change y.1 * a.1 * y.1⁻¹ ∈ A
    rw [← (hFC_le_CM y.2).2 a.1 ha, mul_inv_cancel_right]
    exact ha⟩
  let _ : A_F.Normal := hAF_norm
  let s := Nat.card (F_C ⧸ A_F)
  have hFC_card : Nat.card F_C = s * Nat.card A := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup A_F
    have heq : Nat.card A_F = Nat.card A := Nat.card_congr
      { toFun := fun a => ⟨a.1.1, a.2⟩, invFun := fun a => ⟨⟨a.1, hA_le_FC a.2⟩, a.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rwa [heq] at h1
  have hAut_s : Nat.card (MulAut (F_C ⧸ A_F)) ≤ s ^ (Nat.log 2 s) :=
    card_mulAut_le_pow_log (F_C ⧸ A_F)
  have hs_le_d2 : s ≤ d ^ 2 := hs_le_m₀.trans (Nat.pow_le_pow_left hm₀_le_d 2)
  let L := Nat.log 2 d
  have h2L_le_d : 2 ^ L ≤ d := Nat.pow_log_le_self 2 (by omega)
  have hd_lt : d < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) d
  have hs_lt : s < 2 ^ (2 * L + 2) := by
    calc s ≤ d ^ 2 := hs_le_d2
      _ < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hd_lt (by decide)
      _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; omega
  have hlog_s : Nat.log 2 s ≤ 2 * L + 1 := by
    by_cases hs0 : s = 0
    · simp [hs0]
    · have h1 : Nat.log 2 s < 2 * L + 2 := (Nat.log_lt_iff_lt_pow (by decide) hs0).mpr hs_lt
      omega
  have hs_pow_bound : 32 * (s ^ (Nat.log 2 s) * s) ≤ 32 ^ (11 * d) := by
    calc 32 * (s ^ (Nat.log 2 s) * s)
        = 2 ^ 5 * s ^ (Nat.log 2 s + 1) := by rw [pow_succ]; rfl
      _ ≤ 2 ^ 5 * (2 ^ (2 * L + 2)) ^ (2 * L + 2) := by
          apply Nat.mul_le_mul_left
          calc s ^ (Nat.log 2 s + 1)
              ≤ (2 ^ (2 * L + 2)) ^ (Nat.log 2 s + 1) := Nat.pow_le_pow_left hs_lt.le _
            _ ≤ (2 ^ (2 * L + 2)) ^ (2 * L + 2) :=
                Nat.pow_le_pow_right (by positivity) (by omega)
      _ = 2 ^ (5 + (2 * L + 2) ^ 2) := by rw [← pow_mul, ← sq, ← pow_add]
      _ ≤ 2 ^ (55 * 2 ^ L) := Nat.pow_le_pow_right (by decide) (exp_two_order_bound L)
      _ ≤ 2 ^ (55 * d) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 55 h2L_le_d)
      _ = 32 ^ (11 * d) := by
          have h32 : (32 : ℕ) = 2 ^ 5 := by decide
          rw [h32, ← pow_mul]
          congr 1; ring
  have hf_pf : f * p ^ f ≤ p ^ (2 * d) := by
    have hf_le_pf : f ≤ p ^ f := f.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le f)
    calc f * p ^ f ≤ p ^ f * p ^ f := Nat.mul_le_mul_right _ hf_le_pf
      _ = p ^ (2 * f) := by rw [← pow_add, two_mul]
      _ ≤ p ^ (2 * d) := Nat.pow_le_pow_right hp.pos (by omega)
  let C_M := M ⊓ Subgroup.centralizer (A : Set (GLE p d))
  have hM_eq : Nat.card M =
      Nat.card (M ⧸ C_M.subgroupOf M) * (Nat.card (C_M ⧸ F_C.subgroupOf C_M) * (s * Nat.card A)) := by
    dsimp only [C_M, A] at hCM_card ⊢
    rw [hM_card, hCM_card, hFC_card]
  calc 32 * Nat.card M
      = 32 * (Nat.card (M ⧸ C_M.subgroupOf M) *
          (Nat.card (C_M ⧸ F_C.subgroupOf C_M) * (s * Nat.card A))) := by rw [hM_eq]
    _ ≤ 32 * (f * (s ^ (Nat.log 2 s) * (s * p ^ f))) :=
        Nat.mul_le_mul_left 32 (Nat.mul_le_mul hM_quot_le
          (Nat.mul_le_mul (hCM_quot_le.trans hAut_s) (Nat.mul_le_mul_left s hA_card_le)))
    _ = (32 * (s ^ (Nat.log 2 s) * s)) * (f * p ^ f) := by ring
    _ ≤ 32 ^ (11 * d) * p ^ (2 * d) := Nat.mul_le_mul hs_pow_bound hf_pf


/- ### Section 4B: Homogeneous Subgroup Count Bound, Induction, and Main Theorem -/

lemma card_envAlg_eq_pow {p d : ℕ} (hp : p.Prime) (N : Subgroup (GLE p d)) :
    Nat.card (EnvAlg N) = p ^ (Module.finrank (ZMod p) (EnvAlg N)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (EnvAlg N) := Finite.of_injective Subtype.val Subtype.val_injective
  let b := Module.Basis.ofVectorSpace (ZMod p) (EnvAlg N)
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) (EnvAlg N)
  let _ : Fintype ↥ι := Fintype.ofFinite ↥ι
  have hι : Fintype.card ↥ι = Module.finrank (ZMod p) (EnvAlg N) :=
    (Module.finrank_eq_card_basis b).symm
  calc Nat.card (EnvAlg N) = Nat.card (↥ι → ZMod p) := Nat.card_congr b.equivFun.toEquiv
    _ = (Nat.card (ZMod p)) ^ (Fintype.card ↥ι) := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥ι)]
    _ = p ^ (Module.finrank (ZMod p) (EnvAlg N)) := by rw [Nat.card_zmod, hι]

set_option maxHeartbeats 600000 in
/-- Commutant bound: `|C_{GLE p d}(F_C)| ≤ p ^ (f * t₀ ^ 2)` via Schur + Little Wedderburn +
maximality of `A = maxNormAb hp M`. -/
lemma card_commutant_fc_le {p d : ℕ} (hp : p.Prime)
    (M : Subgroup (GLE p d)) (hM_max : IsMaxSolvable M)
    (F_C : Subgroup (GLE p d))
    (hA_le_FC : maxNormAb hp M ≤ F_C)
    (hFC_le_CM : F_C ≤ M ⊓ Subgroup.centralizer ((maxNormAb hp M) : Set (GLE p d)))
    (hFC_norm : ∀ x ∈ F_C, ∀ g ∈ M, g * x * g⁻¹ ∈ F_C)
    (t₀ : ℕ) (S : Submodule (EnvAlg F_C) (Vec p d))
    (ht₀_pos : 1 ≤ t₀) (hS_simp : IsSimpleModule (EnvAlg F_C) S)
    (e_FC : Vec p d ≃ₗ[EnvAlg F_C] (Fin t₀ → S)) :
    Nat.card (Subgroup.centralizer (F_C : Set (GLE p d))) ≤
      p ^ (Module.finrank (ZMod p) (EnvAlg (maxNormAb hp M)) * t₀ ^ 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Finite S := Finite.of_injective Subtype.val Subtype.val_injective
  let C_GL := Subgroup.centralizer (F_C : Set (GLE p d))
  have hcomm_env : ∀ u ∈ C_GL, ∀ r : EnvAlg F_C, u.1 * r.1 = r.1 * u.1 := by
    intro u hu r
    let S_u : Subalgebra (ZMod p) (EndE p d) :=
      { carrier := {x : EndE p d | u.1 * x = x * u.1}
        mul_mem' := fun {x₁ x₂} h₁ h₂ => by
          change u.1 * (x₁ * x₂) = (x₁ * x₂) * u.1
          calc u.1 * (x₁ * x₂) = (u.1 * x₁) * x₂ := (mul_assoc _ _ _).symm
            _ = (x₁ * u.1) * x₂ := by rw [h₁]
            _ = (x₁ * x₂) * u.1 := by rw [mul_assoc, h₂, mul_assoc]
        one_mem' := by change u.1 * 1 = 1 * u.1; rw [mul_one, one_mul]
        add_mem' := fun {x₁ x₂} h₁ h₂ => by
          change u.1 * (x₁ + x₂) = (x₁ + x₂) * u.1; rw [mul_add, add_mul, h₁, h₂]
        zero_mem' := by change u.1 * 0 = 0 * u.1; rw [mul_zero, zero_mul]
        algebraMap_mem' := fun c => by
          change u.1 * (algebraMap (ZMod p) (EndE p d) c) = (algebraMap (ZMod p) (EndE p d) c) * u.1
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] }
    have hle : EnvAlg F_C ≤ S_u := Algebra.adjoin_le (by
      rintro _ ⟨x, hx, rfl⟩
      exact (congrArg Units.val (hu x hx)).symm)
    exact hle r.2
  let toEndV (u : C_GL) : Module.End (EnvAlg F_C) (Vec p d) :=
    { toFun := u.1.1
      map_add' := u.1.1.map_add
      map_smul' := fun r v => by
        change (u.1.1 * r.1) v = (r.1 * u.1.1) v
        rw [hcomm_env u.1 u.2 r] }
  have htoEndV_inj : Function.Injective toEndV := fun u₁ u₂ h =>
    Subtype.ext (Units.ext (LinearMap.ext fun v => LinearMap.congr_fun h v))
  let D := Module.End (EnvAlg F_C) S
  let _ : IsSimpleModule (EnvAlg F_C) S := hS_simp
  let _ : Finite D := Finite.of_injective (fun δ : D => (δ : S → S)) DFunLike.coe_injective
  let _ : DivisionRing D := Module.End.instDivisionRing
  let fD : Field D := littleWedderburn D
  let conjE : Module.End (EnvAlg F_C) (Vec p d) ≃+* Module.End (EnvAlg F_C) (Fin t₀ → S) :=
    { toFun := fun φ => e_FC.toLinearMap.comp (φ.comp e_FC.symm.toLinearMap)
      invFun := fun ψ => e_FC.symm.toLinearMap.comp (ψ.comp e_FC.toLinearMap)
      left_inv := fun φ => LinearMap.ext fun v => by simp
      right_inv := fun ψ => LinearMap.ext fun g => by simp
      map_mul' := fun φ₁ φ₂ => LinearMap.ext fun g => by simp
      map_add' := fun φ₁ φ₂ => LinearMap.ext fun g => by simp }
  let matEquiv : Module.End (EnvAlg F_C) (Vec p d) ≃+* Matrix (Fin t₀) (Fin t₀) D :=
    conjE.trans (endVecRingEquivMatrixEnd (Fin t₀) (EnvAlg F_C) S)
  -- Diagonal embedding `diagFun : D → Module.End (EnvAlg F_C) (Fin t₀ → S)`
  let diagFun (δ : D) : Module.End (EnvAlg F_C) (Fin t₀ → S) :=
    { toFun := fun g i => δ (g i)
      map_add' := fun g₁ g₂ => funext fun i => map_add δ (g₁ i) (g₂ i)
      map_smul' := fun r g => funext fun i => δ.map_smul r (g i) }
  have hdiag_cent : ∀ (δ : D) (ψ : Module.End (EnvAlg F_C) (Fin t₀ → S)),
      diagFun δ * ψ = ψ * diagFun δ := by
    intro δ ψ
    let eM := endVecRingEquivMatrixEnd (Fin t₀) (EnvAlg F_C) S
    apply eM.injective
    rw [map_mul, map_mul]
    apply Matrix.ext; intro i j; apply LinearMap.ext; intro (s : S)
    have hdiag_entry : ∀ a b : Fin t₀, eM (diagFun δ) a b = if a = b then δ else 0 := by
      intro a b
      apply LinearMap.ext; intro (x : S)
      change δ ((Pi.single (M := fun _ : Fin t₀ => S) b x) a) = (if a = b then δ else 0) x
      by_cases hab : a = b
      · subst hab; rw [Pi.single_eq_same, if_pos rfl]
      · rw [Pi.single_eq_of_ne hab, map_zero, if_neg hab, LinearMap.zero_apply]
    change (∑ k : Fin t₀, (eM (diagFun δ) i k * eM ψ k j)) s =
      (∑ k : Fin t₀, (eM ψ i k * eM (diagFun δ) k j)) s
    simp_rw [hdiag_entry, ite_mul, zero_mul, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change (δ * eM ψ i j) s = (eM ψ i j * δ) s
    rw [fD.mul_comm δ (eM ψ i j)]
  let diagV (δ : D) : Module.End (EnvAlg F_C) (Vec p d) := conjE.symm (diagFun δ)
  let ι_D : D →+* EndE p d :=
    { toFun := fun δ =>
        { toFun := fun v => (diagV δ) v
          map_add' := (diagV δ).map_add
          map_smul' := fun c v => (diagV δ).map_smul (algebraMap (ZMod p) (EnvAlg F_C) c) v }
      map_one' := LinearMap.ext fun v => by
        change (diagV 1) v = v
        dsimp only [diagV]
        rw [show diagFun 1 = 1 from LinearMap.ext fun _ => rfl, map_one, Module.End.one_apply]
      map_mul' := fun δ₁ δ₂ => LinearMap.ext fun v => by
        change (diagV (δ₁ * δ₂)) v = (diagV δ₁) ((diagV δ₂) v)
        dsimp only [diagV]
        rw [show diagFun (δ₁ * δ₂) = diagFun δ₁ * diagFun δ₂ from LinearMap.ext fun _ => rfl,
          map_mul]
        exact Module.End.mul_apply _ _ v
      map_zero' := LinearMap.ext fun v => by
        change (diagV 0) v = 0
        dsimp only [diagV]
        rw [show diagFun 0 = 0 from LinearMap.ext fun _ => rfl, map_zero, LinearMap.zero_apply]
      map_add' := fun δ₁ δ₂ => LinearMap.ext fun v => by
        change (diagV (δ₁ + δ₂)) v = (diagV δ₁) v + (diagV δ₂) v
        dsimp only [diagV]
        rw [show diagFun (δ₁ + δ₂) = diagFun δ₁ + diagFun δ₂ from LinearMap.ext fun _ => rfl,
          map_add]
        exact LinearMap.add_apply _ _ v }
  have hι_inj : Function.Injective ι_D := by
    intro δ₁ δ₂ h
    apply LinearMap.ext; intro (s : S)
    let i₀ : Fin t₀ := ⟨0, ht₀_pos⟩
    let g₀ : Fin t₀ → S := Pi.single i₀ s
    have hv : (diagV δ₁) (e_FC.symm g₀) = (diagV δ₂) (e_FC.symm g₀) :=
      LinearMap.congr_fun h (e_FC.symm g₀)
    have hv2 : (diagFun δ₁) g₀ = (diagFun δ₂) g₀ := by
      have h1 : e_FC ((diagV δ₁) (e_FC.symm g₀)) = (diagFun δ₁) g₀ := by
        change (conjE (conjE.symm (diagFun δ₁))) g₀ = (diagFun δ₁) g₀
        rw [conjE.apply_symm_apply]
      have h2 : e_FC ((diagV δ₂) (e_FC.symm g₀)) = (diagFun δ₂) g₀ := by
        change (conjE (conjE.symm (diagFun δ₂))) g₀ = (diagFun δ₂) g₀
        rw [conjE.apply_symm_apply]
      rw [← h1, ← h2, hv]
    have hv3 := congrFun hv2 i₀
    change δ₁ (g₀ i₀) = δ₂ (g₀ i₀) at hv3
    dsimp only [g₀] at hv3
    rwa [Pi.single_eq_same] at hv3
  -- Center `Z_GL := C_GL ⊓ centralizer C_GL` equals `A := maxNormAb hp M`!
  let A := maxNormAb hp M
  let Z_GL : Subgroup (GLE p d) := C_GL ⊓ Subgroup.centralizer (C_GL : Set (GLE p d))
  have hCGL_norm : ∀ c ∈ C_GL, ∀ g ∈ M, g * c * g⁻¹ ∈ C_GL := by
    intro c hc g hg x hx
    have hx' : g⁻¹ * x * g ∈ F_C := by simpa [mul_assoc] using hFC_norm x hx g⁻¹ (M.inv_mem hg)
    have hc' := hc (g⁻¹ * x * g) hx'
    calc x * (g * c * g⁻¹) = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [hc']
      _ = (g * c * g⁻¹) * x := by group
  have hZGL_eq_A : Z_GL = A := by
    apply eq_maxNormAb_of_norm_comm hp hM_max
    · exact fun a ha => ⟨fun x hx => ((hFC_le_CM hx).2 a ha).symm,
        fun c hc => (hc a (hA_le_FC ha)).symm⟩
    · exact ⟨⟨fun x y => Subtype.ext (y.2.2 x.1 x.2.1)⟩⟩
    · intro z ⟨hzC, hzZ⟩ g hg
      refine ⟨hCGL_norm z hzC g hg, fun c hc => ?_⟩
      have hc' : g⁻¹ * c * g ∈ C_GL := by simpa [mul_assoc] using hCGL_norm c hc g⁻¹ (M.inv_mem hg)
      have hz' := hzZ (g⁻¹ * c * g) hc'
      calc c * (g * z * g⁻¹) = g * ((g⁻¹ * c * g) * z) * g⁻¹ := by group
        _ = g * (z * (g⁻¹ * c * g)) * g⁻¹ := by rw [hz']
        _ = (g * z * g⁻¹) * c := by group
  -- Every `δ : D` maps into `EnvAlg A` via `ι_D`!
  have hι_mem_A : ∀ δ : D, ι_D δ ∈ EnvAlg A := by
    intro δ
    by_cases hδ : δ = 0
    · subst hδ; rw [map_zero]; exact (EnvAlg A).zero_mem
    · let u_D : Dˣ := Units.mk0 δ hδ
      let u_gl : GLE p d := Units.map ι_D.toMonoidHom u_D
      have hu_CGL : u_gl ∈ C_GL := by
        intro x hx
        apply Units.ext; apply LinearMap.ext; intro v
        have hlin := (diagV δ).map_smul (⟨x.1, unit_val_mem_envAlg hx⟩ : EnvAlg F_C) v
        exact hlin.symm
      have hu_ZGL : u_gl ∈ Z_GL := by
        refine ⟨hu_CGL, fun c hc => ?_⟩
        apply Units.ext; apply LinearMap.ext; intro v
        have hcent_V : diagV δ * toEndV ⟨c, hc⟩ = toEndV ⟨c, hc⟩ * diagV δ := by
          apply conjE.injective
          rw [map_mul, map_mul]
          dsimp only [diagV]
          rw [conjE.apply_symm_apply]
          exact hdiag_cent δ (conjE (toEndV ⟨c, hc⟩))
        exact (LinearMap.congr_fun hcent_V v).symm
      rw [hZGL_eq_A] at hu_ZGL
      exact unit_val_mem_envAlg hu_ZGL
  let _ : Finite (EnvAlg A) := Finite.of_injective Subtype.val Subtype.val_injective
  have hcard_D : Nat.card D ≤ p ^ (Module.finrank (ZMod p) (EnvAlg A)) := by
    let toK (δ : D) : EnvAlg A := ⟨ι_D δ, hι_mem_A δ⟩
    have htoK_inj : Function.Injective toK := fun a b h => hι_inj (congrArg Subtype.val h)
    exact (Nat.card_le_card_of_injective toK htoK_inj).trans_eq (card_envAlg_eq_pow hp A)
  let cglToMat (u : C_GL) : Fin t₀ → Fin t₀ → D := matEquiv (toEndV u)
  have hcgl_inj : Function.Injective cglToMat := matEquiv.injective.comp htoEndV_inj
  calc Nat.card C_GL
      ≤ Nat.card (Fin t₀ → Fin t₀ → D) := Nat.card_le_card_of_injective cglToMat hcgl_inj
    _ = (Nat.card D) ^ (t₀ ^ 2) := by
        rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul, sq]
    _ ≤ (p ^ (Module.finrank (ZMod p) (EnvAlg A))) ^ (t₀ ^ 2) :=
        Nat.pow_le_pow_left hcard_D (t₀ ^ 2)
    _ = p ^ (Module.finrank (ZMod p) (EnvAlg A) * t₀ ^ 2) := (pow_mul _ _ _).symm

/- ### Arithmetic helper inequalities for `L = Nat.log 2 m₀` -/

lemma pow_three_le_four_pow : ∀ L : ℕ, L ^ 3 ≤ (2 ^ L) ^ 2
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by
    have ih := pow_three_le_four_pow (k + 3)
    have hstep : (k + 4) ^ 3 ≤ 4 * (k + 3) ^ 3 := by
      have hr : 4 * (k + 3) ^ 3 = (k + 4) ^ 3 + (3 * k ^ 3 + 24 * k ^ 2 + 60 * k + 44) := by ring
      omega
    have hp2 : (2 ^ (k + 4)) ^ 2 = 4 * (2 ^ (k + 3)) ^ 2 := by
      rw [pow_succ' 2 (k + 3)]; ring
    rw [hp2]; omega

lemma pow_four_le_two_mul_four_pow : ∀ L : ℕ, L ^ 4 ≤ 2 * (2 ^ L) ^ 2
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | k + 4 => by
    have ih := pow_four_le_two_mul_four_pow (k + 3)
    have hstep : (k + 4) ^ 4 ≤ 4 * (k + 3) ^ 4 := by
      have hr : 4 * (k + 3) ^ 4 =
          (k + 4) ^ 4 + (3 * k ^ 4 + 32 * k ^ 3 + 120 * k ^ 2 + 176 * k + 68) := by ring
      omega
    have hp2 : (2 ^ (k + 4)) ^ 2 = 4 * (2 ^ (k + 3)) ^ 2 := by
      rw [pow_succ' 2 (k + 3)]; ring
    rw [hp2]; omega

/- ### Part 2: Bound on `C_M` given `(A, F_C)` -/

noncomputable def chooseFC {p d : ℕ} (hp : p.Prime) (M : Subgroup (GLE p d))
    (hM_max : IsMaxSolvable M) : Subgroup (GLE p d) :=
  (exists_fc_of_homogeneous hp M hM_max).choose

lemma chooseFC_spec {p d : ℕ} (hp : p.Prime) (M : Subgroup (GLE p d))
    (hM_max : IsMaxSolvable M) :
    let A := maxNormAb hp M
    let C_M := M ⊓ Subgroup.centralizer (A : Set (GLE p d))
    let F_C := chooseFC hp M hM_max
    A ≤ F_C ∧ F_C ≤ C_M ∧ Group.IsNilpotent F_C ∧
    (∀ x ∈ F_C, ∀ g ∈ M, g * x * g⁻¹ ∈ F_C) ∧
    (∀ F' : Subgroup (GLE p d), F' ≤ C_M → Group.IsNilpotent F' →
      (∀ x ∈ F', ∀ g ∈ M, g * x * g⁻¹ ∈ F') → F_C ≤ F' → F' = F_C) ∧
    C_M ⊓ Subgroup.centralizer (F_C : Set (GLE p d)) ≤ F_C ∧
    F_C ⊓ Subgroup.centralizer (F_C : Set (GLE p d)) = A :=
  (exists_fc_of_homogeneous hp M hM_max).choose_spec

def normInCent {p d : ℕ} (A F : Subgroup (GLE p d)) : Subgroup (GLE p d) :=
  Subgroup.centralizer (A : Set (GLE p d)) ⊓ Subgroup.normalizer F

lemma mem_normalizer_of_finite_conj {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {g : G} (hn : ∀ x ∈ F, g * x * g⁻¹ ∈ F) :
    g ∈ Subgroup.normalizer F := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let f (x : F) : F := ⟨g * x.1 * g⁻¹, hn x.1 x.2⟩
  have hf_inj : Function.Injective f := fun x y h => Subtype.ext (by
    have h1 : g * x.1 * g⁻¹ = g * y.1 * g⁻¹ := congrArg Subtype.val h
    calc x.1 = g⁻¹ * (g * x.1 * g⁻¹) * g := by group
      _ = g⁻¹ * (g * y.1 * g⁻¹) * g := by rw [h1]
      _ = y.1 := by group)
  have hf_surj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, rfl⟩ |>.2
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => hn x hx, fun hgx => ?_⟩
  obtain ⟨y, hy⟩ := hf_surj ⟨g * x * g⁻¹, hgx⟩
  have h1 : g * y.1 * g⁻¹ = g * x * g⁻¹ := congrArg Subtype.val hy
  have hyx : y.1 = x := by
    calc y.1 = g⁻¹ * (g * y.1 * g⁻¹) * g := by group
      _ = g⁻¹ * (g * x * g⁻¹) * g := by rw [h1]
      _ = x := by group
  rw [← hyx]; exact y.2

def IsValidCM {p d : ℕ} (hp : p.Prime) (A₀ F₀ C : Subgroup (GLE p d)) : Prop :=
  ∃ (M : Subgroup (GLE p d)) (hM_max : IsMaxSolvable M),
    IsIrreducibleSubgroup M ∧ ¬ HasImprimitiveDecomp M ∧
    maxNormAb hp M = A₀ ∧ chooseFC hp M hM_max = F₀ ∧
    M ⊓ Subgroup.centralizer (A₀ : Set (GLE p d)) = C

lemma card_quot_subgroupOf_congr {G : Type*} [Group G]
    {A₁ A₂ F₁ F₂ : Subgroup G} (hA : A₁ = A₂) (hF : F₁ = F₂) :
    Nat.card (F₁ ⧸ A₁.subgroupOf F₁) = Nat.card (F₂ ⧸ A₂.subgroupOf F₂) := by
  subst hA; subst hF; rfl

set_option maxHeartbeats 600000 in
/-- Bound on choices of `C_M` for fixed `(A₀, F₀)`: at most `p ^ (600 * d ^ 2)`. -/
lemma card_cm_given_fc_le {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (A₀ F₀ : Subgroup (GLE p d)) :
    Nat.card {C : Subgroup (GLE p d) // IsValidCM hp A₀ F₀ C} ≤ p ^ (600 * d ^ 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Finite (Subgroup (GLE p d)) :=
    Finite.of_injective (fun H : Subgroup (GLE p d) => (H : Set (GLE p d))) SetLike.coe_injective
  let Dom := {C : Subgroup (GLE p d) // IsValidCM hp A₀ F₀ C}
  let _ : Finite Dom := Finite.of_injective Subtype.val Subtype.val_injective
  by_cases hDom : Nonempty Dom
  · obtain ⟨⟨C₀, M₀, hM₀_max, hM₀_irr, hNotImp₀, hA₀_eq, hF₀_eq, _⟩⟩ := hDom
    obtain ⟨hA₀_le_F₀, hF₀_le_CM₀, hF₀_nil, hF₀_norm₀, _, _, hZF₀_eq_A₀⟩ :=
      chooseFC_spec hp M₀ hM₀_max
    have hFC₀_comm := fc_commutator_le_maxNormAb hp hd M₀ hM₀_max hM₀_irr hNotImp₀
      (chooseFC hp M₀ hM₀_max) hA₀_le_F₀ hF₀_le_CM₀ hF₀_nil hF₀_norm₀
    obtain ⟨t₀, m₀, S₀, ht₀_pos, hm₀_pos, hS₀_simp, ⟨e_FC₀⟩, hdim_eq₀, hs_le_m₀⟩ :=
      artin_fc_quotient_bound hp hd M₀ hM₀_max hM₀_irr hNotImp₀
        (chooseFC hp M₀ hM₀_max) hA₀_le_F₀ hF₀_le_CM₀ hF₀_norm₀ hZF₀_eq_A₀ hFC₀_comm
    have hcomm_card₀ := card_commutant_fc_le hp M₀ hM₀_max (chooseFC hp M₀ hM₀_max)
      hA₀_le_F₀ hF₀_le_CM₀ hF₀_norm₀ t₀ S₀ ht₀_pos hS₀_simp e_FC₀
    let f := Module.finrank (ZMod p) (EnvAlg A₀)
    have hf_pos : 1 ≤ f := by
      by_contra hf0
      have h0 : Module.finrank (ZMod p) (EnvAlg (maxNormAb hp M₀)) = 0 := by
        rw [hA₀_eq]; dsimp only [f] at hf0; omega
      rw [h0, zero_mul] at hdim_eq₀; omega
    have hdim_eq : f * (t₀ * m₀) = d := by dsimp only [f]; rw [← hA₀_eq]; exact hdim_eq₀
    have hcomm_card : Nat.card (Subgroup.centralizer (F₀ : Set (GLE p d))) ≤ p ^ (f * t₀ ^ 2) := by
      dsimp only [f]; rw [← hA₀_eq, ← hF₀_eq]; exact hcomm_card₀
    have hA₀_le_F : A₀ ≤ F₀ := by rw [← hA₀_eq, ← hF₀_eq]; exact hA₀_le_F₀
    have hF₀_cent_A : F₀ ≤ Subgroup.centralizer (A₀ : Set (GLE p d)) := by
      rw [← hA₀_eq, ← hF₀_eq]; exact hF₀_le_CM₀.trans inf_le_right
    let A_F := A₀.subgroupOf F₀
    have hAF_norm : A_F.Normal := ⟨fun a ha y => by
      change y.1 * a.1 * y.1⁻¹ ∈ A₀
      rw [← hF₀_cent_A y.2 a.1 ha, mul_inv_cancel_right]; exact ha⟩
    let _ : A_F.Normal := hAF_norm
    let s := Nat.card (F₀ ⧸ A_F)
    have hs_le : s ≤ m₀ ^ 2 :=
      (card_quot_subgroupOf_congr hA₀_eq.symm hF₀_eq.symm).trans_le hs_le_m₀
    -- Every `c : Dom` satisfies `F₀ ≤ c.1 ≤ normInCent A₀ F₀` and `[c.1 : F₀] ≤ s ^ (Nat.log 2 s)`!
    let A_cur := A₀
    let F_cur := F₀
    have hDom_prop : ∀ c : Dom,
        F_cur ≤ c.1 ∧ c.1 ≤ normInCent A_cur F_cur ∧
        Nat.card c.1 ≤ s ^ (Nat.log 2 s) * Nat.card F_cur := by
      rintro ⟨C, M, hM_max, hM_irr, hNotImp, hA_M, hF_M, hC_M⟩
      change F_cur ≤ C ∧ C ≤ normInCent A_cur F_cur ∧
        Nat.card C ≤ s ^ (Nat.log 2 s) * Nat.card F_cur
      obtain ⟨hA_le_FC, hFC_le_CM, hFC_nil, hFC_norm, hFC_max, hC₀_le_FC, hZFC_eq_A⟩ :=
        chooseFC_spec hp M hM_max
      have hFC_comm_M := fc_commutator_le_maxNormAb hp hd M hM_max hM_irr hNotImp
        (chooseFC hp M hM_max) hA_le_FC hFC_le_CM hFC_nil hFC_norm
      obtain ⟨hCM_card, hCM_quot⟩ := cm_quotient_le_aut_fc_quot hp M (chooseFC hp M hM_max)
        hA_le_FC hFC_le_CM hFC_norm hFC_max hC₀_le_FC hZFC_eq_A hFC_comm_M
      let A_FM := (maxNormAb hp M).subgroupOf (chooseFC hp M hM_max)
      have hAFM_norm : A_FM.Normal := ⟨fun a ha y => by
        change y.1 * a.1 * y.1⁻¹ ∈ maxNormAb hp M
        rw [← (hFC_le_CM.trans inf_le_right) y.2 a.1 ha, mul_inv_cancel_right]; exact ha⟩
      let _ : A_FM.Normal := hAFM_norm
      have hAut_le : Nat.card (MulAut ((chooseFC hp M hM_max) ⧸ A_FM)) ≤ s ^ (Nat.log 2 s) := by
        have hcard_eq : Nat.card ((chooseFC hp M hM_max) ⧸ A_FM) = s :=
          card_quot_subgroupOf_congr hA_M hF_M
        exact (card_mulAut_le_pow_log _).trans (by rw [hcard_eq])
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [F_cur]
        rw [← hC_M, ← hA_M, ← hF_M]; exact hFC_le_CM
      · intro g hg
        rw [← hC_M] at hg
        refine ⟨hg.2, mem_normalizer_of_finite_conj F_cur fun x hx => ?_⟩
        dsimp only [F_cur] at hx ⊢
        rw [← hF_M] at hx ⊢
        exact hFC_norm x hx g hg.1
      · have hCM_eq : M ⊓ Subgroup.centralizer ((maxNormAb hp M) : Set (GLE p d)) = C := by
          rw [hA_M]; exact hC_M
        rw [← hCM_eq, hCM_card]
        rw [show Nat.card (chooseFC hp M hM_max) = Nat.card F_cur by dsimp only [F_cur]; rw [hF_M]]
        exact Nat.mul_le_mul_right _ (hCM_quot.trans hAut_le)
    rcases eq_or_lt_of_le hm₀_pos with rfl | hm₀2
    · -- `m₀ = 1` => `s ≤ 1` => `s ^ (Nat.log 2 s) ≤ 1` => `c.1 = F_cur`!
      have hs1 : s ≤ 1 := by simpa using hs_le
      have hspow1 : s ^ (Nat.log 2 s) ≤ 1 := by interval_cases s <;> decide
      have hsub : Subsingleton Dom := ⟨fun c₁ c₂ => Subtype.ext (by
        have hle_eq : ∀ c : Dom, c.1 = F_cur := fun c => by
          obtain ⟨hF_le, _, hcard_c⟩ := hDom_prop c
          have hcard_le : Nat.card c.1 ≤ Nat.card F_cur :=
            hcard_c.trans (by nlinarith)
          let inc (x : F_cur) : c.1 := ⟨x.1, hF_le x.2⟩
          have hinj : Function.Injective inc := fun x y h =>
            Subtype.ext (congrArg (Subtype.val : c.1 → GLE p d) h)
          let _ : Fintype F_cur := Fintype.ofFinite _
          let _ : Fintype c.1 := Fintype.ofFinite _
          have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
            ⟨hinj, le_antisymm (Fintype.card_le_of_injective inc hinj)
              (by rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card])⟩
          apply le_antisymm _ hF_le
          intro y hy; obtain ⟨x, hx⟩ := hbij.2 ⟨y, hy⟩
          have hxy : x.1 = y := congrArg Subtype.val hx; rw [← hxy]; exact x.2
        exact (hle_eq c₁).trans (hle_eq c₂).symm)⟩
      exact (Finite.card_le_one_iff_subsingleton.mpr hsub).trans (Nat.one_le_pow _ _ hp.pos)
    · -- `2 ≤ m₀`: `L := Nat.log 2 m₀ ≥ 1`!
      let L := Nat.log 2 m₀
      have hL_pos : 1 ≤ L := Nat.log_pos (by decide) hm₀2
      have h2L_le_m₀ : 2 ^ L ≤ m₀ := Nat.pow_log_le_self 2 (by omega)
      have hm₀_lt : m₀ < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) m₀
      have hs_lt : s < 2 ^ (4 * L) := by
        calc s ≤ m₀ ^ 2 := hs_le
          _ < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hm₀_lt (by decide)
          _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; omega
          _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by decide) (by omega)
      have hlog_s : Nat.log 2 s ≤ 4 * L := by
        by_cases hs0 : s = 0
        · simp [hs0]
        · exact ((Nat.log_lt_iff_lt_pow (by decide) hs0).mpr hs_lt).le
      have hspow_le : s ^ (Nat.log 2 s) ≤ 2 ^ (16 * L ^ 2) := by
        calc s ^ (Nat.log 2 s)
            ≤ (2 ^ (4 * L)) ^ (Nat.log 2 s) := Nat.pow_le_pow_left hs_lt.le _
          _ ≤ (2 ^ (4 * L)) ^ (4 * L) := Nat.pow_le_pow_right (by positivity) hlog_s
          _ = 2 ^ (16 * L ^ 2) := by rw [← pow_mul]; congr 1; ring
      -- Bound `Nat.card (normInCent A_cur F_cur)`!
      let N_AF := normInCent A_cur F_cur
      let C_GL := Subgroup.centralizer (F_cur : Set (GLE p d))
      let K_cent := C_GL.subgroupOf N_AF
      have hK_norm : K_cent.Normal := ⟨fun c hc g => by
        intro x hx
        have hx' : g.1⁻¹ * x * g.1 ∈ F_cur := by
          simpa using (Subgroup.mem_normalizer_iff.mp (N_AF.inv_mem g.2).2 x).mp hx
        have hc' : (g.1⁻¹ * x * g.1) * c.1 = c.1 * (g.1⁻¹ * x * g.1) :=
          hc (g.1⁻¹ * x * g.1) hx'
        calc x * (g.1 * c.1 * g.1⁻¹) = g.1 * ((g.1⁻¹ * x * g.1) * c.1) * g.1⁻¹ := by group
          _ = g.1 * (c.1 * (g.1⁻¹ * x * g.1)) * g.1⁻¹ := by rw [hc']
          _ = (g.1 * c.1 * g.1⁻¹) * x := by group⟩
      let _ : K_cent.Normal := hK_norm
      obtain ⟨gen_Q, hgen_Q⟩ := exists_gen_fin_log (⊤ : Subgroup (F_cur ⧸ A_F))
      let x_gen (i : Fin (Nat.log 2 s)) : F_cur := Quotient.out (gen_Q i)
      let cosetCode (q : N_AF ⧸ K_cent) : Fin (Nat.log 2 s) → F_cur :=
        fun i =>
          let g := Quotient.out q
          ⟨g.1 * (x_gen i).1 * g.1⁻¹, (Subgroup.mem_normalizer_iff.mp g.2.2 _).mp (x_gen i).2⟩
      have hcoset_inj : Function.Injective cosetCode := by
        intro q₁ q₂ h
        let g₁ := Quotient.out q₁
        let g₂ := Quotient.out q₂
        have hq₁ : QuotientGroup.mk (s := K_cent) g₁ = q₁ := Quotient.out_eq q₁
        have hq₂ : QuotientGroup.mk (s := K_cent) g₂ = q₂ := Quotient.out_eq q₂
        rw [← hq₁, ← hq₂, QuotientGroup.eq]
        -- Show `g₁⁻¹ * g₂ ∈ K_cent`, i.e. `g₁.1⁻¹ * g₂.1` commutes with all `x ∈ F_cur`!
        let u := g₁.1⁻¹ * g₂.1
        have hu_A : ∀ a ∈ A_cur, a * u = u * a := (g₁⁻¹ * g₂).2.1
        have hu_gen : ∀ i : Fin (Nat.log 2 s), (x_gen i).1 * u = u * (x_gen i).1 := by
          intro i
          have hi : g₁.1 * (x_gen i).1 * g₁.1⁻¹ = g₂.1 * (x_gen i).1 * g₂.1⁻¹ :=
            congrArg Subtype.val (congrFun h i)
          dsimp only [u]
          calc (x_gen i).1 * (g₁.1⁻¹ * g₂.1)
              = g₁.1⁻¹ * (g₁.1 * (x_gen i).1 * g₁.1⁻¹) * g₂.1 := by group
            _ = g₁.1⁻¹ * (g₂.1 * (x_gen i).1 * g₂.1⁻¹) * g₂.1 := by rw [hi]
            _ = (g₁.1⁻¹ * g₂.1) * (x_gen i).1 := by group
        let Cent_u : Subgroup F_cur :=
          { carrier := {y : F_cur | y.1 * u = u * y.1}
            one_mem' := by simp
            mul_mem' := fun {y₁ y₂} h₁ h₂ => by
              change (y₁.1 * y₂.1) * u = u * (y₁.1 * y₂.1)
              rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
            inv_mem' := fun {y} hy => by
              change y.1⁻¹ * u = u * y.1⁻¹
              calc y.1⁻¹ * u = y.1⁻¹ * (u * y.1) * y.1⁻¹ := by group
                _ = y.1⁻¹ * (y.1 * u) * y.1⁻¹ := by rw [← hy]
                _ = u * y.1⁻¹ := by group }
        have hAF_le_Cu : A_F ≤ Cent_u := fun a ha => hu_A a.1 ha
        have htop_Cu : Cent_u = ⊤ := by
          rw [eq_top_iff]
          intro y _
          have hq_mem : QuotientGroup.mk' A_F y ∈ (⊤ : Subgroup (F_cur ⧸ A_F)) := Subgroup.mem_top _
          rw [← hgen_Q] at hq_mem
          have hcl_le : Subgroup.closure (Set.range gen_Q) ≤ Cent_u.map (QuotientGroup.mk' A_F) := by
            rw [Subgroup.closure_le]
            rintro _ ⟨i, rfl⟩
            exact ⟨x_gen i, hu_gen i, Quotient.out_eq (gen_Q i)⟩
          obtain ⟨z, hzCu, hzy⟩ := hcl_le hq_mem
          have hdiff : z⁻¹ * y ∈ A_F := (QuotientGroup.eq.mp hzy)
          have hy_eq : y = z * (z⁻¹ * y) := by group
          rw [hy_eq]
          exact Cent_u.mul_mem hzCu (hAF_le_Cu hdiff)
        intro x hx
        have hx_Cu : (⟨x, hx⟩ : F_cur) ∈ Cent_u := htop_Cu.symm ▸ Subgroup.mem_top _
        exact hx_Cu
      have hA_card : Nat.card A_cur ≤ p ^ f := by
        dsimp only [A_cur, f]
        let A_M₀ := maxNormAb hp M₀
        have heq_f : Module.finrank (ZMod p) (EnvAlg A₀) = Module.finrank (ZMod p) (EnvAlg A_M₀) := by
          rw [← hA₀_eq]
        have heq_c : Nat.card A₀ = Nat.card A_M₀ := by rw [← hA₀_eq]
        rw [heq_f, heq_c]
        have h1 : A_M₀ = (envAlgUnitsToGLE A_M₀).range := maxNormAb_eq_envAlgUnits hp hd M₀ hM₀_max
        let _ : Finite (EnvAlg A_M₀) := Finite.of_injective Subtype.val Subtype.val_injective
        have hinj : Function.Injective (fun x : (envAlgUnitsToGLE A_M₀).range =>
            (Units.val (Classical.choose x.2) : EnvAlg A_M₀)) := fun x y h => by
          have hu : Classical.choose x.2 = Classical.choose y.2 := Units.val_injective h
          apply Subtype.ext
          rw [← Classical.choose_spec x.2, ← Classical.choose_spec y.2, hu]
        calc Nat.card A_M₀ = Nat.card (envAlgUnitsToGLE A_M₀).range := by rw [← h1]
          _ ≤ Nat.card (EnvAlg A_M₀) := Nat.card_le_card_of_injective _ hinj
          _ = p ^ Module.finrank (ZMod p) (EnvAlg A_M₀) := card_envAlg_eq_pow hp A_M₀
      have hF_card : Nat.card F_cur ≤ p ^ (4 * L + f) := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup A_F
        have heq_AF : Nat.card A_F = Nat.card A_cur := Nat.card_congr
          { toFun := fun a => ⟨a.1.1, a.2⟩, invFun := fun a => ⟨⟨a.1, hA₀_le_F a.2⟩, a.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [heq_AF] at h1
        calc Nat.card F_cur = s * Nat.card A_cur := h1
          _ ≤ 2 ^ (4 * L) * p ^ f := Nat.mul_le_mul hs_lt.le hA_card
          _ ≤ p ^ (4 * L) * p ^ f := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.two_le _)
          _ = p ^ (4 * L + f) := (pow_add p _ _).symm
      have hNAF_card : Nat.card N_AF ≤ p ^ (f * t₀ ^ 2 + 4 * f * L + 16 * L ^ 2) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup K_cent
        have hK_le : Nat.card K_cent ≤ Nat.card C_GL :=
          Nat.card_le_card_of_injective (fun x : K_cent => (⟨x.1.1, x.2⟩ : C_GL))
            (fun a b h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : C_GL → GLE p d) h)))
        have hQ_le : Nat.card (N_AF ⧸ K_cent) ≤ (Nat.card F_cur) ^ (Nat.log 2 s) := by
          calc Nat.card (N_AF ⧸ K_cent)
              ≤ Nat.card (Fin (Nat.log 2 s) → F_cur) :=
                Nat.card_le_card_of_injective cosetCode hcoset_inj
            _ = (Nat.card F_cur) ^ (Nat.log 2 s) := by rw [Nat.card_fun, Nat.card_fin]
        have hpow_F : (Nat.card F_cur) ^ (Nat.log 2 s) ≤ p ^ (4 * f * L + 16 * L ^ 2) := by
          calc (Nat.card F_cur) ^ (Nat.log 2 s)
              ≤ (p ^ (4 * L + f)) ^ (Nat.log 2 s) := Nat.pow_le_pow_left hF_card _
            _ ≤ (p ^ (4 * L + f)) ^ (4 * L) :=
                Nat.pow_le_pow_right (Nat.one_le_pow _ p hp.pos) hlog_s
            _ = p ^ (4 * f * L + 16 * L ^ 2) := by rw [← pow_mul]; congr 1; ring
        calc Nat.card N_AF = Nat.card (N_AF ⧸ K_cent) * Nat.card K_cent := hmul
          _ ≤ p ^ (4 * f * L + 16 * L ^ 2) * p ^ (f * t₀ ^ 2) :=
              Nat.mul_le_mul (hQ_le.trans hpow_F) (hK_le.trans hcomm_card)
          _ = p ^ (f * t₀ ^ 2 + 4 * f * L + 16 * L ^ 2) := by
              rw [← pow_add]; congr 1; ring
      -- Every `c : Dom` is generated over `F_cur` by `16 * L ^ 2` elements of `N_AF`!
      have hex_gen : ∀ c : Dom, ∃ v : Fin (16 * L ^ 2) → N_AF,
          c.1 = F_cur ⊔ Subgroup.closure (Set.range (fun i => (v i).1)) := by
        intro c
        obtain ⟨hF_le, hc_NAF, hcard_c⟩ := hDom_prop c
        let _ : Fintype (GLE p d) := Fintype.ofFinite _
        let sC : Finset (GLE p d) := (c.1 : Set (GLE p d)).toFinset
        obtain ⟨t, hts, hcl, hpow⟩ := thin_relative_generators F_cur sC
        have hsC_cl : Subgroup.closure (sC : Set (GLE p d)) = c.1 := by simp [sC]
        rw [hsC_cl, sup_eq_right.mpr hF_le] at hcl hpow
        have hF_pos : 0 < Nat.card F_cur := Nat.card_pos
        have h2t : 2 ^ t.card ≤ 2 ^ (16 * L ^ 2) := by
          have h1 : 2 ^ t.card * Nat.card F_cur ≤ 2 ^ (16 * L ^ 2) * Nat.card F_cur :=
            hpow.trans (hcard_c.trans (Nat.mul_le_mul_right _ hspow_le))
          exact Nat.le_of_mul_le_mul_right h1 hF_pos
        have ht_le : t.card ≤ 16 * L ^ 2 := (Nat.pow_le_pow_iff_right (by decide)).mp h2t
        let e_t : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
        let v (i : Fin (16 * L ^ 2)) : N_AF :=
          if hi : i.val < t.card then
            ⟨(e_t ⟨i.val, hi⟩).1, hc_NAF ((Set.mem_toFinset).mp (hts (e_t ⟨i.val, hi⟩).2))⟩
          else 1
        refine ⟨v, hcl.symm.trans ?_⟩
        congr 1
        apply le_antisymm
        · rw [Subgroup.closure_le]
          intro x hx
          let j := e_t.symm ⟨x, hx⟩
          refine Subgroup.subset_closure ⟨⟨j.val, j.isLt.trans_le ht_le⟩, ?_⟩
          dsimp only [v]; rw [dif_pos j.isLt]
          exact congrArg Subtype.val (e_t.apply_symm_apply ⟨x, hx⟩)
        · rw [Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          dsimp only [v]
          split_ifs with hi
          · exact Subgroup.subset_closure (e_t ⟨i.val, hi⟩).2
          · exact Subgroup.one_mem _
      choose encC hencC using hex_gen
      have hencC_inj : Function.Injective encC := fun c₁ c₂ h =>
        Subtype.ext ((hencC c₁).trans (by rw [h]; exact (hencC c₂).symm))
      have hexp_bound : 16 * L ^ 2 * (f * t₀ ^ 2 + 4 * f * L + 16 * L ^ 2) ≤ 600 * d ^ 2 := by
        have hL2 : L ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left L.lt_two_pow_self.le 2
        have hL3 : L ^ 3 ≤ (2 ^ L) ^ 2 := pow_three_le_four_pow L
        have hL4 : L ^ 4 ≤ 2 * (2 ^ L) ^ 2 := pow_four_le_two_mul_four_pow L
        have hd_ge : f * t₀ * 2 ^ L ≤ d := by
          calc f * t₀ * 2 ^ L = f * (t₀ * 2 ^ L) := by ring
            _ ≤ f * (t₀ * m₀) := Nat.mul_le_mul_left f (Nat.mul_le_mul_left t₀ h2L_le_m₀)
            _ = d := hdim_eq
        have hd2_ge : f ^ 2 * t₀ ^ 2 * (2 ^ L) ^ 2 ≤ d ^ 2 := by
          calc f ^ 2 * t₀ ^ 2 * (2 ^ L) ^ 2 = (f * t₀ * 2 ^ L) ^ 2 := by ring
            _ ≤ d ^ 2 := Nat.pow_le_pow_left hd_ge 2
        have hf1 : f ≤ f ^ 2 := Nat.le_self_pow (by decide) f
        have ht1 : 1 ≤ t₀ ^ 2 := Nat.one_le_pow 2 t₀ ht₀_pos
        have hf1_pos : 1 ≤ f ^ 2 := Nat.one_le_pow 2 f hf_pos
        have hterm1 : 16 * L ^ 2 * (f * t₀ ^ 2) ≤ 16 * d ^ 2 := by
          calc 16 * L ^ 2 * (f * t₀ ^ 2)
              = 16 * (f * t₀ ^ 2 * L ^ 2) := by ring
            _ ≤ 16 * (f ^ 2 * t₀ ^ 2 * (2 ^ L) ^ 2) :=
                Nat.mul_le_mul_left 16 (Nat.mul_le_mul (Nat.mul_le_mul_right _ hf1) hL2)
            _ ≤ 16 * d ^ 2 := Nat.mul_le_mul_left 16 hd2_ge
        have hterm2 : 64 * f * L ^ 3 ≤ 64 * d ^ 2 := by
          calc 64 * f * L ^ 3
              = 64 * ((f * 1) * L ^ 3) := by ring
            _ ≤ 64 * ((f ^ 2 * t₀ ^ 2) * (2 ^ L) ^ 2) :=
                Nat.mul_le_mul_left 64 (Nat.mul_le_mul (Nat.mul_le_mul hf1 ht1) hL3)
            _ ≤ 64 * d ^ 2 := Nat.mul_le_mul_left 64 hd2_ge
        have hterm3 : 256 * L ^ 4 ≤ 512 * d ^ 2 := by
          calc 256 * L ^ 4 ≤ 256 * (2 * (2 ^ L) ^ 2) := Nat.mul_le_mul_left 256 hL4
            _ = 512 * (1 * (2 ^ L) ^ 2) := by ring
            _ ≤ 512 * ((f ^ 2 * t₀ ^ 2) * (2 ^ L) ^ 2) :=
                Nat.mul_le_mul_left 512 (Nat.mul_le_mul_right _ (Nat.mul_pos hf1_pos ht1))
            _ ≤ 512 * d ^ 2 := Nat.mul_le_mul_left 512 hd2_ge
        have hexpand : 16 * L ^ 2 * (f * t₀ ^ 2 + 4 * f * L + 16 * L ^ 2) =
            16 * L ^ 2 * (f * t₀ ^ 2) + 64 * f * L ^ 3 + 256 * L ^ 4 := by ring
        rw [hexpand]; omega
      calc Nat.card Dom
          ≤ Nat.card (Fin (16 * L ^ 2) → N_AF) := Nat.card_le_card_of_injective encC hencC_inj
        _ = (Nat.card N_AF) ^ (16 * L ^ 2) := by rw [Nat.card_fun, Nat.card_fin]
        _ ≤ (p ^ (f * t₀ ^ 2 + 4 * f * L + 16 * L ^ 2)) ^ (16 * L ^ 2) :=
            Nat.pow_le_pow_left hNAF_card _
        _ = p ^ (16 * L ^ 2 * (f * t₀ ^ 2 + 4 * f * L + 16 * L ^ 2)) := by
            rw [← pow_mul, mul_comm]
        _ ≤ p ^ (600 * d ^ 2) := Nat.pow_le_pow_right hp.pos hexp_bound
  · rw [not_nonempty_iff] at hDom
    have hc : Nat.card Dom = 0 := (@Nat.card_eq_zero Dom).mpr (Or.inl hDom)
    rw [hc]; exact Nat.zero_le _

/- ### Part 3A: Goursat-Graph Isomorphism of Central Extensions with Identical `(n, lam, mu)` -/

def wordPow {G : Type*} [Monoid G] : ∀ {k : ℕ}, (Fin k → G) → (Fin k → ℕ) → G
  | 0, _, _ => 1
  | _ + 1, x, c => (x 0) ^ (c 0) * wordPow (fun i => x i.succ) (fun i => c i.succ)

lemma wordPow_zero {G : Type*} [Monoid G] :
    ∀ {m : ℕ} (x : Fin m → G), wordPow x (fun _ => 0) = 1
  | 0, _ => rfl
  | _ + 1, x => by simp [wordPow, wordPow_zero (fun i => x i.succ)]

def stepWord {A : Type*} [CommGroup A] :
    ∀ {k : ℕ} (n : Fin k → ℕ) (_hn : ∀ i, 1 ≤ n i) (_lam : Fin k → A) (_mu : Fin k → Fin k → A)
      (_j : Fin k) (_c : ∀ i : Fin k, Fin (n i)), (∀ i : Fin k, Fin (n i)) × A
  | 0, _, _, _, _, j, _ => Fin.elim0 j
  | _ + 1, n, hn, lam, mu, j, c =>
    Fin.cases
      (if hlt : (c 0).val + 1 < n 0 then
        (Fin.cons ⟨(c 0).val + 1, hlt⟩ (fun i => c i.succ), 1)
       else
        (Fin.cons ⟨0, hn 0⟩ (fun i => c i.succ), lam 0))
      (fun j' =>
        let res := stepWord (fun i => n i.succ) (fun i => hn i.succ)
          (fun i => lam i.succ) (fun i₁ i₂ => mu i₁.succ i₂.succ) j' (fun i => c i.succ)
        (Fin.cons (c 0) res.1, (mu j'.succ 0) ^ (c 0).val * res.2))
      j

lemma comm_pow_central {G A : Type*} [Group G] [CommGroup A] (ι : A →* G)
    (hcent : ∀ a : A, ∀ g : G, ι a * g = g * ι a)
    {x y : G} {z : A} (hcomm : x * y * x⁻¹ * y⁻¹ = ι z) :
    ∀ m : ℕ, x * y ^ m = y ^ m * x * ι (z ^ m)
  | 0 => by simp
  | m + 1 => by
    have ih := comm_pow_central ι hcent hcomm m
    have hxy : x * y = y * x * ι z := by
      calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
        _ = ι z * (y * x) := by rw [hcomm]
        _ = y * x * ι z := hcent z (y * x)
    calc x * y ^ (m + 1)
        = (x * y ^ m) * y := by rw [pow_succ, ← mul_assoc]
      _ = y ^ m * x * ι (z ^ m) * y := by rw [ih]
      _ = y ^ m * x * (y * ι (z ^ m)) := by rw [mul_assoc (y ^ m * x), hcent (z ^ m) y]
      _ = y ^ m * (x * y) * ι (z ^ m) := by group
      _ = y ^ m * (y * x * ι z) * ι (z ^ m) := by rw [hxy]
      _ = y ^ (m + 1) * x * ι (z ^ (m + 1)) := by
          rw [pow_succ, pow_succ', map_mul]
          have hc := hcent z (ι (z ^ m))
          group

lemma mul_wordPow_eq_stepWord {G A : Type*} [Group G] [CommGroup A] (ι : A →* G)
    (hcent : ∀ a : A, ∀ g : G, ι a * g = g * ι a) :
    ∀ {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) (lam : Fin k → A) (mu : Fin k → Fin k → A)
      (x : Fin k → G)
      (_hpow : ∀ i, (x i) ^ (n i) = ι (lam i))
      (_hcomm : ∀ i j, x i * x j * (x i)⁻¹ * (x j)⁻¹ = ι (mu i j))
      (j : Fin k) (c : ∀ i : Fin k, Fin (n i)) (a : A),
      x j * (wordPow x (fun i => (c i).val) * ι a) =
        wordPow x (fun i => ((stepWord n hn lam mu j c).1 i).val) *
          ι ((stepWord n hn lam mu j c).2 * a)
  | 0, _, _, _, _, _, _, _, j, _, _ => Fin.elim0 j
  | k + 1, n, hn, lam, mu, x, hpow, hcomm, j, c, a => by
    refine Fin.cases ?_ (fun j' => ?_) j
    · -- `j = 0`
      dsimp only [stepWord, Fin.cases_zero, wordPow]
      by_cases hlt : (c 0).val + 1 < n 0
      · rw [dif_pos hlt]
        simp only [Fin.cons_zero, Fin.cons_succ, one_mul]
        rw [← mul_assoc, ← mul_assoc, ← pow_succ']
      · rw [dif_neg hlt]
        simp only [Fin.cons_zero, Fin.cons_succ, pow_zero, one_mul, map_mul]
        have heq_n : (c 0).val + 1 = n 0 := by have := (c 0).isLt; omega
        calc x 0 * ((x 0) ^ (c 0).val * wordPow (fun i => x i.succ) (fun i => (c i.succ).val) * ι a)
            = (x 0) ^ ((c 0).val + 1) * wordPow (fun i => x i.succ) (fun i => (c i.succ).val) * ι a := by
                rw [← mul_assoc, ← mul_assoc, ← pow_succ']
          _ = ι (lam 0) * wordPow (fun i => x i.succ) (fun i => (c i.succ).val) * ι a := by
                rw [heq_n, hpow 0]
          _ = wordPow (fun i => x i.succ) (fun i => (c i.succ).val) * (ι (lam 0) * ι a) := by
                rw [hcent (lam 0) _, mul_assoc]
    · -- `j = j'.succ`
      dsimp only [stepWord, Fin.cases_succ, wordPow]
      let tail := wordPow (fun i => x i.succ) (fun i => (c i.succ).val)
      have hc0 := comm_pow_central ι hcent (hcomm j'.succ 0) (c 0).val
      have ih := mul_wordPow_eq_stepWord ι hcent (fun i => n i.succ) (fun i => hn i.succ)
        (fun i => lam i.succ) (fun i₁ i₂ => mu i₁.succ i₂.succ) (fun i => x i.succ)
        (fun i => hpow i.succ) (fun i₁ i₂ => hcomm i₁.succ i₂.succ) j' (fun i => c i.succ) a
      simp only [Fin.cons_zero, Fin.cons_succ]
      let res := stepWord (fun i => n i.succ) (fun i => hn i.succ)
        (fun i => lam i.succ) (fun i₁ i₂ => mu i₁.succ i₂.succ) j' (fun i => c i.succ)
      change x j'.succ * ((x 0) ^ (c 0).val * tail * ι a) =
        (x 0) ^ (c 0).val * wordPow (fun i => x i.succ) (fun i => (res.1 i).val) *
          ι ((mu j'.succ 0) ^ (c 0).val * res.2 * a)
      calc x j'.succ * ((x 0) ^ (c 0).val * tail * ι a)
          = (x j'.succ * (x 0) ^ (c 0).val) * (tail * ι a) := by group
        _ = ((x 0) ^ (c 0).val * x j'.succ * ι ((mu j'.succ 0) ^ (c 0).val)) * (tail * ι a) := by
              rw [hc0]
        _ = (x 0) ^ (c 0).val * x j'.succ * (tail * ι a * ι ((mu j'.succ 0) ^ (c 0).val)) := by
              rw [mul_assoc ((x 0) ^ (c 0).val * x j'.succ), hcent _ (tail * ι a)]
        _ = (x 0) ^ (c 0).val * (x j'.succ * (tail * ι a)) * ι ((mu j'.succ 0) ^ (c 0).val) := by
              group
        _ = (x 0) ^ (c 0).val *
              (wordPow (fun i => x i.succ) (fun i => (res.1 i).val) * ι (res.2 * a)) *
              ι ((mu j'.succ 0) ^ (c 0).val) := by rw [ih]
        _ = (x 0) ^ (c 0).val * wordPow (fun i => x i.succ) (fun i => (res.1 i).val) *
              ι ((mu j'.succ 0) ^ (c 0).val * res.2 * a) := by
              rw [mul_assoc ((x 0) ^ (c 0).val), mul_assoc, ← map_mul,
                mul_comm (res.2 * a), ← mul_assoc ((mu j'.succ 0) ^ (c 0).val) res.2 a,
                ← mul_assoc ((x 0) ^ (c 0).val)]

lemma closure_subset_of_mul_left_closed {P : Type*} [Group P] [Finite P]
    (gens : Set P) (S : Set P) (h1 : (1 : P) ∈ S)
    (hmul : ∀ g ∈ gens, ∀ p ∈ S, g * p ∈ S) :
    (Subgroup.closure gens : Set P) ⊆ S := by
  let H : Subgroup P :=
    { carrier := {q : P | ∀ p ∈ S, q * p ∈ S}
      one_mem' := fun p hp => by simpa using hp
      mul_mem' := fun {q₁ q₂} h₁ h₂ p hp => by rw [mul_assoc]; exact h₁ _ (h₂ p hp)
      inv_mem' := fun {q} hq p hp => by
        have hpow_mem : ∀ m : ℕ, ∀ p' ∈ S, q ^ m * p' ∈ S := by
          intro m
          induction m with
          | zero => intro p' hp'; simpa using hp'
          | succ m ih => intro p' hp'; rw [pow_succ', mul_assoc]; exact hq _ (ih p' hp')
        have hpos : 0 < orderOf q := orderOf_pos q
        have hinv_eq : q⁻¹ = q ^ (orderOf q - 1) := by
          apply mul_left_cancel (a := q)
          rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        rw [hinv_eq]
        exact hpow_mem (orderOf q - 1) p hp }
  have hle : Subgroup.closure gens ≤ H := (Subgroup.closure_le H).mpr hmul
  intro q hq
  simpa using hle hq 1 h1

lemma central_ext_iso_of_same_data {F₁ F₂ A : Type*}
    [Group F₁] [Finite F₁] [Group F₂] [Finite F₂] [CommGroup A] [Finite A]
    (ι₁ : A →* F₁) (ι₂ : A →* F₂)
    (hcent₁ : ∀ a : A, ∀ x : F₁, ι₁ a * x = x * ι₁ a)
    (hcent₂ : ∀ a : A, ∀ y : F₂, ι₂ a * y = y * ι₂ a)
    {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i)
    (lam : Fin k → A) (mu : Fin k → Fin k → A)
    (x₁ : Fin k → F₁) (x₂ : Fin k → F₂)
    (hgen₁ : Subgroup.closure (Set.range ι₁ ∪ Set.range x₁) = ⊤)
    (hgen₂ : Subgroup.closure (Set.range ι₂ ∪ Set.range x₂) = ⊤)
    (hcard₁ : Nat.card F₁ = (∏ i : Fin k, n i) * Nat.card A)
    (hcard₂ : Nat.card F₂ = (∏ i : Fin k, n i) * Nat.card A)
    (hpow₁ : ∀ i, (x₁ i) ^ (n i) = ι₁ (lam i))
    (hpow₂ : ∀ i, (x₂ i) ^ (n i) = ι₂ (lam i))
    (hcomm₁ : ∀ i j, x₁ i * x₁ j * (x₁ i)⁻¹ * (x₁ j)⁻¹ = ι₁ (mu i j))
    (hcomm₂ : ∀ i j, x₂ i * x₂ j * (x₂ i)⁻¹ * (x₂ j)⁻¹ = ι₂ (mu i j)) :
    Nonempty (F₁ ≃* F₂) := by
  classical
  let normMap (ca : (∀ i : Fin k, Fin (n i)) × A) : F₁ × F₂ :=
    (wordPow x₁ (fun i => (ca.1 i).val) * ι₁ ca.2,
     wordPow x₂ (fun i => (ca.1 i).val) * ι₂ ca.2)
  let S_norm : Set (F₁ × F₂) := Set.range normMap
  have h1_S : (1 : F₁ × F₂) ∈ S_norm :=
    ⟨(fun i => ⟨0, hn i⟩, 1),
      Prod.ext (by simp [normMap, wordPow_zero x₁]) (by simp [normMap, wordPow_zero x₂])⟩
  let gens : Set (F₁ × F₂) :=
    Set.range (fun a : A => (ι₁ a, ι₂ a)) ∪ Set.range (fun i : Fin k => (x₁ i, x₂ i))
  have hmul_S : ∀ g ∈ gens, ∀ p ∈ S_norm, g * p ∈ S_norm := by
    rintro g (⟨b, rfl⟩ | ⟨j, rfl⟩) _ ⟨⟨c, a⟩, rfl⟩
    · refine ⟨(c, b * a), (Prod.ext ?_ ?_).symm⟩
      · change ι₁ b * (wordPow x₁ _ * ι₁ a) = wordPow x₁ _ * ι₁ (b * a)
        rw [← mul_assoc, hcent₁ b _, mul_assoc, ← map_mul]
      · change ι₂ b * (wordPow x₂ _ * ι₂ a) = wordPow x₂ _ * ι₂ (b * a)
        rw [← mul_assoc, hcent₂ b _, mul_assoc, ← map_mul]
    · refine ⟨((stepWord n hn lam mu j c).1, (stepWord n hn lam mu j c).2 * a), (Prod.ext ?_ ?_).symm⟩
      · exact mul_wordPow_eq_stepWord ι₁ hcent₁ n hn lam mu x₁ hpow₁ hcomm₁ j c a
      · exact mul_wordPow_eq_stepWord ι₂ hcent₂ n hn lam mu x₂ hpow₂ hcomm₂ j c a
  let Γ := Subgroup.closure gens
  have hΓ_sub : (Γ : Set (F₁ × F₂)) ⊆ S_norm := closure_subset_of_mul_left_closed gens S_norm h1_S hmul_S
  let _ : Fintype F₁ := Fintype.ofFinite F₁
  let _ : Fintype F₂ := Fintype.ofFinite F₂
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype Γ := Fintype.ofFinite Γ
  let _ : Fintype S_norm := Fintype.ofFinite S_norm
  have hcard_Γ_le : Nat.card Γ ≤ (∏ i : Fin k, n i) * Nat.card A := by
    have h1 : Nat.card Γ ≤ Nat.card S_norm :=
      Nat.card_le_card_of_injective (fun g : Γ => (⟨g.1, hΓ_sub g.2⟩ : S_norm))
        (fun x y h => Subtype.ext (congrArg (Subtype.val : S_norm → F₁ × F₂) h))
    have h2 : Nat.card S_norm ≤ Nat.card ((∀ i : Fin k, Fin (n i)) × A) := by
      let surjS (ca : (∀ i : Fin k, Fin (n i)) × A) : S_norm := ⟨normMap ca, ⟨ca, rfl⟩⟩
      have hsurj : Function.Surjective surjS := fun ⟨_, ca, hca⟩ => ⟨ca, Subtype.ext hca⟩
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_surjective surjS hsurj
    have h3 : Nat.card ((∀ i : Fin k, Fin (n i)) × A) = (∏ i : Fin k, n i) * Nat.card A := by
      rw [Nat.card_prod, Nat.card_pi]
      simp
    exact (h1.trans h2).trans_eq h3
  let fstHom : Γ →* F₁ := (MonoidHom.fst F₁ F₂).comp Γ.subtype
  let sndHom : Γ →* F₂ := (MonoidHom.snd F₁ F₂).comp Γ.subtype
  have hfst_surj : Function.Surjective fstHom := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen₁, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨(ι₁ a, ι₂ a), Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨(x₁ i, x₂ i), Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)⟩, rfl⟩
  have hsnd_surj : Function.Surjective sndHom := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen₂, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨(ι₁ a, ι₂ a), Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨(x₁ i, x₂ i), Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)⟩, rfl⟩
  have hfst_bij : Function.Bijective fstHom := (Fintype.bijective_iff_surjective_and_card fstHom).mpr
    ⟨hfst_surj, le_antisymm
      (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard₁]; exact hcard_Γ_le)
      (Fintype.card_le_of_surjective fstHom hfst_surj)⟩
  have hsnd_bij : Function.Bijective sndHom := (Fintype.bijective_iff_surjective_and_card sndHom).mpr
    ⟨hsnd_surj, le_antisymm
      (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard₂]; exact hcard_Γ_le)
      (Fintype.card_le_of_surjective sndHom hsnd_surj)⟩
  exact ⟨(MulEquiv.ofBijective fstHom hfst_bij).symm.trans (MulEquiv.ofBijective sndHom hsnd_bij)⟩

/- ### Part 3B: Maschke Isotypic Classification of Coprime Representations of Fixed `F` -/

structure RepMod {F : Type*} [Group F] (p d : ℕ) (ρ : F →* GLE p d) where
  val : Vec p d

instance {F : Type*} [Group F] (p d : ℕ) (ρ : F →* GLE p d) : AddCommGroup (RepMod p d ρ) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := congrArg RepMod.mk (add_assoc _ _ _)
  zero_add _ := congrArg RepMod.mk (zero_add _)
  add_zero _ := congrArg RepMod.mk (add_zero _)
  add_comm _ _ := congrArg RepMod.mk (add_comm _ _)
  neg_add_cancel _ := congrArg RepMod.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg RepMod.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg RepMod.mk (zero_smul _ _)
  nsmul_succ n a := congrArg RepMod.mk (succ_nsmul a.val n)
  zsmul_zero' _ := congrArg RepMod.mk (zero_smul _ _)
  zsmul_succ' n a := congrArg RepMod.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg RepMod.mk (SubNegMonoid.zsmul_neg' n a.val)

noncomputable def repAlgHom {F : Type*} [Group F] {p d : ℕ} (ρ : F →* GLE p d) :
    MonoidAlgebra (ZMod p) F →ₐ[ZMod p] EnvAlg ρ.range :=
  MonoidAlgebra.lift (ZMod p) (EnvAlg ρ.range) F
    { toFun := fun x => ⟨(ρ x).1, unit_val_mem_envAlg ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp) }

lemma repAlgHom_surjective {F : Type*} [Group F] {p d : ℕ} (ρ : F →* GLE p d) :
    Function.Surjective (repAlgHom ρ) := by
  intro r
  have hle : EnvAlg ρ.range ≤ ((repAlgHom ρ).range).map (EnvAlg ρ.range).val := by
    apply Algebra.adjoin_le
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨⟨(ρ x).1, unit_val_mem_envAlg ⟨x, rfl⟩⟩, ⟨MonoidAlgebra.of (ZMod p) F x, ?_⟩, rfl⟩
    simp [repAlgHom]
  obtain ⟨s, ⟨a, ha⟩, hsr⟩ := hle r.2
  exact ⟨a, ha.trans (Subtype.ext hsr)⟩

noncomputable instance instModuleRepMod {F : Type*} [Group F] (p d : ℕ) (ρ : F →* GLE p d) :
    Module (MonoidAlgebra (ZMod p) F) (RepMod p d ρ) where
  smul a v := ⟨((repAlgHom ρ a).1) v.val⟩
  one_smul v := congrArg RepMod.mk (by rw [map_one]; rfl)
  mul_smul a b v := congrArg RepMod.mk (by rw [map_mul]; rfl)
  smul_zero a := congrArg RepMod.mk (map_zero (repAlgHom ρ a).1)
  smul_add a u v := congrArg RepMod.mk (map_add (repAlgHom ρ a).1 u.val v.val)
  add_smul a b v := congrArg RepMod.mk (by rw [map_add]; rfl)
  zero_smul v := congrArg RepMod.mk (by rw [map_zero]; rfl)

structure PullSimple {R E : Type*} [Ring R] [Ring E] (π : R →+* E) (S : Type*) [AddCommGroup S] [Module E S] where
  val : S

instance {R E : Type*} [Ring R] [Ring E] (π : R →+* E) (S : Type*) [AddCommGroup S] [Module E S] :
    AddCommGroup (PullSimple π S) where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc _ _ _ := congrArg PullSimple.mk (add_assoc _ _ _)
  zero_add _ := congrArg PullSimple.mk (zero_add _)
  add_zero _ := congrArg PullSimple.mk (add_zero _)
  add_comm _ _ := congrArg PullSimple.mk (add_comm _ _)
  neg_add_cancel _ := congrArg PullSimple.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg PullSimple.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg PullSimple.mk (zero_smul _ _)
  nsmul_succ n a := congrArg PullSimple.mk (succ_nsmul a.val n)
  zsmul_zero' _ := congrArg PullSimple.mk (zero_smul _ _)
  zsmul_succ' n a := congrArg PullSimple.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg PullSimple.mk (SubNegMonoid.zsmul_neg' n a.val)

instance {R E : Type*} [Ring R] [Ring E] (π : R →+* E) (S : Type*) [AddCommGroup S] [Module E S] :
    Module R (PullSimple π S) where
  smul r x := ⟨π r • x.val⟩
  one_smul x := congrArg PullSimple.mk (by rw [map_one, one_smul])
  mul_smul r₁ r₂ x := congrArg PullSimple.mk (by
    change π (r₁ * r₂) • x.val = π r₁ • (π r₂ • x.val); rw [map_mul, mul_smul])
  smul_zero r := congrArg PullSimple.mk (smul_zero _)
  smul_add r x y := congrArg PullSimple.mk (smul_add _ x.val y.val)
  add_smul r₁ r₂ x := congrArg PullSimple.mk (by
    change π (r₁ + r₂) • x.val = π r₁ • x.val + π r₂ • x.val; rw [map_add, add_smul])
  zero_smul x := congrArg PullSimple.mk (by rw [map_zero, zero_smul])

lemma isSimpleModule_pullSimple {R E S : Type*} [Ring R] [Ring E] [AddCommGroup S] [Module E S]
    (π : R →+* E) (hsurj : Function.Surjective π) (hS : IsSimpleModule E S) :
    IsSimpleModule R (PullSimple π S) := by
  let _ : IsSimpleModule E S := hS
  have : Nontrivial S := IsSimpleModule.nontrivial E S
  have hnontriv : Nontrivial (PullSimple π S) := by
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
    exact ⟨⟨⟨s₀⟩, ⟨0⟩, fun h => hs₀ (congrArg PullSimple.val h)⟩⟩
  rw [isSimpleModule_iff]
  refine ⟨fun W => ?_⟩
  let W_E : Submodule E S :=
    { carrier := {s : S | (⟨s⟩ : PullSimple π S) ∈ W}
      zero_mem' := W.zero_mem
      add_mem' := fun hx hy => W.add_mem hx hy
      smul_mem' := fun e {s} hs => by
        obtain ⟨r, rfl⟩ := hsurj e
        exact W.smul_mem r hs }
  rcases hS.eq_bot_or_eq_top W_E with hbot | htop
  · left; rw [eq_bot_iff]; intro x hx
    have h0 : x.val ∈ W_E := hx
    rw [hbot, Submodule.mem_bot] at h0
    exact congrArg PullSimple.mk h0
  · right; rw [eq_top_iff]; intro x _
    have h1 : x.val ∈ W_E := htop.symm ▸ Submodule.mem_top
    exact h1

lemma card_isotypicComponents_groupAlg_le {p : ℕ} (hp : p.Prime)
    (F : Type*) [Group F] [Finite F] :
    Nat.card (isotypicComponents (MonoidAlgebra (ZMod p) F) (MonoidAlgebra (ZMod p) F)) ≤
      Nat.card F := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let R := MonoidAlgebra (ZMod p) F
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Finite R := Finite.of_injective (fun r : R => (r.coeff : F → ZMod p))
    (fun a b h => congrArg MonoidAlgebra.ofCoeff (DFunLike.coe_injective h))
  let _ : Module.Finite (ZMod p) R := Module.Finite.of_finite
  let C_set := isotypicComponents R R
  let _ : Finite (Submodule R R) :=
    Finite.of_injective (fun W : Submodule R R => (W : Set R)) SetLike.coe_injective
  let _ : Fintype C_set := Fintype.ofFinite C_set
  have hind := (sSupIndep_iff C_set).mp (sSupIndep_isotypicComponents R R)
  let subZ (c : C_set) : Submodule (ZMod p) R := c.1.restrictScalars (ZMod p)
  have hpos_dim : ∀ c : C_set, 1 ≤ Module.finrank (ZMod p) (subZ c) := by
    intro c
    have hlt := bot_lt_isotypicComponents c.2
    obtain ⟨v, hv_mem, hv_ne⟩ : ∃ v ∈ subZ c, v ≠ (0 : R) := by
      by_contra! hall
      exact hlt.ne' (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot R).mpr (hall x hx))
    let _ : Nontrivial (subZ c) := ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  -- By Finset induction, `T.card ≤ Module.finrank (ZMod p) (T.sup subZ)` for every `T : Finset C_set`!
  have hcard_le_sup : ∀ T : Finset C_set, T.card ≤ Module.finrank (ZMod p) ↥(T.sup subZ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert c T hc ih =>
      rw [Finset.card_insert_of_notMem hc, Finset.sup_insert]
      have hdisj : Disjoint (subZ c) (T.sup subZ) := by
        rw [disjoint_iff]
        ext x
        simp only [Submodule.mem_inf, Submodule.mem_bot]
        refine ⟨fun ⟨hx1, hx2⟩ => ?_, fun h0 => by subst h0; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
        have hle_R : T.sup subZ ≤ (⨆ (d : C_set) (_ : d ≠ c), d.1).restrictScalars (ZMod p) := by
          refine Finset.sup_le fun d hd y hy => ?_
          have hne : d ≠ c := fun h => hc (h ▸ hd)
          exact le_iSup₂ (f := fun (d : C_set) (_ : d ≠ c) => d.1) d hne hy
        have hinf : x ∈ c.1 ⊓ (⨆ (d : C_set) (_ : d ≠ c), d.1) := ⟨hx1, hle_R hx2⟩
        rwa [disjoint_iff.mp (hind c), Submodule.mem_bot] at hinf
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (subZ c) (T.sup subZ)
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hadd
      have hc1 := hpos_dim c
      omega
  have hfin_R : Module.finrank (ZMod p) R = Nat.card F := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis F (ZMod p)), ← Nat.card_eq_fintype_card]
  calc Nat.card C_set = (Finset.univ : Finset C_set).card := by
        rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ Module.finrank (ZMod p) ↥((Finset.univ : Finset C_set).sup subZ) := hcard_le_sup Finset.univ
    _ ≤ Module.finrank (ZMod p) R := Submodule.finrank_le _
    _ = Nat.card F := hfin_R

lemma exists_rep_isotypic_and_conj {p d : ℕ} (hp : p.Prime)
    {F : Type*} [Group F] [Finite F] (hcop : ¬ p ∣ Nat.card F) (t₀ : ℕ) :
    (∀ (ρ : F →* GLE p d) (S : Submodule (EnvAlg ρ.range) (Vec p d)),
      IsSimpleModule (EnvAlg ρ.range) S →
      Nonempty (Vec p d ≃ₗ[EnvAlg ρ.range] (Fin t₀ → S)) →
      ∃ c : isotypicComponents (MonoidAlgebra (ZMod p) F) (MonoidAlgebra (ZMod p) F),
        ∃ I : Ideal (MonoidAlgebra (ZMod p) F),
          IsSimpleModule (MonoidAlgebra (ZMod p) F) I ∧
          c.1 = isotypicComponent (MonoidAlgebra (ZMod p) F) (MonoidAlgebra (ZMod p) F) I ∧
          Nonempty (PullSimple (repAlgHom ρ).toRingHom S ≃ₗ[MonoidAlgebra (ZMod p) F] I)) ∧
    (∀ (ρ₁ ρ₂ : F →* GLE p d)
      (S₁ : Submodule (EnvAlg ρ₁.range) (Vec p d))
      (S₂ : Submodule (EnvAlg ρ₂.range) (Vec p d))
      (_ : Vec p d ≃ₗ[EnvAlg ρ₁.range] (Fin t₀ → S₁))
      (_ : Vec p d ≃ₗ[EnvAlg ρ₂.range] (Fin t₀ → S₂))
      (I₁ I₂ : Ideal (MonoidAlgebra (ZMod p) F)),
      IsSimpleModule (MonoidAlgebra (ZMod p) F) I₁ →
      IsSimpleModule (MonoidAlgebra (ZMod p) F) I₂ →
      isotypicComponent (MonoidAlgebra (ZMod p) F) (MonoidAlgebra (ZMod p) F) I₁ =
        isotypicComponent (MonoidAlgebra (ZMod p) F) (MonoidAlgebra (ZMod p) F) I₂ →
      Nonempty (PullSimple (repAlgHom ρ₁).toRingHom S₁ ≃ₗ[MonoidAlgebra (ZMod p) F] I₁) →
      Nonempty (PullSimple (repAlgHom ρ₂).toRingHom S₂ ≃ₗ[MonoidAlgebra (ZMod p) F] I₂) →
      ∃ u : GLE p d, ρ₂.range = ρ₁.range.map (MulAut.conj u).toMonoidHom) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hnez : NeZero (Nat.card F : ZMod p) :=
    ⟨fun h0 => hcop ((ZMod.natCast_eq_zero_iff (Nat.card F) p).mp h0)⟩
  let R := MonoidAlgebra (ZMod p) F
  let _ : IsSemisimpleRing R := inferInstance
  refine ⟨?_, ?_⟩
  · intro ρ S hS_simp _
    let P_S := PullSimple (repAlgHom ρ).toRingHom S
    have hPS_simp : IsSimpleModule R P_S :=
      isSimpleModule_pullSimple (repAlgHom ρ).toRingHom (repAlgHom_surjective ρ) hS_simp
    let _ : IsSimpleModule R P_S := hPS_simp
    obtain ⟨I, ⟨e_I⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R P_S
    have hI_simp : IsSimpleModule R I := IsSimpleModule.congr e_I.symm
    exact ⟨⟨isotypicComponent R R I, I, hI_simp, rfl⟩, I, hI_simp, rfl, ⟨e_I⟩⟩
  · intro ρ₁ ρ₂ S₁ S₂ e₁ e₂ I₁ I₂ hI₁ hI₂ hc_eq ⟨eI₁⟩ ⟨eI₂⟩
    let _ : IsSimpleModule R I₁ := hI₁
    let _ : IsSimpleModule R I₂ := hI₂
    have hI₂_le : I₂ ≤ isotypicComponent R R I₁ := hc_eq ▸ Submodule.le_isotypicComponent I₂
    obtain ⟨e_I₂₁⟩ := isIsotypicOfType_submodule_iff.mp
      (IsIsotypicOfType.isotypicComponent R R I₁) I₂ hI₂_le
    let e_PS : PullSimple (repAlgHom ρ₁).toRingHom S₁ ≃ₗ[R] PullSimple (repAlgHom ρ₂).toRingHom S₂ :=
      eI₁.trans (e_I₂₁.symm.trans eI₂.symm)
    let liftRep (ρ : F →* GLE p d) (S : Submodule (EnvAlg ρ.range) (Vec p d))
        (e : Vec p d ≃ₗ[EnvAlg ρ.range] (Fin t₀ → S)) :
        RepMod p d ρ ≃ₗ[R] (Fin t₀ → PullSimple (repAlgHom ρ).toRingHom S) :=
      { toFun := fun v i => ⟨e v.val i⟩
        invFun := fun g => ⟨e.symm (fun i => (g i).val)⟩
        left_inv := fun v => congrArg RepMod.mk (e.symm_apply_apply v.val)
        right_inv := fun g => funext fun i => congrArg PullSimple.mk
          (congrFun (e.apply_symm_apply _) i)
        map_add' := fun u v => funext fun i => congrArg PullSimple.mk
          (congrFun (e.map_add u.val v.val) i)
        map_smul' := fun r v => funext fun i => congrArg PullSimple.mk
          (congrFun (e.map_smul (repAlgHom ρ r) v.val) i) }
    let e_rep : RepMod p d ρ₁ ≃ₗ[R] RepMod p d ρ₂ :=
      (liftRep ρ₁ S₁ e₁).trans
        ((LinearEquiv.piCongrRight fun _ => e_PS).trans (liftRep ρ₂ S₂ e₂).symm)
    let e_Z : Vec p d ≃ₗ[ZMod p] Vec p d :=
      { toFun := fun v => (e_rep ⟨v⟩).val
        invFun := fun v => (e_rep.symm ⟨v⟩).val
        left_inv := fun v => congrArg RepMod.val (e_rep.symm_apply_apply ⟨v⟩)
        right_inv := fun v => congrArg RepMod.val (e_rep.apply_symm_apply ⟨v⟩)
        map_add' := fun u v => congrArg RepMod.val (e_rep.map_add ⟨u⟩ ⟨v⟩)
        map_smul' := fun c v => by
          have h1 := congrArg RepMod.val (e_rep.map_smul (algebraMap (ZMod p) R c) ⟨v⟩)
          have hsmul1 : ∀ (ρ : F →* GLE p d) (w : RepMod p d ρ),
              (algebraMap (ZMod p) R c) • w = ⟨c • w.val⟩ := fun ρ w =>
            congrArg RepMod.mk (by
              change ((repAlgHom ρ (algebraMap (ZMod p) R c)).1) w.val = c • w.val
              rw [AlgHom.commutes]; rfl)
          rw [hsmul1 ρ₁ ⟨v⟩, hsmul1 ρ₂ (e_rep ⟨v⟩)] at h1
          exact h1 }
    let u : GLE p d := linearEquivToUnit e_Z
    have hu_conj : ∀ x : F, u * ρ₁ x * u⁻¹ = ρ₂ x := by
      intro x
      apply Units.ext; apply LinearMap.ext; intro w
      let v := e_Z.symm w
      have hw : e_Z v = w := e_Z.apply_symm_apply w
      have hsmul := congrArg RepMod.val (e_rep.map_smul (MonoidAlgebra.of (ZMod p) F x) ⟨v⟩)
      have hact : ∀ (ρ : F →* GLE p d) (z : RepMod p d ρ),
          (MonoidAlgebra.of (ZMod p) F x) • z = ⟨(ρ x).1 z.val⟩ := fun ρ z =>
        congrArg RepMod.mk (by
          change ((repAlgHom ρ (MonoidAlgebra.of (ZMod p) F x)).1) z.val = (ρ x).1 z.val
          simp [repAlgHom])
      rw [hact ρ₁ ⟨v⟩, hact ρ₂ (e_rep ⟨v⟩)] at hsmul
      change e_Z ((ρ₁ x).1 (e_Z.symm w)) = (ρ₂ x).1 w
      change e_Z ((ρ₁ x).1 v) = (ρ₂ x).1 w
      calc e_Z ((ρ₁ x).1 v) = (ρ₂ x).1 (e_Z v) := hsmul
        _ = (ρ₂ x).1 w := by rw [hw]
    refine ⟨u, ?_⟩
    ext y
    simp only [MonoidHom.mem_range, Subgroup.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨ρ₁ x, ⟨x, rfl⟩, hu_conj x⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hu_conj x).symm⟩

/- ### Part 3C: Bound on Valid `F_C` for Fixed `A₀` -/

lemma d_sq_succ_le_pow_two_d : ∀ d : ℕ, 2 ≤ d → d ^ 2 + 1 ≤ 2 ^ (2 * d)
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by decide
  | 3, _ => by decide
  | k + 4, _ => by
    have ih := d_sq_succ_le_pow_two_d (k + 3) (by omega)
    have hp4 : 2 ^ (2 * (k + 4)) = 4 * 2 ^ (2 * (k + 3)) := by
      have h1 : 2 * (k + 4) = 2 + 2 * (k + 3) := by omega
      rw [h1, pow_add]; rfl
    have hstep : (k + 4) ^ 2 + 1 ≤ 4 * ((k + 3) ^ 2 + 1) := by nlinarith
    rw [hp4]; omega

def IsValidFC {p d : ℕ} (hp : p.Prime) (A₀ F : Subgroup (GLE p d)) : Prop :=
  ∃ (M : Subgroup (GLE p d)) (hM_max : IsMaxSolvable M),
    IsIrreducibleSubgroup M ∧ ¬ HasImprimitiveDecomp M ∧
    maxNormAb hp M = A₀ ∧ chooseFC hp M hM_max = F

structure FCInvData {p d : ℕ} [Fact p.Prime] (A₀ F : Subgroup (GLE p d)) (f : ℕ) where
  m₀ : ℕ
  t₀ : ℕ
  S : Submodule (EnvAlg F) (Vec p d)
  hm₀2 : 2 ≤ m₀
  ht₀ : 1 ≤ t₀
  hdim : f * (t₀ * m₀) = d
  hcop : ¬ p ∣ Nat.card F
  hA_le : A₀ ≤ F
  hcent : F ≤ Subgroup.centralizer (A₀ : Set (GLE p d))
  hS_simp : IsSimpleModule (EnvAlg F) S
  he : Nonempty (Vec p d ≃ₗ[EnvAlg F] (Fin t₀ → S))
  k₀ : ℕ
  hk₀ : k₀ < 4 * Nat.log 2 m₀
  n : Fin k₀ → ℕ
  hn : ∀ i, 2 ≤ n i ∧ n i ≤ d ^ 2
  lam : Fin k₀ → A₀
  mu : Fin k₀ → Fin k₀ → A₀
  xlift : Fin k₀ → F
  hgen : Subgroup.closure (Set.range (fun a : A₀ => (⟨a.1, hA_le a.2⟩ : F)) ∪ Set.range xlift) = ⊤
  hcard : Nat.card F = (∏ i : Fin k₀, n i) * Nat.card A₀
  hpow : ∀ i, (xlift i).1 ^ (n i) = (lam i).1
  hcomm : ∀ i j, (xlift i).1 * (xlift j).1 * (xlift i).1⁻¹ * (xlift j).1⁻¹ = (mu i j).1

set_option maxHeartbeats 2000000 in
/-- Bound on choices of `F_C` for fixed `A₀`: at most `p ^ (100 * d ^ 2)`. -/
lemma card_valid_fc_le {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (A₀ : Subgroup (GLE p d)) :
    Nat.card {F : Subgroup (GLE p d) // IsValidFC hp A₀ F} ≤ p ^ (100 * d ^ 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Finite (Subgroup (GLE p d)) :=
    Finite.of_injective (fun H : Subgroup (GLE p d) => (H : Set (GLE p d))) SetLike.coe_injective
  let Dom := {F : Subgroup (GLE p d) // IsValidFC hp A₀ F}
  let _ : Finite Dom := Finite.of_injective Subtype.val Subtype.val_injective
  let DomEq := {F : Subgroup (GLE p d) // IsValidFC hp A₀ F ∧ F = A₀}
  let DomNe := {F : Subgroup (GLE p d) // IsValidFC hp A₀ F ∧ F ≠ A₀}
  let _ : Fintype Dom := Fintype.ofFinite Dom
  let _ : Fintype DomEq := Fintype.ofFinite DomEq
  let _ : Fintype DomNe := Fintype.ofFinite DomNe
  have hEq_le1 : Nat.card DomEq ≤ 1 := by
    have hsub : Subsingleton DomEq := ⟨fun a b => Subtype.ext (a.2.2.trans b.2.2.symm)⟩
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  have hDom_sum : Nat.card Dom ≤ Nat.card DomEq + Nat.card DomNe := by
    let splitDom (x : Dom) : DomEq ⊕ DomNe :=
      if h : x.1 = A₀ then Sum.inl ⟨x.1, x.2, h⟩ else Sum.inr ⟨x.1, x.2, h⟩
    have hval : ∀ x : Dom, Sum.elim Subtype.val Subtype.val (splitDom x) = x.1 := fun x => by
      dsimp only [splitDom]; split_ifs <;> rfl
    have hsplit_inj : Function.Injective splitDom := fun a b h =>
      Subtype.ext ((hval a).symm.trans (by rw [h]; exact hval b))
    have h1 := Fintype.card_le_of_injective splitDom hsplit_inj
    rw [Fintype.card_sum] at h1
    repeat rw [Nat.card_eq_fintype_card]
    omega
  by_cases hNe : Nonempty DomNe
  · rcases hNe with ⟨⟨F_wit, ⟨M_wit, hMw_max, hMw_irr, hNotImp_w, hAw_eq, hFw_eq⟩, hFw_ne⟩⟩
    let w₀ : DomNe := ⟨F_wit, ⟨M_wit, hMw_max, hMw_irr, hNotImp_w, hAw_eq, hFw_eq⟩, hFw_ne⟩
    let f := Module.finrank (ZMod p) (EnvAlg A₀)
    have hA₀_comm : IsMulCommutative A₀ := by
      rw [← hAw_eq]; exact (maxNormAb_spec hp M_wit).1.2.1
    let _ : CommGroup A₀ := { (inferInstance : Group A₀) with mul_comm := hA₀_comm.is_comm.comm }
    let _ : Finite (EnvAlg A₀) := Finite.of_injective Subtype.val Subtype.val_injective
    have hA₀_card : Nat.card A₀ ≤ p ^ f := by
      dsimp only [f]
      let A_w := maxNormAb hp M_wit
      have heq_f : Module.finrank (ZMod p) (EnvAlg A₀) = Module.finrank (ZMod p) (EnvAlg A_w) := by
        rw [← hAw_eq]
      have heq_c : Nat.card A₀ = Nat.card A_w := by rw [← hAw_eq]
      rw [heq_f, heq_c]
      have h1 : A_w = (envAlgUnitsToGLE A_w).range := maxNormAb_eq_envAlgUnits hp hd M_wit hMw_max
      let _ : Finite (EnvAlg A_w) := Finite.of_injective Subtype.val Subtype.val_injective
      have hinj : Function.Injective (fun x : (envAlgUnitsToGLE A_w).range =>
          (Units.val (Classical.choose x.2) : EnvAlg A_w)) := fun x y h => by
        have hu : Classical.choose x.2 = Classical.choose y.2 := Units.val_injective h
        apply Subtype.ext
        rw [← Classical.choose_spec x.2, ← Classical.choose_spec y.2, hu]
      calc Nat.card A_w = Nat.card (envAlgUnitsToGLE A_w).range := by rw [← h1]
        _ ≤ Nat.card (EnvAlg A_w) := Nat.card_le_card_of_injective _ hinj
        _ = p ^ Module.finrank (ZMod p) (EnvAlg A_w) := card_envAlg_eq_pow hp A_w
    -- Extract canonical invariants `(m₀, t₀, k₀, n, lam, mu)` for every `x : DomNe`!
    have hex_inv : ∀ x : DomNe, Nonempty (FCInvData A₀ x.1 f) := by
      intro x
      obtain ⟨⟨M, hMm, hMi, hNi, hAm, hFm⟩, hF_ne_A⟩ := x.2
      obtain ⟨hA_le_FC, hFC_le_CM, hFC_nil, hFC_norm, _, _, hZFC_eq_A⟩ := chooseFC_spec hp M hMm
      have hFC_comm := fc_commutator_le_maxNormAb hp hd M hMm hMi hNi
        (chooseFC hp M hMm) hA_le_FC hFC_le_CM hFC_nil hFC_norm
      obtain ⟨t₀, m₀, S, ht₀_pos, hm₀_pos, hS_simp, ⟨e_FC⟩, hdim_m, hs_le_m₀⟩ :=
        artin_fc_quotient_bound hp hd M hMm hMi hNi
          (chooseFC hp M hMm) hA_le_FC hFC_le_CM hFC_norm hZFC_eq_A hFC_comm
      have hcop_F : ¬ p ∣ Nat.card x.1 := by
        have h1 := not_dvd_card_of_norm_nilpotent hp hMi hFC_norm hFC_nil
        rwa [hFm] at h1
      have hA₀_le_x : A₀ ≤ x.1 := by
        have h1 := hA_le_FC
        rwa [hAm, hFm] at h1
      have hx_cent : x.1 ≤ Subgroup.centralizer (A₀ : Set (GLE p d)) := by
        have h1 := hFC_le_CM.trans inf_le_right
        rwa [hAm, hFm] at h1
      have hcomm_x : ∀ u ∈ x.1, ∀ v ∈ x.1, u * v * u⁻¹ * v⁻¹ ∈ A₀ := by
        have h1 := hFC_comm
        rwa [hAm, hFm] at h1
      let A_x := A₀.subgroupOf x.1
      have hAx_norm : A_x.Normal := ⟨fun a ha y => by
        change y.1 * a.1 * y.1⁻¹ ∈ A₀
        rw [← hx_cent y.2 a.1 ha, mul_inv_cancel_right]; exact ha⟩
      let _ : A_x.Normal := hAx_norm
      let Q_x := x.1 ⧸ A_x
      have hQx_comm : ∀ q₁ q₂ : Q_x, q₁ * q₂ = q₂ * q₁ := by
        intro q₁ q₂
        refine QuotientGroup.induction_on q₁ (fun u => QuotientGroup.induction_on q₂ (fun v => ?_))
        change QuotientGroup.mk (u * v) = QuotientGroup.mk (v * u)
        rw [QuotientGroup.eq]
        change (u.1 * v.1)⁻¹ * (v.1 * u.1) ∈ A₀
        have hc := A₀.inv_mem (hcomm_x u.1⁻¹ (x.1.inv_mem u.2) v.1⁻¹ (x.1.inv_mem v.2))
        have heq : (u.1⁻¹ * v.1⁻¹ * (u.1⁻¹)⁻¹ * (v.1⁻¹)⁻¹)⁻¹ = (u.1 * v.1)⁻¹ * (v.1 * u.1) := by
          group
        rwa [heq] at hc
      let _ : CommGroup Q_x := { (inferInstance : Group Q_x) with mul_comm := hQx_comm }
      have hs_eq : Nat.card Q_x =
          Nat.card ((chooseFC hp M hMm) ⧸ (maxNormAb hp M).subgroupOf (chooseFC hp M hMm)) :=
        card_quot_subgroupOf_congr hAm.symm hFm.symm
      have hs_le : Nat.card Q_x ≤ m₀ ^ 2 := hs_eq.trans_le hs_le_m₀
      have hcard_x_mul : Nat.card x.1 = Nat.card Q_x * Nat.card A₀ := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup A_x
        have heqA : Nat.card A_x = Nat.card A₀ := Nat.card_congr
          { toFun := fun a => ⟨a.1.1, a.2⟩, invFun := fun a => ⟨⟨a.1, hA₀_le_x a.2⟩, a.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rwa [heqA] at h1
      have hs_ge2 : 2 ≤ Nat.card Q_x := by
        by_contra hs_lt2
        have hpos_Q : 1 ≤ Nat.card Q_x := Nat.card_pos
        have hs1 : Nat.card Q_x = 1 := by omega
        rw [hs1, one_mul] at hcard_x_mul
        let inc (a : A₀) : x.1 := ⟨a.1, hA₀_le_x a.2⟩
        have hinj : Function.Injective inc := fun a b h =>
          Subtype.ext (congrArg (Subtype.val : x.1 → GLE p d) h)
        let _ : Fintype A₀ := Fintype.ofFinite _
        let _ : Fintype x.1 := Fintype.ofFinite _
        have hbij : Function.Bijective inc := (Fintype.bijective_iff_injective_and_card inc).mpr
          ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_x_mul]⟩
        apply hF_ne_A
        apply le_antisymm _ hA₀_le_x
        intro y hy; obtain ⟨a, ha⟩ := hbij.2 ⟨y, hy⟩
        have hay : a.1 = y := congrArg Subtype.val ha; rw [← hay]; exact a.2
      have hm₀2 : 2 ≤ m₀ := by nlinarith
      have hdim_f : f * (t₀ * m₀) = d := by
        dsimp only [f]; rw [hAm] at hdim_m; exact hdim_m
      have hm₀_le_d : m₀ ≤ d := by
        have hf_pos : 1 ≤ f := by
          by_contra hf0; have h0 : f = 0 := by omega
          rw [h0, zero_mul] at hdim_f; omega
        nlinarith [Nat.mul_pos hf_pos ht₀_pos]
      obtain ⟨ι, hfin_ι, n_raw, hn_gt1, ⟨eQ⟩⟩ :=
        CommGroup.equiv_prod_multiplicative_zmod_of_finite Q_x
      let _ : Fintype ι := hfin_ι
      let k₀ := Fintype.card ι
      let e_idx : Fin k₀ ≃ ι := (Fintype.equivFin ι).symm
      let n (i : Fin k₀) : ℕ := n_raw (e_idx i)
      have hprod_n : ∏ i : Fin k₀, n i = Nat.card Q_x := by
        calc ∏ i : Fin k₀, n i = ∏ j : ι, n_raw j :=
              Fintype.prod_equiv e_idx (fun i => n i) n_raw (fun _ => rfl)
          _ = ∏ j : ι, Nat.card (Multiplicative (ZMod (n_raw j))) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              have hpos : 0 < n_raw j := by have := hn_gt1 j; omega
              have : NeZero (n_raw j) := ⟨hpos.ne'⟩
              rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
          _ = Nat.card (∀ j : ι, Multiplicative (ZMod (n_raw j))) := Nat.card_pi.symm
          _ = Nat.card Q_x := Nat.card_congr eQ.symm.toEquiv
      have hk₀_lt : k₀ < 4 * Nat.log 2 m₀ := by
        let L := Nat.log 2 m₀
        have hL_pos : 1 ≤ L := Nat.log_pos (by decide) hm₀2
        have hm₀_lt : m₀ < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) m₀
        have h2k : 2 ^ k₀ ≤ ∏ i : Fin k₀, n i := by
          calc 2 ^ k₀ = ∏ _i : Fin k₀, 2 := by simp
            _ ≤ ∏ i : Fin k₀, n i := Finset.prod_le_prod' fun i _ => hn_gt1 (e_idx i)
        have hlt_pow : 2 ^ k₀ < 2 ^ (4 * L) := by
          calc 2 ^ k₀ ≤ Nat.card Q_x := h2k.trans_eq hprod_n
            _ ≤ m₀ ^ 2 := hs_le
            _ < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hm₀_lt (by decide)
            _ = 2 ^ (2 * L + 2) := by rw [← pow_mul]; congr 1; omega
            _ ≤ 2 ^ (4 * L) := Nat.pow_le_pow_right (by decide) (by omega)
        exact (Nat.pow_lt_pow_iff_right (by decide)).mp hlt_pow
      have hn_bounds : ∀ i : Fin k₀, 2 ≤ n i ∧ n i ≤ d ^ 2 := by
        intro i
        refine ⟨hn_gt1 (e_idx i), ?_⟩
        have hdvd : n i ∣ ∏ j : Fin k₀, n j := Finset.dvd_prod_of_mem n (Finset.mem_univ i)
        rw [hprod_n] at hdvd
        exact (Nat.le_of_dvd (by omega) hdvd).trans (hs_le.trans (Nat.pow_le_pow_left hm₀_le_d 2))
      let q_gen (i : Fin k₀) : Q_x :=
        eQ.symm (Pi.mulSingle (e_idx i) (Multiplicative.ofAdd (1 : ZMod (n i))))
      let x_lift (i : Fin k₀) : x.1 := Quotient.out (q_gen i)
      have hx_pow_A : ∀ i : Fin k₀, (x_lift i).1 ^ (n i) ∈ A₀ := by
        intro i
        change x_lift i ^ (n i) ∈ A_x
        rw [← QuotientGroup.eq_one_iff]
        change (QuotientGroup.mk' A_x) (x_lift i ^ (n i)) = 1
        rw [map_pow]
        have hout : QuotientGroup.mk' A_x (x_lift i) = q_gen i := Quotient.out_eq (q_gen i)
        rw [hout]
        dsimp only [q_gen]
        rw [← map_pow, ← Pi.mulSingle_pow]
        have h0 : (Multiplicative.ofAdd (1 : ZMod (n i))) ^ (n i) = 1 := by
          change Multiplicative.ofAdd ((n i) • (1 : ZMod (n i))) = 1; simp
        rw [h0, Pi.mulSingle_one, map_one]
      let lam (i : Fin k₀) : A₀ := ⟨(x_lift i).1 ^ (n i), hx_pow_A i⟩
      let mu (i j : Fin k₀) : A₀ :=
        ⟨(x_lift i).1 * (x_lift j).1 * (x_lift i).1⁻¹ * (x_lift j).1⁻¹,
         hcomm_x (x_lift i).1 (x_lift i).2 (x_lift j).1 (x_lift j).2⟩
      have hgen_x : Subgroup.closure (Set.range (fun a : A₀ => (⟨a.1, hA₀_le_x a.2⟩ : x.1)) ∪
          Set.range x_lift) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        let H_cl := Subgroup.closure (Set.range (fun a : A₀ => (⟨a.1, hA₀_le_x a.2⟩ : x.1)) ∪
          Set.range x_lift)
        let f_y := eQ (QuotientGroup.mk' A_x y)
        have hf_prod : f_y = ∏ j : ι, Pi.mulSingle j (f_y j) := by
          funext j₀; rw [Finset.prod_apply]
          have hterm : ∀ j : ι,
              Pi.mulSingle (M := fun r => Multiplicative (ZMod (n_raw r))) j (f_y j) j₀ =
                if j = j₀ then f_y j₀ else 1 := fun j => by
            by_cases hj : j₀ = j
            · subst hj; rw [Pi.mulSingle_eq_same, if_pos rfl]
            · rw [Pi.mulSingle_eq_of_ne hj, if_neg (Ne.symm hj)]
          simp_rw [hterm]
          simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]
        have hq_mem : QuotientGroup.mk' A_x y ∈ H_cl.map (QuotientGroup.mk' A_x) := by
          have hy_eq : QuotientGroup.mk' A_x y = eQ.symm f_y := (eQ.symm_apply_apply _).symm
          rw [hy_eq, hf_prod, map_prod]
          apply Subgroup.prod_mem
          intro j _
          let i := e_idx.symm j
          have hij : e_idx i = j := e_idx.apply_symm_apply j
          rw [← hij]
          have hpos : 0 < n i := by have := (hn_bounds i).1; omega
          have : NeZero (n i) := ⟨hpos.ne'⟩
          let m_val : ℕ := (Multiplicative.toAdd (f_y (e_idx i))).val
          have hfy_pow : f_y (e_idx i) = (Multiplicative.ofAdd (1 : ZMod (n i))) ^ m_val := by
            change f_y (e_idx i) = Multiplicative.ofAdd (m_val • (1 : ZMod (n i)))
            simp [m_val]
          rw [hfy_pow, Pi.mulSingle_pow, map_pow]
          apply Subgroup.pow_mem
          refine ⟨x_lift i, Subgroup.subset_closure (Or.inr ⟨i, rfl⟩), ?_⟩
          exact Quotient.out_eq (q_gen i)
        obtain ⟨z, hzH, hzy⟩ := hq_mem
        have hdiff : z⁻¹ * y ∈ A_x := QuotientGroup.eq.mp hzy
        have hy_prod : y = z * ⟨(z⁻¹ * y).1, hA₀_le_x hdiff⟩ := by
          apply Subtype.ext; change y.1 = z.1 * (z.1⁻¹ * y.1); group
        rw [hy_prod]
        exact H_cl.mul_mem hzH (Subgroup.subset_closure (Or.inl ⟨⟨(z⁻¹ * y).1, hdiff⟩, rfl⟩))
      -- Transport `S` and `e_FC` along `hFm : chooseFC hp M hMm = x.1`!
      have htrans : ∀ (F₁ F₂ : Subgroup (GLE p d)), F₁ = F₂ →
          (∃ S₁ : Submodule (EnvAlg F₁) (Vec p d),
            IsSimpleModule (EnvAlg F₁) S₁ ∧ Nonempty (Vec p d ≃ₗ[EnvAlg F₁] (Fin t₀ → S₁))) →
          (∃ S₂ : Submodule (EnvAlg F₂) (Vec p d),
            IsSimpleModule (EnvAlg F₂) S₂ ∧ Nonempty (Vec p d ≃ₗ[EnvAlg F₂] (Fin t₀ → S₂))) := by
        rintro F₁ _ rfl h; exact h
      obtain ⟨S_x, hSx_simp, ⟨e_x⟩⟩ := htrans (chooseFC hp M hMm) x.1 hFm ⟨S, hS_simp, ⟨e_FC⟩⟩
      exact ⟨⟨m₀, t₀, S_x, hm₀2, ht₀_pos, hdim_f, hcop_F, hA₀_le_x, hx_cent, hSx_simp, ⟨e_x⟩,
        k₀, hk₀_lt, n, hn_bounds, lam, mu, x_lift, hgen_x,
        hcard_x_mul.trans (by rw [hprod_n]), fun _ => rfl, fun _ _ => rfl⟩⟩
    let inv (x : DomNe) : FCInvData A₀ x.1 f := (hex_inv x).some
    -- Observe `1 ≤ f` and `2 ≤ d` since `DomNe` is nonempty (`2 ≤ (inv w₀).m₀ ≤ d`)!
    have hf_pos : 1 ≤ f := by
      by_contra hf0; have h0 : f = 0 := by omega
      let tm : ℕ := (inv w₀).t₀ * (inv w₀).m₀
      have h1 : f * tm = d := (inv w₀).hdim
      rw [h0, zero_mul] at h1; omega
    have hd2 : 2 ≤ d := by
      have hfm2 : 2 ≤ f * (inv w₀).m₀ := by have := (inv w₀).hm₀2; nlinarith [hf_pos]
      have hmul : (inv w₀).t₀ * (f * (inv w₀).m₀) = d := by
        have := (inv w₀).hdim
        linarith [show f * ((inv w₀).t₀ * (inv w₀).m₀) = (inv w₀).t₀ * (f * (inv w₀).m₀) by ring]
      have := (inv w₀).ht₀; nlinarith
    -- Define the parameter space `Param` for `(m₀, t₀, k₀, n, lam, mu)`!
    let M0Set := {m₀ : ℕ // 2 ≤ m₀ ∧ f * m₀ ≤ d}
    have hM0_lt : ∀ m : M0Set, m.1 < d + 1 := fun m =>
      Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left m.1 hf_pos).trans m.2.2)
    let _ : Finite M0Set := Finite.of_injective
      (fun m : M0Set => (⟨m.1, hM0_lt m⟩ : Fin (d + 1)))
      (fun a b h => Subtype.ext (congrArg Fin.val h))
    let Key (m : M0Set) :=
      Fin (d + 1) × Σ k : Fin (4 * Nat.log 2 m.1),
        (Fin k.val → Fin (d ^ 2 + 1)) × (Fin k.val → A₀) × (Fin k.val → Fin k.val → A₀)
    let _ : ∀ m : M0Set, Finite (Key m) := fun _ => by dsimp only [Key]; infer_instance
    let FullKey := Σ m : M0Set, Key m
    let _ : Finite FullKey := Finite.instSigma
    have hfm_le_d : ∀ x : DomNe, f * (inv x).m₀ ≤ d := fun x => by
      have hmul : (f * (inv x).m₀) * (inv x).t₀ = d := by
        have := (inv x).hdim
        linarith [show f * ((inv x).t₀ * (inv x).m₀) = (f * (inv x).m₀) * (inv x).t₀ by ring]
      exact (Nat.le_mul_of_pos_right _ (inv x).ht₀).trans_eq hmul
    have ht_lt_d1 : ∀ x : DomNe, (inv x).t₀ < d + 1 := fun x => by
      have hfm_pos : 0 < f * (inv x).m₀ := Nat.mul_pos hf_pos (by have := (inv x).hm₀2; omega)
      have hmul : (f * (inv x).m₀) * (inv x).t₀ = d := by
        have := (inv x).hdim
        linarith [show f * ((inv x).t₀ * (inv x).m₀) = (f * (inv x).m₀) * (inv x).t₀ by ring]
      exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ hfm_pos).trans_eq hmul)
    have hn_lt_d2 : ∀ (x : DomNe) (i : Fin (inv x).k₀), (inv x).n i < d ^ 2 + 1 :=
      fun x i => Nat.lt_succ_of_le ((inv x).hn i).2
    let keyOf (x : DomNe) : FullKey :=
      ⟨⟨(inv x).m₀, (inv x).hm₀2, hfm_le_d x⟩,
       ⟨(inv x).t₀, ht_lt_d1 x⟩,
       ⟨(inv x).k₀, (inv x).hk₀⟩,
       (fun i => ⟨(inv x).n i, hn_lt_d2 x i⟩, (inv x).lam, (inv x).mu)⟩
    -- Bound each fiber `{x : DomNe // keyOf x = K}` by `p ^ (2 * d ^ 2)`!
    have hfib_K : ∀ K : FullKey,
        Nat.card {x : DomNe // keyOf x = K} ≤ p ^ (2 * d ^ 2) := by
      intro K
      let FibK := {x : DomNe // keyOf x = K}
      let _ : Finite FibK := Finite.of_injective Subtype.val Subtype.val_injective
      by_cases hFib : Nonempty FibK
      · obtain ⟨x_ref⟩ := hFib
        let F_ref := x_ref.1.1
        have hcop_ref : ¬ p ∣ Nat.card F_ref := (inv x_ref.1).hcop
        have hex_iso : ∀ x : FibK, Nonempty (F_ref ≃* x.1.1) := by
          intro x
          have h1 : keyOf x_ref.1 = keyOf x.1 := x_ref.2.trans x.2.symm
          have hk_eq : (inv x_ref.1).k₀ = (inv x.1).k₀ :=
            congrArg (fun z : FullKey => z.2.2.1.val) h1
          let e_k : Fin (inv x_ref.1).k₀ ≃ Fin (inv x.1).k₀ := finCongr hk_eq
          have hn_eq : ∀ i : Fin (inv x_ref.1).k₀, (inv x_ref.1).n i = (inv x.1).n (e_k i) := by
            intro i
            let projN (z : FullKey) (j : ℕ) : ℕ :=
              if hj : j < z.2.2.1.val then (z.2.2.2.1 ⟨j, hj⟩).val else 0
            have hp := congrFun (congrArg projN h1) i.val
            have hi2 : i.val < (inv x.1).k₀ := hk_eq ▸ i.isLt
            dsimp only [projN, keyOf] at hp
            rw [dif_pos i.isLt, dif_pos hi2] at hp
            exact hp
          have hlam_eq : ∀ i : Fin (inv x_ref.1).k₀, (inv x_ref.1).lam i = (inv x.1).lam (e_k i) := by
            intro i
            let projL (z : FullKey) (j : ℕ) : A₀ :=
              if hj : j < z.2.2.1.val then z.2.2.2.2.1 ⟨j, hj⟩ else 1
            have hp := congrFun (congrArg projL h1) i.val
            have hi2 : i.val < (inv x.1).k₀ := hk_eq ▸ i.isLt
            dsimp only [projL, keyOf] at hp
            rw [dif_pos i.isLt, dif_pos hi2] at hp
            exact hp
          have hmu_eq : ∀ i j : Fin (inv x_ref.1).k₀,
              (inv x_ref.1).mu i j = (inv x.1).mu (e_k i) (e_k j) := by
            intro i j
            let projM (z : FullKey) (j₁ j₂ : ℕ) : A₀ :=
              if h₁ : j₁ < z.2.2.1.val then
                if h₂ : j₂ < z.2.2.1.val then z.2.2.2.2.2 ⟨j₁, h₁⟩ ⟨j₂, h₂⟩ else 1
              else 1
            have hp := congrFun (congrFun (congrArg projM h1) i.val) j.val
            have hi2 : i.val < (inv x.1).k₀ := hk_eq ▸ i.isLt
            have hj2 : j.val < (inv x.1).k₀ := hk_eq ▸ j.isLt
            dsimp only [projM, keyOf] at hp
            rw [dif_pos i.isLt, dif_pos j.isLt, dif_pos hi2, dif_pos hj2] at hp
            exact hp
          let ι₁ : A₀ →* F_ref :=
            { toFun := fun a => ⟨a.1, (inv x_ref.1).hA_le a.2⟩
              map_one' := rfl, map_mul' := fun _ _ => rfl }
          let ι₂ : A₀ →* x.1.1 :=
            { toFun := fun a => ⟨a.1, (inv x.1).hA_le a.2⟩
              map_one' := rfl, map_mul' := fun _ _ => rfl }
          have hcent₁ : ∀ a : A₀, ∀ u : F_ref, ι₁ a * u = u * ι₁ a :=
            fun a u => Subtype.ext ((inv x_ref.1).hcent u.2 a.1 a.2)
          have hcent₂ : ∀ a : A₀, ∀ v : x.1.1, ι₂ a * v = v * ι₂ a :=
            fun a v => Subtype.ext ((inv x.1).hcent v.2 a.1 a.2)
          let x₂_cast (i : Fin (inv x_ref.1).k₀) : x.1.1 := (inv x.1).xlift (e_k i)
          have hgen₂_cast : Subgroup.closure (Set.range ι₂ ∪ Set.range x₂_cast) = ⊤ := by
            rw [← (inv x.1).hgen]
            congr 1; congr 1
            ext v; simp only [Set.mem_range, x₂_cast]
            exact ⟨fun ⟨i, hi⟩ => ⟨e_k i, hi⟩, fun ⟨j, hj⟩ => ⟨e_k.symm j, by simpa using hj⟩⟩
          have hprod_eq : (∏ i : Fin (inv x_ref.1).k₀, (inv x_ref.1).n i) =
              ∏ j : Fin (inv x.1).k₀, (inv x.1).n j :=
            Fintype.prod_equiv e_k (inv x_ref.1).n (inv x.1).n hn_eq
          exact central_ext_iso_of_same_data ι₁ ι₂ hcent₁ hcent₂
            (inv x_ref.1).n (fun i => by have := ((inv x_ref.1).hn i).1; omega)
            (inv x_ref.1).lam (inv x_ref.1).mu (inv x_ref.1).xlift x₂_cast
            (inv x_ref.1).hgen hgen₂_cast
            (inv x_ref.1).hcard (((inv x.1).hcard).trans (by rw [← hprod_eq]))
            (fun i => Subtype.ext ((inv x_ref.1).hpow i))
            (fun i => Subtype.ext (by
              change ((inv x.1).xlift (e_k i)).1 ^ ((inv x_ref.1).n i) = ((inv x_ref.1).lam i).1
              rw [hn_eq i, hlam_eq i]; exact (inv x.1).hpow (e_k i)))
            (fun i j => Subtype.ext ((inv x_ref.1).hcomm i j))
            (fun i j => Subtype.ext (by
              change (x₂_cast i).1 * (x₂_cast j).1 * (x₂_cast i).1⁻¹ * (x₂_cast j).1⁻¹ =
                ((inv x_ref.1).mu i j).1
              rw [hmu_eq i j]; exact (inv x.1).hcomm (e_k i) (e_k j)))
        let φ_iso (x : FibK) : F_ref ≃* x.1.1 := (hex_iso x).some
        let R_ref := MonoidAlgebra (ZMod p) F_ref
        let t_ref := (inv x_ref.1).t₀
        obtain ⟨hrep_iso, hrep_conj⟩ := exists_rep_isotypic_and_conj (d := d) hp hcop_ref t_ref
        have hex_comp : ∀ x : FibK,
            ∃ (c : isotypicComponents R_ref R_ref),
              ∃ (I : Ideal R_ref) (ρ_x : F_ref →* GLE p d)
                (S_x : Submodule (EnvAlg ρ_x.range) (Vec p d))
                (e_x : Vec p d ≃ₗ[EnvAlg ρ_x.range] (Fin t_ref → S_x)),
                ρ_x.range = x.1.1 ∧
                IsSimpleModule R_ref I ∧ c.1 = isotypicComponent R_ref R_ref I ∧
                Nonempty (PullSimple (repAlgHom ρ_x).toRingHom S_x ≃ₗ[R_ref] I) := by
          intro x
          let ρ_x : F_ref →* GLE p d := x.1.1.subtype.comp (φ_iso x).toMonoidHom
          have hrange : ρ_x.range = x.1.1 := by
            ext g; simp only [ρ_x, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
            exact ⟨fun ⟨r, hr⟩ => hr ▸ ((φ_iso x) r).2,
              fun hg => ⟨(φ_iso x).symm ⟨g, hg⟩, congrArg Subtype.val ((φ_iso x).apply_symm_apply ⟨g, hg⟩)⟩⟩
          have ht_eq : (inv x.1).t₀ = t_ref := by
            have h1 := x.2.trans x_ref.2.symm
            exact congrArg (fun z : FullKey => z.2.1.val) h1
          let e_orig := (inv x.1).he.some
          have hS_orig := (inv x.1).hS_simp
          let S_orig := (inv x.1).S
          have hgen_sub : ∀ H₁ H₂ : Subgroup (GLE p d), H₁ = H₂ →
              ∀ (t₁ t₂ : ℕ), t₁ = t₂ →
              ∀ (S₁ : Submodule (EnvAlg H₁) (Vec p d)), IsSimpleModule (EnvAlg H₁) S₁ →
              (Vec p d ≃ₗ[EnvAlg H₁] (Fin t₁ → S₁)) →
              ∃ (S₂ : Submodule (EnvAlg H₂) (Vec p d))
                (e₂ : Vec p d ≃ₗ[EnvAlg H₂] (Fin t₂ → S₂)),
                IsSimpleModule (EnvAlg H₂) S₂ := by
            rintro H₁ _ rfl t₁ _ rfl S₁ hS₁ e₁
            exact ⟨S₁, e₁, hS₁⟩
          obtain ⟨S_x, e_x, hS_x⟩ := hgen_sub x.1.1 ρ_x.range hrange.symm (inv x.1).t₀ t_ref ht_eq
            S_orig hS_orig e_orig
          obtain ⟨c, I, hI_simp, hc_eq, hPull⟩ := hrep_iso ρ_x S_x hS_x ⟨e_x⟩
          exact ⟨c, I, ρ_x, S_x, e_x, hrange, hI_simp, hc_eq, hPull⟩
        choose c_of hc_spec using hex_comp
        let C_set := isotypicComponents R_ref R_ref
        let _ : Finite R_ref := Finite.of_injective (fun r : R_ref => (r.coeff : F_ref → ZMod p))
          (fun a b h => congrArg MonoidAlgebra.ofCoeff (DFunLike.coe_injective h))
        let _ : Finite (Submodule R_ref R_ref) :=
          Finite.of_injective (fun W : Submodule R_ref R_ref => (W : Set R_ref)) SetLike.coe_injective
        let _ : Fintype C_set := Fintype.ofFinite C_set
        let _ : Fintype FibK := Fintype.ofFinite FibK
        have hsubfib : ∀ c : C_set, Nat.card {x : FibK // c_of x = c} ≤ Nat.card (GLE p d) := by
          intro c
          let SubFib := {x : FibK // c_of x = c}
          let _ : Finite SubFib := Finite.of_injective Subtype.val Subtype.val_injective
          by_cases hSF : Nonempty SubFib
          · obtain ⟨y₀⟩ := hSF
            have hex_u : ∀ y : SubFib, ∃ u : GLE p d,
                y.1.1.1 = y₀.1.1.1.map (MulAut.conj u).toMonoidHom := by
              intro y
              obtain ⟨I₀, ρ₀, S₀, e₀, hr₀, hI₀, hc₀, hP₀⟩ := hc_spec y₀.1
              obtain ⟨I₁, ρ₁, S₁, e₁, hr₁, hI₁, hc₁, hP₁⟩ := hc_spec y.1
              have hc_same : isotypicComponent R_ref R_ref I₀ =
                  isotypicComponent R_ref R_ref I₁ := by
                rw [← hc₀, ← hc₁, y₀.2, y.2]
              obtain ⟨u, hu⟩ := hrep_conj ρ₀ ρ₁ S₀ S₁ e₀ e₁ I₀ I₁ hI₀ hI₁ hc_same hP₀ hP₁
              rw [hr₀, hr₁] at hu
              exact ⟨u, hu⟩
            choose u_of hu_of using hex_u
            have hu_inj : Function.Injective u_of := fun a b h =>
              Subtype.ext (Subtype.ext (Subtype.ext
                ((hu_of a).trans (by rw [h]; exact (hu_of b).symm))))
            exact Nat.card_le_card_of_injective u_of hu_inj
          · rw [not_nonempty_iff] at hSF
            have hc0 : Nat.card SubFib = 0 := (@Nat.card_eq_zero SubFib).mpr (Or.inl hSF)
            rw [hc0]; exact Nat.zero_le _
        have hFib_sigma : Nat.card FibK ≤ Nat.card C_set * Nat.card (GLE p d) := by
          let iso : FibK ≃ Σ c : C_set, {x : FibK // c_of x = c} :=
            { toFun := fun x => ⟨c_of x, x, rfl⟩
              invFun := fun s => s.2.1
              left_inv := fun _ => rfl
              right_inv := fun ⟨_, _, rfl⟩ => rfl }
          let _ : ∀ c : C_set, Finite {x : FibK // c_of x = c} := fun _ =>
            Finite.of_injective Subtype.val Subtype.val_injective
          exact (Nat.card_congr iso).trans_le (card_sigma_le_mul _ hsubfib)
        have hC_card : Nat.card C_set ≤ p ^ (d ^ 2) := by
          calc Nat.card C_set ≤ Nat.card F_ref := card_isotypicComponents_groupAlg_le hp F_ref
            _ ≤ Nat.card (GLE p d) := Nat.le_of_dvd Nat.card_pos F_ref.card_subgroup_dvd_card
            _ ≤ p ^ (d ^ 2) := card_gle_le
        calc Nat.card FibK ≤ Nat.card C_set * Nat.card (GLE p d) := hFib_sigma
          _ ≤ p ^ (d ^ 2) * p ^ (d ^ 2) := Nat.mul_le_mul hC_card card_gle_le
          _ = p ^ (2 * d ^ 2) := by rw [← pow_add, two_mul]
      · rw [not_nonempty_iff] at hFib
        have hc0 : Nat.card FibK = 0 := (@Nat.card_eq_zero FibK).mpr (Or.inl hFib)
        rw [hc0]; exact Nat.zero_le _
    -- Bound `Nat.card FullKey`!
    have hKey_card : ∀ m : M0Set, Nat.card (Key m) ≤ p ^ (32 * d ^ 2) := by
      intro ⟨m₀, hm₀2, hfm₀⟩
      let L := Nat.log 2 m₀
      have hL_pos : 1 ≤ L := Nat.log_pos (by decide) hm₀2
      have h2L_le : 2 ^ L ≤ m₀ := Nat.pow_log_le_self 2 (by omega)
      have hm₀_le_d : m₀ ≤ d := (Nat.le_mul_of_pos_left m₀ hf_pos).trans hfm₀
      have hL_le_d : L ≤ d := L.lt_two_pow_self.le.trans (h2L_le.trans hm₀_le_d)
      have hsub_k : ∀ k : Fin (4 * L),
          Nat.card ((Fin k.val → Fin (d ^ 2 + 1)) × (Fin k.val → A₀) × (Fin k.val → Fin k.val → A₀)) ≤
            p ^ (8 * d ^ 2 + 20 * d ^ 2) := by
        intro k
        rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_fun,
          Nat.card_fin, Nat.card_fin]
        have hk_le_4L : k.val ≤ 4 * L := k.isLt.le
        have hk_le_4d : k.val ≤ 4 * d := hk_le_4L.trans (Nat.mul_le_mul_left 4 hL_le_d)
        have hpart1 : (d ^ 2 + 1) ^ k.val ≤ p ^ (8 * d ^ 2) := by
          calc (d ^ 2 + 1) ^ k.val
              ≤ (2 ^ (2 * d)) ^ k.val := Nat.pow_le_pow_left (d_sq_succ_le_pow_two_d d hd2) _
            _ ≤ (2 ^ (2 * d)) ^ (4 * d) := Nat.pow_le_pow_right (by positivity) hk_le_4d
            _ = 2 ^ (8 * d ^ 2) := by rw [← pow_mul]; congr 1; ring
            _ ≤ p ^ (8 * d ^ 2) := Nat.pow_le_pow_left hp.two_le _
        have hpart2 : (Nat.card A₀) ^ k.val * ((Nat.card A₀) ^ k.val) ^ k.val ≤ p ^ (20 * d ^ 2) := by
          have hf2L_le_d : f * 2 ^ L ≤ d :=
            (Nat.mul_le_mul_left f h2L_le).trans hfm₀
          have hexp_A : f * (k.val + k.val ^ 2) ≤ 20 * d ^ 2 := by
            have hk_le_4L2 : k.val ≤ 4 * L ^ 2 :=
              hk_le_4L.trans (by rw [sq, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ hL_pos)
            have hk2_le : k.val ^ 2 ≤ 16 * L ^ 2 :=
              (Nat.pow_le_pow_left hk_le_4L 2).trans_eq (by ring)
            have hk2 : k.val + k.val ^ 2 ≤ 20 * L ^ 2 :=
              (Nat.add_le_add hk_le_4L2 hk2_le).trans_eq (by ring)
            have hL2_pow : L ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left L.lt_two_pow_self.le 2
            have hf_le_f2 : f ≤ f ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left f hf_pos
            have h2 : f * L ^ 2 ≤ d ^ 2 :=
              (Nat.mul_le_mul hf_le_f2 hL2_pow).trans
                ((by ring : f ^ 2 * (2 ^ L) ^ 2 = (f * 2 ^ L) ^ 2).trans_le
                  (Nat.pow_le_pow_left hf2L_le_d 2))
            calc f * (k.val + k.val ^ 2) ≤ f * (20 * L ^ 2) := Nat.mul_le_mul_left f hk2
              _ = 20 * (f * L ^ 2) := by ring
              _ ≤ 20 * d ^ 2 := Nat.mul_le_mul_left 20 h2
          calc (Nat.card A₀) ^ k.val * ((Nat.card A₀) ^ k.val) ^ k.val
              = (Nat.card A₀) ^ (k.val + k.val ^ 2) := by rw [← pow_mul, ← sq, ← pow_add]
            _ ≤ (p ^ f) ^ (k.val + k.val ^ 2) := Nat.pow_le_pow_left hA₀_card _
            _ = p ^ (f * (k.val + k.val ^ 2)) := (pow_mul p f _).symm
            _ ≤ p ^ (20 * d ^ 2) := Nat.pow_le_pow_right hp.pos hexp_A
        calc (d ^ 2 + 1) ^ k.val * ((Nat.card A₀) ^ k.val * ((Nat.card A₀) ^ k.val) ^ k.val)
            ≤ p ^ (8 * d ^ 2) * p ^ (20 * d ^ 2) := Nat.mul_le_mul hpart1 hpart2
          _ = p ^ (8 * d ^ 2 + 20 * d ^ 2) := (pow_add p _ _).symm
      dsimp only [Key]
      rw [Nat.card_prod, Nat.card_fin]
      have hsig_k : Nat.card (Σ k : Fin (4 * L),
          (Fin k.val → Fin (d ^ 2 + 1)) × (Fin k.val → A₀) × (Fin k.val → Fin k.val → A₀)) ≤
          (4 * L) * p ^ (28 * d ^ 2) := by
        calc Nat.card _ ≤ Nat.card (Fin (4 * L)) * p ^ (8 * d ^ 2 + 20 * d ^ 2) :=
              card_sigma_le_mul _ hsub_k
          _ = (4 * L) * p ^ (28 * d ^ 2) := by rw [Nat.card_fin]; congr 2; ring
      have hd1_4L : (d + 1) * (4 * L) ≤ p ^ (4 * d ^ 2) := by
        have h1 : (d + 1) * (4 * L) ≤ (2 ^ d) * (2 ^ (3 * d)) :=
          Nat.mul_le_mul (Nat.succ_le_of_lt d.lt_two_pow_self) (by
            calc 4 * L ≤ 4 * d := Nat.mul_le_mul_left 4 hL_le_d
              _ = 2 ^ 2 * d := rfl
              _ ≤ 2 ^ 2 * 2 ^ d := Nat.mul_le_mul_left _ d.lt_two_pow_self.le
              _ = 2 ^ (2 + d) := (pow_add 2 2 d).symm
              _ ≤ 2 ^ (3 * d) := Nat.pow_le_pow_right (by decide) (by omega))
        calc (d + 1) * (4 * L) ≤ 2 ^ d * 2 ^ (3 * d) := h1
          _ = 2 ^ (4 * d) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (4 * d ^ 2) := Nat.pow_le_pow_right (by decide)
              (Nat.mul_le_mul_left 4 (by rw [sq]; exact Nat.le_mul_of_pos_left d hd))
          _ ≤ p ^ (4 * d ^ 2) := Nat.pow_le_pow_left hp.two_le _
      calc (d + 1) * Nat.card _
          ≤ (d + 1) * ((4 * L) * p ^ (28 * d ^ 2)) := Nat.mul_le_mul_left _ hsig_k
        _ = ((d + 1) * (4 * L)) * p ^ (28 * d ^ 2) := (mul_assoc _ _ _).symm
        _ ≤ p ^ (4 * d ^ 2) * p ^ (28 * d ^ 2) := Nat.mul_le_mul_right _ hd1_4L
        _ = p ^ (32 * d ^ 2) := by rw [← pow_add]; congr 1; ring
    have hM0_card : Nat.card M0Set ≤ p ^ (d ^ 2) := by
      have hinj : Function.Injective (fun m : M0Set => (⟨m.1, hM0_lt m⟩ : Fin (d + 1))) :=
        fun a b h => Subtype.ext (congrArg Fin.val h)
      have hd1_le_d2 : d + 1 ≤ d ^ 2 := by
        rw [sq]
        calc d + 1 ≤ d + d := Nat.add_le_add_left (by omega) d
          _ = 2 * d := (two_mul d).symm
          _ ≤ d * d := Nat.mul_le_mul_right d hd2
      calc Nat.card M0Set ≤ Nat.card (Fin (d + 1)) := Nat.card_le_card_of_injective _ hinj
        _ = d + 1 := Nat.card_fin (d + 1)
        _ ≤ 2 ^ (d ^ 2) := hd1_le_d2.trans (d ^ 2).lt_two_pow_self.le
        _ ≤ p ^ (d ^ 2) := Nat.pow_le_pow_left hp.two_le _
    have hFullKey_card : Nat.card FullKey ≤ p ^ (33 * d ^ 2) := by
      calc Nat.card FullKey ≤ Nat.card M0Set * p ^ (32 * d ^ 2) := card_sigma_le_mul _ hKey_card
        _ ≤ p ^ (d ^ 2) * p ^ (32 * d ^ 2) := Nat.mul_le_mul_right _ hM0_card
        _ = p ^ (33 * d ^ 2) := by rw [← pow_add]; congr 1; ring
    have hDomNe_card : Nat.card DomNe ≤ p ^ (35 * d ^ 2) := by
      let _ : ∀ K : FullKey, Finite {x : DomNe // keyOf x = K} := fun _ =>
        Finite.of_injective Subtype.val Subtype.val_injective
      calc Nat.card DomNe
          = Nat.card (Σ K : FullKey, {x : DomNe // keyOf x = K}) :=
            Nat.card_congr (Equiv.sigmaFiberEquiv keyOf).symm
        _ ≤ Nat.card FullKey * p ^ (2 * d ^ 2) := card_sigma_le_mul _ hfib_K
        _ ≤ p ^ (33 * d ^ 2) * p ^ (2 * d ^ 2) := Nat.mul_le_mul_right _ hFullKey_card
        _ = p ^ (35 * d ^ 2) := by rw [← pow_add]; congr 1; ring
    have hpow_strict : p ^ (35 * d ^ 2) + 1 ≤ p ^ (100 * d ^ 2) := by
      have hd2_pos : 0 < d ^ 2 := Nat.pow_pos hd
      have hlt : 35 * d ^ 2 < 100 * d ^ 2 := by omega
      have hpow_lt : p ^ (35 * d ^ 2) < p ^ (100 * d ^ 2) :=
        (Nat.pow_lt_pow_iff_right hp.one_lt).mpr hlt
      omega
    change Nat.card Dom ≤ p ^ (100 * d ^ 2)
    omega
  · rw [not_nonempty_iff] at hNe
    have hc0 : Nat.card DomNe = 0 := (@Nat.card_eq_zero DomNe).mpr (Or.inl hNe)
    have hle1 : Nat.card Dom ≤ 1 := by omega
    exact hle1.trans (Nat.one_le_pow _ _ hp.pos)

/- ### Part 4: Homogeneous Subgroup Count Bound -/

theorem homogeneous_count_bound {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) :
    Nat.card {M : Subgroup (GLE p d) //
      IsMaxSolvable M ∧ IsIrreducibleSubgroup M ∧ ¬ HasImprimitiveDecomp M} * 2 ≤
      p ^ (2000 * d ^ 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Finite (Subgroup (GLE p d)) :=
    Finite.of_injective (fun H : Subgroup (GLE p d) => (H : Set (GLE p d))) SetLike.coe_injective
  let HomDom := {M : Subgroup (GLE p d) //
    IsMaxSolvable M ∧ IsIrreducibleSubgroup M ∧ ¬ HasImprimitiveDecomp M}
  let _ : Finite HomDom := Finite.of_injective Subtype.val Subtype.val_injective
  -- Code: `(a_gen : GLE p d) × (F : FCSet (zpowers a_gen)) × (C : CMSet (zpowers a_gen) F.1) × (g₀ : GLE p d)`!
  let Code := Σ a_gen : GLE p d,
    Σ F : {F : Subgroup (GLE p d) // IsValidFC hp (Subgroup.zpowers a_gen) F},
      {C : Subgroup (GLE p d) // IsValidCM hp (Subgroup.zpowers a_gen) F.1 C} × GLE p d
  let _ : ∀ a_gen, Finite {F : Subgroup (GLE p d) // IsValidFC hp (Subgroup.zpowers a_gen) F} :=
    fun _ => Finite.of_injective Subtype.val Subtype.val_injective
  let _ : ∀ a_gen F, Finite {C : Subgroup (GLE p d) // IsValidCM hp (Subgroup.zpowers a_gen) F C} :=
    fun _ _ => Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Finite Code := Finite.instSigma
  have hex_code : ∀ m : HomDom, ∃ c : Code, m.1 = c.2.2.1.1 ⊔ Subgroup.zpowers c.2.2.2 := by
    rintro ⟨M, hM_max, hM_irr, hNotImp⟩
    let A := maxNormAb hp M
    obtain ⟨⟨_, hA_comm, hA_norm⟩, _⟩ := maxNormAb_spec hp M
    let _ : Finite (EnvAlg A) := Finite.of_injective Subtype.val Subtype.val_injective
    let _ : Field (EnvAlg A) :=
      mkFieldEnvAlg A (isField_envAlg_of_homogeneous hp hd M hM_irr hNotImp A hA_comm hA_norm)
    have hA_eq_u := maxNormAb_eq_envAlgUnits hp hd M hM_max
    have hA_cyc : IsCyclic A := by
      let surjA : (EnvAlg A)ˣ →* A :=
        { toFun := fun u => ⟨envAlgUnitsToGLE A u, by
            change envAlgUnitsToGLE A u ∈ maxNormAb hp M; rw [hA_eq_u]; exact ⟨u, rfl⟩⟩
          map_one' := Subtype.ext (map_one _)
          map_mul' := fun x y => Subtype.ext (map_mul _ x y) }
      exact isCyclic_of_surjective surjA fun a => by
        have ha' : a.1 ∈ maxNormAb hp M := a.2
        rw [hA_eq_u] at ha'; obtain ⟨u, hu⟩ := ha'; exact ⟨u, Subtype.ext hu⟩
    obtain ⟨a₀, ha₀_gen⟩ := hA_cyc.exists_generator
    have hA_zpow : Subgroup.zpowers a₀.1 = A := by
      apply le_antisymm
      · exact Subgroup.zpowers_le.mpr a₀.2
      · intro x hx
        obtain ⟨k, hk⟩ := ha₀_gen ⟨x, hx⟩
        exact ⟨k, congrArg Subtype.val hk⟩
    obtain ⟨_, _, _, _, g₀, _, hM_gen⟩ :=
      galois_quotient_bound_and_gen hp hd M hM_irr hNotImp A hA_comm hA_norm
    let F := chooseFC hp M hM_max
    let C := M ⊓ Subgroup.centralizer (A : Set (GLE p d))
    have hF_valid : IsValidFC hp (Subgroup.zpowers a₀.1) F :=
      ⟨M, hM_max, hM_irr, hNotImp, hA_zpow.symm, rfl⟩
    have hC_valid : IsValidCM hp (Subgroup.zpowers a₀.1) F C :=
      ⟨M, hM_max, hM_irr, hNotImp, hA_zpow.symm, rfl, by rw [hA_zpow]⟩
    exact ⟨⟨a₀.1, ⟨F, hF_valid⟩, (⟨C, hC_valid⟩, g₀)⟩, hM_gen⟩
  choose encH hencH using hex_code
  have hencH_inj : Function.Injective encH := fun x y h =>
    Subtype.ext ((hencH x).trans (by rw [h]; exact (hencH y).symm))
  have hfib1 : ∀ a_gen : GLE p d,
      Nat.card (Σ F : {F : Subgroup (GLE p d) // IsValidFC hp (Subgroup.zpowers a_gen) F},
        {C : Subgroup (GLE p d) // IsValidCM hp (Subgroup.zpowers a_gen) F.1 C} × GLE p d) ≤
        p ^ (701 * d ^ 2) := by
    intro a_gen
    have hfib2 : ∀ F : {F : Subgroup (GLE p d) // IsValidFC hp (Subgroup.zpowers a_gen) F},
        Nat.card ({C : Subgroup (GLE p d) // IsValidCM hp (Subgroup.zpowers a_gen) F.1 C} × GLE p d) ≤
          p ^ (601 * d ^ 2) := by
      intro F
      rw [Nat.card_prod]
      calc Nat.card _ * Nat.card (GLE p d)
          ≤ p ^ (600 * d ^ 2) * p ^ (d ^ 2) :=
            Nat.mul_le_mul (card_cm_given_fc_le hp hd _ _) card_gle_le
        _ = p ^ (601 * d ^ 2) := by rw [← pow_add]; congr 1; ring
    calc Nat.card _ ≤ Nat.card {F // IsValidFC hp (Subgroup.zpowers a_gen) F} * p ^ (601 * d ^ 2) :=
          card_sigma_le_mul _ hfib2
      _ ≤ p ^ (100 * d ^ 2) * p ^ (601 * d ^ 2) :=
          Nat.mul_le_mul_right _ (card_valid_fc_le hp hd _)
      _ = p ^ (701 * d ^ 2) := by rw [← pow_add]; congr 1; ring
  have hCode_le : Nat.card Code ≤ p ^ (702 * d ^ 2) := by
    calc Nat.card Code ≤ Nat.card (GLE p d) * p ^ (701 * d ^ 2) := card_sigma_le_mul _ hfib1
      _ ≤ p ^ (d ^ 2) * p ^ (701 * d ^ 2) := Nat.mul_le_mul_right _ card_gle_le
      _ = p ^ (702 * d ^ 2) := by rw [← pow_add]; congr 1; ring
  calc Nat.card HomDom * 2
      ≤ Nat.card Code * p := Nat.mul_le_mul (Nat.card_le_card_of_injective encH hencH_inj) hp.two_le
    _ ≤ p ^ (702 * d ^ 2) * p ^ 1 := by rw [pow_one]; exact Nat.mul_le_mul_right p hCode_le
    _ = p ^ (702 * d ^ 2 + 1) := (pow_add p _ 1).symm
    _ ≤ p ^ (2000 * d ^ 2) := Nat.pow_le_pow_right hp.pos (by nlinarith)

/- ### Part 5: Simultaneous Strong Induction on `d`, Tuple Count, and `OMA.solution` -/

theorem maxSolvable_irr_order_and_count {p : ℕ} (hp : p.Prime) :
    ∀ d : ℕ, 1 ≤ d →
      (∀ M : Subgroup (GLE p d), IsMaxSolvable M → IsIrreducibleSubgroup M →
        32 * Nat.card M ≤ 32 ^ (11 * d) * p ^ (2 * d)) ∧
      Nat.card {M : Subgroup (GLE p d) // IsMaxSolvable M ∧ IsIrreducibleSubgroup M} ≤
        p ^ (2000 * d ^ 2) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    classical
    have : Fact p.Prime := ⟨hp⟩
    let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
    let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
    let _ : Finite (Subgroup (GLE p d)) :=
      Finite.of_injective (fun H : Subgroup (GLE p d) => (H : Set (GLE p d))) SetLike.coe_injective
    obtain ⟨hImp_ord, hImp_cnt⟩ := imprimitive_order_and_count (D₁ := 2000) hp hd (by decide)
      (fun d₁ hd₁ h1 => (ih d₁ hd₁ h1).1)
      (fun d₁ hd₁ h1 => (ih d₁ hd₁ h1).2)
    refine ⟨?_, ?_⟩
    · intro M hM_max hM_irr
      by_cases hImp : HasImprimitiveDecomp M
      · exact hImp_ord M hM_max hM_irr hImp
      · exact homogeneous_order_bound hp hd M hM_max hM_irr hImp
    · let All := {M : Subgroup (GLE p d) // IsMaxSolvable M ∧ IsIrreducibleSubgroup M}
      let Imp := {M : Subgroup (GLE p d) //
        IsMaxSolvable M ∧ IsIrreducibleSubgroup M ∧ HasImprimitiveDecomp M}
      let Hom := {M : Subgroup (GLE p d) //
        IsMaxSolvable M ∧ IsIrreducibleSubgroup M ∧ ¬ HasImprimitiveDecomp M}
      let _ : Fintype All := Fintype.ofFinite All
      let _ : Fintype Imp := Fintype.ofFinite Imp
      let _ : Fintype Hom := Fintype.ofFinite Hom
      let splitM (m : All) : Imp ⊕ Hom :=
        if h : HasImprimitiveDecomp m.1 then
          Sum.inl ⟨m.1, m.2.1, m.2.2, h⟩
        else
          Sum.inr ⟨m.1, m.2.1, m.2.2, h⟩
      have hval : ∀ m : All, Sum.elim Subtype.val Subtype.val (splitM m) = m.1 := fun m => by
        dsimp only [splitM]; split_ifs <;> rfl
      have hsplit_inj : Function.Injective splitM := fun a b h =>
        Subtype.ext ((hval a).symm.trans (by rw [h]; exact hval b))
      have hsum : Nat.card All ≤ Nat.card Imp + Nat.card Hom := by
        have h1 := Fintype.card_le_of_injective splitM hsplit_inj
        rw [Fintype.card_sum] at h1
        repeat rw [Nat.card_eq_fintype_card]
        omega
      have hHom_cnt := homogeneous_count_bound hp hd
      change Nat.card Imp * 2 ≤ p ^ (2000 * d ^ 2) at hImp_cnt
      change Nat.card Hom * 2 ≤ p ^ (2000 * d ^ 2) at hHom_cnt
      change Nat.card All ≤ p ^ (2000 * d ^ 2)
      omega

theorem gle_irr_solvable_tuple_count_le {p d m : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (_hm : 1 ≤ m) :
    Nat.card {u : Fin m → GLE p d //
      Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
      IsIrreducibleSubgroup (Subgroup.closure (Set.range u))} ≤
    p ^ (57 * d * m + 2000 * d ^ 2) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Finite (EndE p d) := Finite.of_equiv _ (endEEquivFun p d).symm
  let _ : Finite (GLE p d) := Finite.of_injective Units.val Units.val_injective
  let _ : Finite (Subgroup (GLE p d)) :=
    Finite.of_injective (fun H : Subgroup (GLE p d) => (H : Set (GLE p d))) SetLike.coe_injective
  obtain ⟨hOrd, hCnt⟩ := maxSolvable_irr_order_and_count hp d hd
  let MaxSet := {M : Subgroup (GLE p d) // IsMaxSolvable M ∧ IsIrreducibleSubgroup M}
  let _ : Finite MaxSet := Finite.of_injective Subtype.val Subtype.val_injective
  let Tup := {u : Fin m → GLE p d //
    Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
    IsIrreducibleSubgroup (Subgroup.closure (Set.range u))}
  let _ : Finite Tup := Finite.of_injective Subtype.val Subtype.val_injective
  have hex_max : ∀ t : Tup, ∃ M : MaxSet, ∀ i : Fin m, t.1 i ∈ M.1 := by
    rintro ⟨u, hsol, hirr⟩
    obtain ⟨M, hle, hM_max⟩ := exists_le_maxSolvable (Subgroup.closure (Set.range u)) hsol
    exact ⟨⟨M, hM_max, isIrreducible_mono hle hirr⟩,
      fun i => hle (Subgroup.subset_closure ⟨i, rfl⟩)⟩
  choose M_of hM_of using hex_max
  let enc (t : Tup) : Σ M : MaxSet, (Fin m → M.1) :=
    ⟨M_of t, fun i => ⟨t.1 i, hM_of t i⟩⟩
  have henc_inj : Function.Injective enc := by
    intro a b h
    apply Subtype.ext; funext i
    have h1 := congrArg (fun s : Σ M : MaxSet, (Fin m → M.1) => (s.2 i).1) h
    exact h1
  have hfib : ∀ M : MaxSet, Nat.card (Fin m → M.1) ≤ (p ^ (57 * d)) ^ m := by
    intro ⟨M, hM_max, hM_irr⟩
    have hM32 := hOrd M hM_max hM_irr
    have hM_le : Nat.card M ≤ p ^ (57 * d) := by
      have h32_p : 32 ^ (11 * d) ≤ p ^ (55 * d) := by
        calc 32 ^ (11 * d) = (2 ^ 5) ^ (11 * d) := rfl
          _ = 2 ^ (55 * d) := by rw [← pow_mul]; congr 1; ring
          _ ≤ p ^ (55 * d) := Nat.pow_le_pow_left hp.two_le _
      have h1 : 1 * Nat.card M ≤ 32 * Nat.card M := Nat.mul_le_mul_right _ (by decide)
      rw [one_mul] at h1
      calc Nat.card M ≤ 32 * Nat.card M := h1
        _ ≤ 32 ^ (11 * d) * p ^ (2 * d) := hM32
        _ ≤ p ^ (55 * d) * p ^ (2 * d) := Nat.mul_le_mul_right _ h32_p
        _ = p ^ (57 * d) := by rw [← pow_add]; congr 1; ring
    rw [Nat.card_fun, Nat.card_fin]
    exact Nat.pow_le_pow_left hM_le m
  calc Nat.card Tup
      ≤ Nat.card (Σ M : MaxSet, (Fin m → M.1)) := Nat.card_le_card_of_injective enc henc_inj
    _ ≤ Nat.card MaxSet * (p ^ (57 * d)) ^ m := card_sigma_le_mul _ hfib
    _ ≤ p ^ (2000 * d ^ 2) * p ^ (57 * d * m) := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_right _ hCnt
    _ = p ^ (57 * d * m + 2000 * d ^ 2) := by rw [← pow_add, add_comm]

end OMA.WolfPyberLinear

theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨57, 2000, fun p d m hp hd hm V hcard hcomm hexp => ?_⟩
  classical
  have : Fact p.Prime := ⟨hp⟩
  let eV : V ≃* Multiplicative (OMA.WolfPyberLinear.Vec p d) :=
    OMA.WolfPyberLinear.elemAbelianEquivPi hp hcard hcomm hexp
  let conjAut : MulAut V ≃* MulAut (Multiplicative (OMA.WolfPyberLinear.Vec p d)) :=
    { toFun := fun φ => eV.symm.trans (φ.trans eV)
      invFun := fun ψ => eV.trans (ψ.trans eV.symm)
      left_inv := fun φ => MulEquiv.ext fun v => by simp
      right_inv := fun ψ => MulEquiv.ext fun x => by simp
      map_mul' := fun φ₁ φ₂ => MulEquiv.ext fun x => by simp }
  let isoGL : MulAut V ≃* OMA.WolfPyberLinear.GLE p d :=
    conjAut.trans OMA.WolfPyberLinear.gleEquivMulAut.symm
  -- Transport `m`-tuples from `MulAut V` to `GLE p d`!
  let Src := {u : Fin m → MulAut V //
    Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
    ∀ W : Subgroup V, (∀ i, W.map (u i).toMonoidHom = W) → W = ⊥ ∨ W = ⊤}
  let Dst := {u' : Fin m → OMA.WolfPyberLinear.GLE p d //
    Group.IsSolvable (Subgroup.closure (Set.range u')) ∧
    OMA.WolfPyberLinear.IsIrreducibleSubgroup (Subgroup.closure (Set.range u'))}
  let _ : Finite (OMA.WolfPyberLinear.EndE p d) :=
    Finite.of_equiv _ (OMA.WolfPyberLinear.endEEquivFun p d).symm
  let _ : Finite (OMA.WolfPyberLinear.GLE p d) :=
    Finite.of_injective Units.val Units.val_injective
  let _ : Finite Dst := Finite.of_injective Subtype.val Subtype.val_injective
  let toDst (s : Src) : Dst :=
    ⟨fun i => isoGL (s.1 i), by
      have hmap : Subgroup.closure (Set.range (fun i => isoGL (s.1 i))) =
          (Subgroup.closure (Set.range s.1)).map isoGL.toMonoidHom := by
        rw [MonoidHom.map_closure]
        congr 1; ext x; simp
      refine ⟨?_, ?_⟩
      · rw [hmap]
        let _ : Group.IsSolvable (Subgroup.closure (Set.range s.1)) := s.2.1
        let f_surj : Subgroup.closure (Set.range s.1) →*
            (Subgroup.closure (Set.range s.1)).map isoGL.toMonoidHom :=
          { toFun := fun g => ⟨isoGL g.1, ⟨g.1, g.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one isoGL)
            map_mul' := fun a b => Subtype.ext (map_mul isoGL a.1 b.1) }
        have hsurj : Function.Surjective f_surj := by
          rintro ⟨_, g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
        exact Group.isSolvable_of_surjective hsurj
      · intro W hW
        let W_mul : Subgroup (Multiplicative (OMA.WolfPyberLinear.Vec p d)) :=
          OMA.WolfPyberLinear.subgroupEquivSubmodule.symm W
        let W_V : Subgroup V := W_mul.comap eV.toMonoidHom
        have hWV_inv : ∀ i : Fin m, W_V.map (s.1 i).toMonoidHom = W_V := by
          intro i
          have hWi := hW (isoGL (s.1 i)) (Subgroup.subset_closure ⟨i, rfl⟩)
          have hgle_act : ∀ x : Multiplicative (OMA.WolfPyberLinear.Vec p d),
              OMA.WolfPyberLinear.gleEquivMulAut (isoGL (s.1 i)) x = conjAut (s.1 i) x := by
            intro x
            dsimp only [isoGL]
            simp
          ext v
          simp only [Subgroup.mem_map, W_V, Subgroup.mem_comap]
          constructor
          · rintro ⟨w, hw, rfl⟩
            have hw_sub : Multiplicative.toAdd (eV w) ∈ W := hw
            have himg_W : (isoGL (s.1 i)).1 (Multiplicative.toAdd (eV w)) ∈ W := by
              rw [← hWi]; exact ⟨_, hw_sub, rfl⟩
            have heq_toAdd : Multiplicative.toAdd (eV (s.1 i w)) =
                (isoGL (s.1 i)).1 (Multiplicative.toAdd (eV w)) := by
              have h1 := hgle_act (eV w)
              change Multiplicative.ofAdd ((isoGL (s.1 i)).1 (Multiplicative.toAdd (eV w))) =
                eV (s.1 i (eV.symm (eV w))) at h1
              rw [eV.symm_apply_apply] at h1
              exact congrArg Multiplicative.toAdd h1.symm
            change Multiplicative.toAdd (eV (s.1 i w)) ∈ W
            rwa [heq_toAdd]
          · intro hv
            have hv_W : Multiplicative.toAdd (eV v) ∈ W := hv
            rw [← hWi] at hv_W
            obtain ⟨y, hyW, hyv⟩ := hv_W
            let w : V := eV.symm (Multiplicative.ofAdd y)
            have hw_mem : eV w ∈ W_mul := by
              change Multiplicative.toAdd (eV (eV.symm (Multiplicative.ofAdd y))) ∈ W
              rw [eV.apply_symm_apply]; exact hyW
            refine ⟨w, hw_mem, ?_⟩
            apply eV.injective
            apply Multiplicative.toAdd.injective
            have h1 := hgle_act (eV w)
            change Multiplicative.ofAdd ((isoGL (s.1 i)).1 (Multiplicative.toAdd (eV w))) =
              eV (s.1 i (eV.symm (eV w))) at h1
            rw [eV.symm_apply_apply] at h1
            have h2 : Multiplicative.toAdd (eV (s.1 i w)) =
                (isoGL (s.1 i)).1 (Multiplicative.toAdd (eV w)) :=
              congrArg Multiplicative.toAdd h1.symm
            change Multiplicative.toAdd (eV (s.1 i w)) = Multiplicative.toAdd (eV v)
            rw [h2]
            have heVw : Multiplicative.toAdd (eV w) = y := by
              dsimp only [w]; rw [eV.apply_symm_apply]; rfl
            rw [heVw, hyv]
        rcases s.2.2 W_V hWV_inv with hbot | htop
        · left
          rw [eq_bot_iff]; intro y hy
          let v : V := eV.symm (Multiplicative.ofAdd y)
          have hv : v ∈ W_V := by
            change Multiplicative.toAdd (eV (eV.symm (Multiplicative.ofAdd y))) ∈ W
            rw [eV.apply_symm_apply]; exact hy
          rw [hbot, Subgroup.mem_bot] at hv
          have hy0 : Multiplicative.ofAdd y = 1 := by
            calc Multiplicative.ofAdd y = eV v := (eV.apply_symm_apply _).symm
              _ = 1 := by rw [hv, map_one]
          exact hy0
        · right
          rw [eq_top_iff]; intro y _
          let v : V := eV.symm (Multiplicative.ofAdd y)
          have hv : v ∈ W_V := htop.symm ▸ Subgroup.mem_top v
          change Multiplicative.toAdd (eV (eV.symm (Multiplicative.ofAdd y))) ∈ W at hv
          rwa [eV.apply_symm_apply] at hv⟩
  have htoDst_inj : Function.Injective toDst := by
    intro a b h
    apply Subtype.ext; funext i
    exact isoGL.injective (congrFun (congrArg Subtype.val h) i)
  exact (Nat.card_le_card_of_injective toDst htoDst_inj).trans
    (OMA.WolfPyberLinear.gle_irr_solvable_tuple_count_le hp hd hm)

