import OMAStatements.S_mo_344770
import Mathlib

/-!
# Proof of MathOverflow 344770

Constructs a complete, Hausdorff, sheafy, perfect characteristic-2 Tate ring
`A ⊆ ℕ → HahnSeries ℚ (ZMod 2)` with `A⁺ = A° = ∏_n O_k` and a rational localization
`(B, B⁺)` of `(A, A°)` at `T = {1}`, `s n = t^{1 / 2^(n+1)}` such that `B⁺ ≠ B°`,
witnessed by `z n = t^{-1 / 2^(n/2 + 1)} ∈ B° \ B⁺`.

Sheafiness of `A` is proved via Buzzard-Verberkmoes Theorem 7 (stably uniform implies sheafy),
with stable uniformity of `A` established by exact coordinatewise valuation characterization
of the rational pre-localization rings of definition and the characteristic-2 square-root
argument `y^2 ∈ B₀ → y ∈ B₀`.
-/

namespace MO344770Proof

open OMA.S_mo_344770 Filter Topology

/-! ### Section 1: Tate Ring Topology & Basic Properties -/

/-- A Tate ring datum on a commutative ring `R`: a subring `R₀` and a unit `ϖ ∈ R₀`
such that `R = R₀[1/ϖ]`. -/
structure TateData (R : Type u) [CommRing R] where
  R₀ : Subring R
  ϖ : Rˣ
  ϖ_mem : (ϖ : R) ∈ R₀
  inv_gen : ∀ x : R, ∃ m : ℕ, (ϖ : R) ^ m * x ∈ R₀

namespace TateData

variable {R : Type u} [CommRing R] (D : TateData R)

/-- The additive subgroup `ϖ^m R₀` of `R`. -/
def grp (m : ℕ) : AddSubgroup R where
  carrier := {x : R | ∃ a ∈ D.R₀, x = (D.ϖ : R) ^ m * a}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, D.R₀.add_mem ha hb, by ring⟩
  zero_mem' := ⟨0, D.R₀.zero_mem, by ring⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, D.R₀.neg_mem ha, by ring⟩

lemma mem_grp_iff (m : ℕ) (x : R) :
    x ∈ D.grp m ↔ ∃ a ∈ D.R₀, x = (D.ϖ : R) ^ m * a := Iff.rfl

lemma mem_grp_iff_inv (m : ℕ) (x : R) :
    x ∈ D.grp m ↔ ((D.ϖ⁻¹ : Rˣ) : R) ^ m * x ∈ D.R₀ := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h : ((D.ϖ⁻¹ : Rˣ) : R) ^ m * ((D.ϖ : R) ^ m * a) = a := by
      rw [← mul_assoc, ← mul_pow]
      simp
    rwa [h]
  · intro h
    refine ⟨((D.ϖ⁻¹ : Rˣ) : R) ^ m * x, h, ?_⟩
    rw [← mul_assoc, ← mul_pow]
    simp

lemma grp_zero_eq : (D.grp 0 : Set R) = (D.R₀ : Set R) := by
  ext x
  simp [mem_grp_iff]

lemma grp_antitone {m n : ℕ} (h : m ≤ n) : D.grp n ≤ D.grp m := by
  rintro x ⟨a, ha, rfl⟩
  refine ⟨(D.ϖ : R) ^ (n - m) * a, D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem _) ha, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

lemma mul_mem_grp {m n : ℕ} {x y : R} (hx : x ∈ D.grp m) (hy : y ∈ D.grp n) :
    x * y ∈ D.grp (m + n) := by
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  exact ⟨a * b, D.R₀.mul_mem ha hb, by rw [pow_add]; ring⟩

lemma pow_varpi_mem_grp (m : ℕ) : (D.ϖ : R) ^ m ∈ D.grp m :=
  ⟨1, D.R₀.one_mem, by ring⟩

lemma mul_pow_varpi_mem_grp {m k : ℕ} {x : R} (hx : x ∈ D.grp m) :
    (D.ϖ : R) ^ k * x ∈ D.grp (k + m) :=
  D.mul_mem_grp (D.pow_varpi_mem_grp k) hx

lemma exists_mul_mem_R₀ (x : R) : ∃ m : ℕ, (D.ϖ : R) ^ m * x ∈ D.R₀ := D.inv_gen x

lemma subgroupsBasis : RingSubgroupsBasis D.grp := by
  refine RingSubgroupsBasis.of_comm D.grp ?_ ?_ ?_
  · intro i j
    exact ⟨max i j, le_inf (D.grp_antitone (le_max_left i j))
      (D.grp_antitone (le_max_right i j))⟩
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact D.grp_antitone (Nat.le_add_right i i) (D.mul_mem_grp hx hy)
  · intro x i
    obtain ⟨k, hk⟩ := D.inv_gen x
    refine ⟨k + i, ?_⟩
    intro y hy
    rcases hy with ⟨a, ha, rfl⟩
    change x * ((D.ϖ : R) ^ (k + i) * a) ∈ D.grp i
    refine ⟨((D.ϖ : R) ^ k * x) * a, D.R₀.mul_mem hk ha, ?_⟩
    rw [pow_add]
    ring

abbrev topology : TopologicalSpace R := D.subgroupsBasis.topology

lemma isTopologicalRing : @IsTopologicalRing R D.topology _ :=
  let _ := D.topology
  D.subgroupsBasis.toRingFilterBasis.isTopologicalRing

lemma hasBasis_nhds_zero :
    HasBasis (@nhds R D.topology 0) (fun _ : ℕ => True) (fun m => (D.grp m : Set R)) :=
  D.subgroupsBasis.hasBasis_nhds_zero

lemma isTateRing : @IsTateRing R _ D.topology :=
  ⟨D.isTopologicalRing, D.R₀, D.ϖ, D.ϖ_mem, D.hasBasis_nhds_zero⟩

lemma mem_grp_zero_iff (x : R) : x ∈ D.grp 0 ↔ x ∈ D.R₀ := by
  simp [mem_grp_iff]

lemma isOpen_grp (m : ℕ) : @IsOpen R D.topology (D.grp m : Set R) := by
  let _ : TopologicalSpace R := D.topology
  have _ : IsTopologicalRing R := D.isTopologicalRing
  have h0 : (D.grp m : Set R) ∈ nhds (0 : R) :=
    D.hasBasis_nhds_zero.mem_of_mem (i := m) trivial
  exact AddSubgroup.isOpen_of_mem_nhds (D.grp m) h0

lemma isClosed_grp (m : ℕ) : @IsClosed R D.topology (D.grp m : Set R) := by
  let _ : TopologicalSpace R := D.topology
  have _ : IsTopologicalRing R := D.isTopologicalRing
  exact AddSubgroup.isClosed_of_isOpen (D.grp m) (D.isOpen_grp m)

lemma mem_nhds_iff (a : R) (U : Set R) :
    U ∈ @nhds R D.topology a ↔ ∃ m : ℕ, ∀ b : R, b - a ∈ D.grp m → b ∈ U := by
  rw [(D.subgroupsBasis.hasBasis_nhds a).mem_iff]
  simp [Set.subset_def]

lemma tendsto_iff (u : ℕ → R) (L : R) :
    @Tendsto ℕ R u atTop (@nhds R D.topology L) ↔
      ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, u n - L ∈ D.grp m := by
  rw [(D.subgroupsBasis.hasBasis_nhds L).tendsto_right_iff]
  simp [Filter.eventually_atTop]

lemma t2Space_iff :
    @T2Space R D.topology ↔ ∀ x : R, (∀ m : ℕ, x ∈ D.grp m) → x = 0 := by
  let _ : TopologicalSpace R := D.topology
  have _ : IsTopologicalRing R := D.isTopologicalRing
  constructor
  · intro hT2 x hx
    have hlim : Tendsto (fun _ : ℕ => x) atTop (nhds (0 : R)) := by
      rw [D.tendsto_iff]
      intro m
      exact ⟨0, fun _ _ => by simpa using hx m⟩
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  · intro hsep
    rw [t2Space_iff_nhds]
    intro x y hne
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr hne
    have : ∃ m : ℕ, x - y ∉ D.grp m := by
      by_contra hall
      push Not at hall
      exact hxy (hsep _ hall)
    rcases this with ⟨m, hm⟩
    have hdisj : Disjoint {b : R | b - x ∈ D.grp m} {b : R | b - y ∈ D.grp m} := by
      rw [Set.disjoint_left]
      intro b hbx hby
      have : x - y = (b - y) - (b - x) := by ring
      rw [this] at hm
      exact hm ((D.grp m).sub_mem hby hbx)
    have hxU : {b : R | b - x ∈ D.grp m} ∈ nhds x :=
      (D.subgroupsBasis.hasBasis_nhds x).mem_of_mem (i := m) trivial
    have hyU : {b : R | b - y ∈ D.grp m} ∈ nhds y :=
      (D.subgroupsBasis.hasBasis_nhds y).mem_of_mem (i := m) trivial
    exact ⟨_, hxU, _, hyU, hdisj⟩

end TateData

/-- Extract `TateData` from any `IsTateRing`. -/
lemma isTateRing_toData {A : Type u} [CommRing A] [TopologicalSpace A]
    (hA : IsTateRing A) :
    ∃ D : TateData A, ∀ m : ℕ,
      (D.grp m : Set A) = {x : A | ∃ a ∈ D.R₀, x = (D.ϖ : A) ^ m * a} ∧
      HasBasis (nhds (0 : A)) (fun _ : ℕ => True) (fun m => (D.grp m : Set A)) := by
  rcases hA with ⟨hTR, A₀, ϖ, hϖ, hbas⟩
  have hinv : ∀ x : A, ∃ m : ℕ, (ϖ : A) ^ m * x ∈ A₀ := by
    intro x
    have hcont : Continuous (fun y : A => y * x) := continuous_id.mul continuous_const
    have h0 : {y : A | ∃ a ∈ A₀, y = (ϖ : A) ^ 0 * a} ∈ nhds (0 : A) :=
      hbas.mem_of_mem (i := 0) trivial
    have hpre : (fun y : A => y * x) ⁻¹' {y : A | ∃ a ∈ A₀, y = (ϖ : A) ^ 0 * a} ∈ nhds (0 : A) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using h0)
    rcases hbas.mem_iff.mp hpre with ⟨m, -, hm⟩
    refine ⟨m, ?_⟩
    have hmem : (ϖ : A) ^ m * 1 ∈ {y : A | ∃ a ∈ A₀, y = (ϖ : A) ^ m * a} :=
      ⟨1, A₀.one_mem, rfl⟩
    rcases hm hmem with ⟨a, ha, heq⟩
    simp only [mul_one, pow_zero, one_mul] at heq
    rwa [heq]
  exact ⟨⟨A₀, ϖ, hϖ, hinv⟩, fun _ => ⟨rfl, hbas⟩⟩

lemma isBounded_iff_of_basis {A : Type u} [CommRing A] [TopologicalSpace A]
    (D : TateData A)
    (hbas : HasBasis (nhds (0 : A)) (fun _ : ℕ => True) (fun m => (D.grp m : Set A)))
    (S : Set A) :
    IsBounded S ↔ ∃ N : ℕ, ∀ s ∈ S, (D.ϖ : A) ^ N * s ∈ D.R₀ := by
  constructor
  · intro hS
    have h0 : (D.grp 0 : Set A) ∈ nhds (0 : A) := hbas.mem_of_mem (i := 0) trivial
    rcases hS _ h0 with ⟨V, hV, hVS⟩
    rcases hbas.mem_iff.mp hV with ⟨N, -, hN⟩
    refine ⟨N, fun s hs => ?_⟩
    have hmem := hVS ((D.ϖ : A) ^ N) (hN (D.pow_varpi_mem_grp N)) s hs
    simpa [D.grp_zero_eq] using hmem
  · rintro ⟨N, hN⟩ U hU
    rcases hbas.mem_iff.mp hU with ⟨m, -, hm⟩
    refine ⟨(D.grp (m + N) : Set A), hbas.mem_of_mem (i := m + N) trivial, ?_⟩
    rintro v ⟨a, ha, rfl⟩ s hs
    apply hm
    refine ⟨a * ((D.ϖ : A) ^ N * s), D.R₀.mul_mem ha (hN s hs), ?_⟩
    rw [pow_add]
    ring

lemma mem_powerBoundedSet_iff_of_basis {A : Type u} [CommRing A] [TopologicalSpace A]
    (D : TateData A)
    (hbas : HasBasis (nhds (0 : A)) (fun _ : ℕ => True) (fun m => (D.grp m : Set A)))
    (x : A) :
    x ∈ powerBoundedSet A ↔ ∃ N : ℕ, ∀ n : ℕ, (D.ϖ : A) ^ N * x ^ n ∈ D.R₀ := by
  change IsBounded _ ↔ _
  rw [isBounded_iff_of_basis D hbas]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n => hN (x ^ n) ⟨n, rfl⟩⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, by rintro _ ⟨n, rfl⟩; exact hN n⟩

lemma isBounded_mul {A : Type u} [CommRing A] [TopologicalSpace A]
    (D : TateData A)
    (hbas : HasBasis (nhds (0 : A)) (fun _ : ℕ => True) (fun m => (D.grp m : Set A)))
    {S T : Set A} (hS : IsBounded S) (hT : IsBounded T) :
    IsBounded (setMul S T) := by
  rw [isBounded_iff_of_basis D hbas] at hS hT ⊢
  rcases hS with ⟨N₁, hN₁⟩
  rcases hT with ⟨N₂, hN₂⟩
  refine ⟨N₁ + N₂, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have heq : (D.ϖ : A) ^ (N₁ + N₂) * (a * b) =
      ((D.ϖ : A) ^ N₁ * a) * ((D.ϖ : A) ^ N₂ * b) := by
    rw [pow_add]; ring
  rw [heq]
  exact D.R₀.mul_mem (hN₁ a ha) (hN₂ b hb)

/-- In a Tate ring, `A°` is a subring of `A`. -/
def powerBoundedSubring {A : Type u} [CommRing A] [TopologicalSpace A] (hA : IsTateRing A) :
    Subring A where
  carrier := powerBoundedSet A
  zero_mem' := by
    rcases isTateRing_toData hA with ⟨D, hD⟩
    have hbas := (hD 0).2
    rw [mem_powerBoundedSet_iff_of_basis D hbas]
    refine ⟨0, fun n => ?_⟩
    cases n with
    | zero => simp [D.R₀.one_mem]
    | succ k => simp [D.R₀.zero_mem]
  one_mem' := by
    rcases isTateRing_toData hA with ⟨D, hD⟩
    have hbas := (hD 0).2
    rw [mem_powerBoundedSet_iff_of_basis D hbas]
    exact ⟨0, fun n => by simp [D.R₀.one_mem]⟩
  neg_mem' := by
    rcases isTateRing_toData hA with ⟨D, hD⟩
    have hbas := (hD 0).2
    intro x hx
    rw [mem_powerBoundedSet_iff_of_basis D hbas] at hx ⊢
    rcases hx with ⟨N, hN⟩
    refine ⟨N, fun n => ?_⟩
    rw [neg_pow]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (-1 : A) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [this, one_mul]
      exact hN (k + k)
    · have : (-1 : A) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul]; norm_num
      rw [this, neg_one_mul, mul_neg]
      exact D.R₀.neg_mem (hN (2 * k + 1))
  mul_mem' := by
    rcases isTateRing_toData hA with ⟨D, hD⟩
    have hbas := (hD 0).2
    intro x y hx hy
    rw [mem_powerBoundedSet_iff_of_basis D hbas] at hx hy ⊢
    rcases hx with ⟨N₁, hN₁⟩
    rcases hy with ⟨N₂, hN₂⟩
    refine ⟨N₁ + N₂, fun n => ?_⟩
    have heq : (D.ϖ : A) ^ (N₁ + N₂) * (x * y) ^ n =
        ((D.ϖ : A) ^ N₁ * x ^ n) * ((D.ϖ : A) ^ N₂ * y ^ n) := by
      rw [pow_add, mul_pow]; ring
    rw [heq]
    exact D.R₀.mul_mem (hN₁ n) (hN₂ n)
  add_mem' := by
    rcases isTateRing_toData hA with ⟨D, hD⟩
    have hbas := (hD 0).2
    intro x y hx hy
    rw [mem_powerBoundedSet_iff_of_basis D hbas] at hx hy ⊢
    rcases hx with ⟨N₁, hN₁⟩
    rcases hy with ⟨N₂, hN₂⟩
    refine ⟨N₁ + N₂, fun n => ?_⟩
    rw [add_pow, Finset.mul_sum]
    refine D.R₀.sum_mem fun i _ => ?_
    have heq : (D.ϖ : A) ^ (N₁ + N₂) * (x ^ i * y ^ (n - i) * (Nat.choose n i : A)) =
        ((D.ϖ : A) ^ N₁ * x ^ i) * ((D.ϖ : A) ^ N₂ * y ^ (n - i)) * (Nat.choose n i : A) := by
      rw [pow_add]; ring
    rw [heq]
    exact D.R₀.mul_mem (D.R₀.mul_mem (hN₁ i) (hN₂ (n - i))) (natCast_mem D.R₀ _)

lemma isRingOfIntegralElements_powerBounded {A : Type u} [CommRing A] [TopologicalSpace A]
    (hA : IsTateRing A) :
    IsRingOfIntegralElements A (powerBoundedSubring hA) := by
  classical
  have _ : IsTopologicalRing A := hA.1
  rcases isTateRing_toData hA with ⟨D, hD⟩
  have hbas := (hD 0).2
  refine ⟨?_, Set.Subset.rfl, ?_⟩
  · have hR₀_sub : (D.R₀ : Set A) ⊆ (powerBoundedSubring hA : Set A) := by
      intro x hx
      change x ∈ powerBoundedSet A
      rw [mem_powerBoundedSet_iff_of_basis D hbas]
      exact ⟨0, fun n => by simpa using D.R₀.pow_mem hx n⟩
    have h0 : (D.R₀ : Set A) ∈ nhds (0 : A) := by
      rw [← D.grp_zero_eq]
      exact hbas.mem_of_mem (i := 0) trivial
    exact AddSubgroup.isOpen_of_mem_nhds (powerBoundedSubring hA).toAddSubgroup
      (Filter.mem_of_superset h0 hR₀_sub)
  · intro x hx
    change x ∈ powerBoundedSet A
    rw [mem_powerBoundedSet_iff_of_basis D hbas]
    rcases hx with ⟨p, hp, hpx⟩
    -- All coefficients of p are in powerBoundedSet A, so the subring generated by D.R₀ and
    -- the coefficients of p is bounded!
    have hcoeff : ∀ i : ℕ, ∃ Ni : ℕ, ∀ m : ℕ,
        (D.ϖ : A) ^ Ni * ((p.coeff i : A)) ^ m ∈ D.R₀ := by
      intro i
      have hi : ((p.coeff i : A)) ∈ powerBoundedSet A := (p.coeff i).2
      exact (mem_powerBoundedSet_iff_of_basis D hbas _).mp hi
    -- Boundedness of the finite subring generated by p.coeff 0 .. p.coeff (p.natDegree - 1)
    let d := p.natDegree
    have hfin_bd : ∀ k : ℕ, ∃ M : ℕ,
        ∀ y ∈ Subring.closure ((D.R₀ : Set A) ∪
          (Finset.range k).image (fun i => (p.coeff i : A))),
          (D.ϖ : A) ^ M * y ∈ D.R₀ := by
      intro k
      induction k with
      | zero =>
        refine ⟨0, fun y hy => ?_⟩
        simp only [Finset.range_zero, Finset.image_empty, Finset.coe_empty, Set.union_empty,
          Subring.closure_eq] at hy
        simpa using hy
      | succ k ih =>
        rcases ih with ⟨M, hM⟩
        rcases hcoeff k with ⟨Nk, hNk⟩
        refine ⟨M + Nk, ?_⟩
        set S₀ : Subring A := Subring.closure ((D.R₀ : Set A) ∪
          (Finset.range k).image (fun i => (p.coeff i : A)))
        let c : A := (p.coeff k : A)
        -- Every element of closure(S₀ ∪ {c}) is a finite sum ∑ s_j * c^j with s_j ∈ S₀
        let T : Subring A :=
          { carrier := {y : A | ∃ n : ℕ, ∃ f : Fin n → A, ∃ e : Fin n → ℕ,
              (∀ j, f j ∈ S₀) ∧ y = ∑ j : Fin n, f j * c ^ (e j)}
            zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
            one_mem' := ⟨1, fun _ => 1, fun _ => 0, fun _ => S₀.one_mem, by simp⟩
            neg_mem' := by
              rintro _ ⟨n, f, e, hf, rfl⟩
              exact ⟨n, fun j => -f j, e, fun j => S₀.neg_mem (hf j), by
                simp [Finset.sum_neg_distrib]⟩
            add_mem' := by
              rintro _ _ ⟨n₁, f₁, e₁, hf₁, rfl⟩ ⟨n₂, f₂, e₂, hf₂, rfl⟩
              refine ⟨n₁ + n₂, Fin.append f₁ f₂, Fin.append e₁ e₂, ?_, ?_⟩
              · intro j
                refine Fin.addCases (fun i => by simpa using hf₁ i)
                  (fun i => by simpa using hf₂ i) j
              · rw [Fin.sum_univ_add]
                simp [Fin.append_left, Fin.append_right]
            mul_mem' := by
              rintro _ _ ⟨n₁, f₁, e₁, hf₁, rfl⟩ ⟨n₂, f₂, e₂, hf₂, rfl⟩
              let eqv := finProdFinEquiv (m := n₁) (n := n₂)
              refine ⟨n₁ * n₂, fun j => f₁ (eqv.symm j).1 * f₂ (eqv.symm j).2,
                fun j => e₁ (eqv.symm j).1 + e₂ (eqv.symm j).2,
                fun j => S₀.mul_mem (hf₁ _) (hf₂ _), ?_⟩
              rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              rw [← Finset.sum_product']
              refine (Equiv.sum_comp eqv.symm _).symm.trans ?_
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [pow_add]; ring }
        have hsub : Subring.closure ((D.R₀ : Set A) ∪
            (Finset.range (k + 1)).image (fun i => (p.coeff i : A))) ≤ T := by
          rw [Subring.closure_le]
          rintro z (hz | hz)
          · exact ⟨1, fun _ => z, fun _ => 0,
              fun _ => Subring.subset_closure (Or.inl hz), by simp⟩
          · simp only [Finset.coe_image, Finset.coe_range, Set.mem_image,
              Set.mem_Iio] at hz
            rcases hz with ⟨i, hi, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact ⟨1, fun _ => (p.coeff i : A), fun _ => 0,
                fun _ => Subring.subset_closure (Or.inr (by
                  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
                  exact ⟨i, hlt, rfl⟩)), by simp⟩
            · exact ⟨1, fun _ => 1, fun _ => 1, fun _ => S₀.one_mem, by simp [c]⟩
        intro y hy
        rcases hsub hy with ⟨n, f, e, hf, rfl⟩
        rw [Finset.mul_sum]
        refine D.R₀.sum_mem fun j _ => ?_
        have heq : (D.ϖ : A) ^ (M + Nk) * (f j * c ^ e j) =
            ((D.ϖ : A) ^ M * f j) * ((D.ϖ : A) ^ Nk * c ^ e j) := by
          rw [pow_add]; ring
        rw [heq]
        exact D.R₀.mul_mem (hM (f j) (hf j)) (hNk (e j))
    rcases hfin_bd d with ⟨M, hM⟩
    set S : Subring A := Subring.closure ((D.R₀ : Set A) ∪
      (Finset.range d).image (fun i => (p.coeff i : A)))
    -- Express x^n as ∑_{j < d} c_j * x^j with c_j ∈ S
    have hpow : ∀ n : ℕ, ∃ c : Fin d → A, (∀ j, c j ∈ S) ∧
        x ^ n = ∑ j : Fin d, c j * x ^ (j : ℕ) := by
      have hxd : x ^ d = ∑ i ∈ Finset.range d, (-(p.coeff i : A)) * x ^ i := by
        have hev : Polynomial.eval₂ (powerBoundedSubring hA).subtype x p = 0 := hpx
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hev
        have hlead : (p.coeff p.natDegree : A) = 1 := by
          simpa using congrArg Subtype.val hp.coeff_natDegree
        simp only [Subring.coe_subtype] at hev
        rw [hlead, one_mul] at hev
        have hsum : x ^ d = -(∑ i ∈ Finset.range d, (p.coeff i : A) * x ^ i) :=
          eq_neg_of_add_eq_zero_right hev
        rw [hsum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      by_cases hd0 : d = 0
      · have hx0 : (1 : A) = 0 := by
          have h := hxd
          rw [hd0] at h
          simpa using h
        intro n
        refine ⟨fun _ => 0, fun _ => S.zero_mem, ?_⟩
        have hzero : ∀ a : A, a = 0 := fun a => by rw [← one_mul a, hx0, zero_mul]
        rw [hzero (x ^ n), hzero (∑ j : Fin d, (0 : A) * x ^ (j : ℕ))]
      · intro n
        induction n with
        | zero =>
          refine ⟨fun j => if (j : ℕ) = 0 then 1 else 0,
            fun j => by dsimp only; split_ifs; exact S.one_mem; exact S.zero_mem, ?_⟩
          rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hd0⟩]
          · simp
          · intro j _ hj
            have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        | succ n ih =>
          rcases ih with ⟨c, hc, hxn⟩
          have hstep : x ^ (n + 1) =
              ∑ j : Fin d, c j * x ^ ((j : ℕ) + 1) := by
            rw [pow_succ, hxn, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
          -- Split off the j = d - 1 term and replace x^d using hxd
          refine ⟨fun i =>
              (if h : (i : ℕ) > 0 then c ⟨(i : ℕ) - 1, by omega⟩ else 0) +
              c ⟨d - 1, by omega⟩ * (-(p.coeff i : A)),
            fun i => ?_, ?_⟩
          · refine S.add_mem ?_ (S.mul_mem (hc _) (S.neg_mem ?_))
            · split_ifs
              · exact hc _
              · exact S.zero_mem
            · exact Subring.subset_closure (Or.inr (by
                simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
                exact ⟨i, i.isLt, rfl⟩))
          · rw [hstep]
            have hsplit : ∑ j : Fin d, c j * x ^ ((j : ℕ) + 1) =
                (∑ i : Fin d, (if h : (i : ℕ) > 0 then c ⟨(i : ℕ) - 1, by omega⟩ else 0) *
                  x ^ (i : ℕ)) +
                c ⟨d - 1, by omega⟩ * x ^ d := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d - 1, by omega⟩ : Fin d))]
              have htop : c ⟨d - 1, by omega⟩ * x ^ (d - 1 + 1) =
                  c ⟨d - 1, by omega⟩ * x ^ d := by
                rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
              rw [htop, add_comm]
              congr 1
              rw [← Finset.add_sum_erase _ _
                (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hd0⟩ : Fin d))]
              simp only [lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
              refine Finset.sum_bij (fun j hj => (⟨(j : ℕ) + 1, by
                have hne : j ≠ ⟨d - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
                have hval : (j : ℕ) ≠ d - 1 := fun h => hne (Fin.ext h)
                have hlt : (j : ℕ) < d := j.isLt
                omega⟩ : Fin d)) ?_ ?_ ?_ ?_
              · intro j hj
                rw [Finset.mem_erase]
                exact ⟨fun h => by
                  have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
              · intro j₁ _ j₂ _ heq
                have := congrArg Fin.val heq
                exact Fin.ext (by simpa using this)
              · intro i hi
                have hne : (i : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                have hlt : (i : ℕ) < d := i.isLt
                refine ⟨⟨(i : ℕ) - 1, by omega⟩, ?_, ?_⟩
                · rw [Finset.mem_erase]
                  exact ⟨fun h => by
                    have hval := congrArg Fin.val h
                    dsimp only at hval
                    omega, Finset.mem_univ _⟩
                · exact Fin.ext (by dsimp only; omega)
              · intro j _
                simp
            rw [hsplit, hxd, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
    -- Bound x^j for j < d
    have hxj : ∃ K : ℕ, ∀ j : Fin d, (D.ϖ : A) ^ K * x ^ (j : ℕ) ∈ D.R₀ := by
      have hex : ∀ j : Fin d, ∃ k : ℕ, (D.ϖ : A) ^ k * x ^ (j : ℕ) ∈ D.R₀ :=
        fun j => D.inv_gen (x ^ (j : ℕ))
      choose kf hkf using hex
      refine ⟨Finset.univ.sup kf, fun j => ?_⟩
      have hle : kf j ≤ Finset.univ.sup kf := Finset.le_sup (Finset.mem_univ j)
      have heq : (D.ϖ : A) ^ (Finset.univ.sup kf) * x ^ (j : ℕ) =
          (D.ϖ : A) ^ (Finset.univ.sup kf - kf j) * ((D.ϖ : A) ^ (kf j) * x ^ (j : ℕ)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [heq]
      exact D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem _) (hkf j)
    rcases hxj with ⟨K, hK⟩
    refine ⟨M + K, fun n => ?_⟩
    rcases hpow n with ⟨c, hc, hxn⟩
    rw [hxn, Finset.mul_sum]
    refine D.R₀.sum_mem fun j _ => ?_
    have heq : (D.ϖ : A) ^ (M + K) * (c j * x ^ (j : ℕ)) =
        ((D.ϖ : A) ^ M * c j) * ((D.ϖ : A) ^ K * x ^ (j : ℕ)) := by
      rw [pow_add]; ring
    rw [heq]
    exact D.R₀.mul_mem (hM (c j) (hc j)) (hK j)

/-! ### Section 2: Cauchy-Sequence Completion of a Tate Ring -/

namespace TateCompletion

variable {R : Type u} [CommRing R] (D : TateData R)

/-- Cauchy sequences in `R` with respect to `D.grp m`. -/
def isCauchy (u : ℕ → R) : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, u i - u j ∈ D.grp m

lemma isCauchy_bounded {u : ℕ → R} (hu : isCauchy D u) :
    ∃ K : ℕ, ∀ i : ℕ, (D.ϖ : R) ^ K * u i ∈ D.R₀ := by
  rcases hu 0 with ⟨N, hN⟩
  have hfin : ∀ i : Fin (N + 1), ∃ k : ℕ, (D.ϖ : R) ^ k * u i ∈ D.R₀ :=
    fun i => D.inv_gen (u i)
  choose kf hkf using hfin
  let K := Finset.univ.sup kf
  refine ⟨K, fun i => ?_⟩
  by_cases hi : i ≤ N
  · let idx : Fin (N + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hle : kf idx ≤ K := Finset.le_sup (Finset.mem_univ idx)
    have heq : (D.ϖ : R) ^ K * u i =
        (D.ϖ : R) ^ (K - kf idx) * ((D.ϖ : R) ^ (kf idx) * u i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [heq]
    exact D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem _) (hkf idx)
  · have hge : i ≥ N := Nat.le_of_not_ge hi
    have hdiff : u i - u N ∈ D.R₀ := (D.mem_grp_zero_iff _).mp (hN i hge N le_rfl)
    let idxN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    have hNmem : (D.ϖ : R) ^ K * u N ∈ D.R₀ := by
      have hle : kf idxN ≤ K := Finset.le_sup (Finset.mem_univ idxN)
      have heq : (D.ϖ : R) ^ K * u N =
          (D.ϖ : R) ^ (K - kf idxN) * ((D.ϖ : R) ^ (kf idxN) * u N) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [heq]
      exact D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem _) (hkf idxN)
    have heq : (D.ϖ : R) ^ K * u i = (D.ϖ : R) ^ K * (u i - u N) + (D.ϖ : R) ^ K * u N := by
      ring
    rw [heq]
    exact D.R₀.add_mem (D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem _) hdiff) hNmem

/-- The subring of Cauchy sequences in `ℕ → R`. -/
def cauchySubring : Subring (ℕ → R) where
  carrier := {u | isCauchy D u}
  zero_mem' := fun m => ⟨0, fun _ _ _ _ => by simp [(D.grp m).zero_mem]⟩
  one_mem' := fun m => ⟨0, fun _ _ _ _ => by simp [(D.grp m).zero_mem]⟩
  neg_mem' := by
    intro u hu m
    rcases hu m with ⟨N, hN⟩
    exact ⟨N, fun i hi j hj => by
      change -u i - (-u j) ∈ D.grp m
      have : -u i - (-u j) = -(u i - u j) := by ring
      rw [this]
      exact (D.grp m).neg_mem (hN i hi j hj)⟩
  add_mem' := by
    intro u v hu hv m
    rcases hu m with ⟨N₁, hN₁⟩
    rcases hv m with ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun i hi j hj => by
      change (u i + v i) - (u j + v j) ∈ D.grp m
      have : (u i + v i) - (u j + v j) = (u i - u j) + (v i - v j) := by ring
      rw [this]
      exact (D.grp m).add_mem
        (hN₁ i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj))
        (hN₂ i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj))⟩
  mul_mem' := by
    intro u v hu hv m
    rcases isCauchy_bounded D hu with ⟨K₁, hK₁⟩
    rcases isCauchy_bounded D hv with ⟨K₂, hK₂⟩
    rcases hu (m + K₂) with ⟨N₁, hN₁⟩
    rcases hv (m + K₁) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun i hi j hj => ?_⟩
    change u i * v i - u j * v j ∈ D.grp m
    have hsplit : u i * v i - u j * v j = (u i - u j) * v i + u j * (v i - v j) := by ring
    rw [hsplit]
    refine (D.grp m).add_mem ?_ ?_
    · rcases hN₁ i (le_trans (le_max_left _ _) hi) j (le_trans (le_max_left _ _) hj) with
        ⟨a, ha, hea⟩
      refine ⟨a * ((D.ϖ : R) ^ K₂ * v i), D.R₀.mul_mem ha (hK₂ i), ?_⟩
      rw [hea, pow_add]; ring
    · rcases hN₂ i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj) with
        ⟨b, hb, heb⟩
      refine ⟨((D.ϖ : R) ^ K₁ * u j) * b, D.R₀.mul_mem (hK₁ j) hb, ?_⟩
      rw [heb, pow_add]; ring

/-- The ideal of null sequences in `cauchySubring D`. -/
def nullIdeal : Ideal (cauchySubring D) where
  carrier := {u | ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, u.1 i ∈ D.grp m}
  zero_mem' := fun m => ⟨0, fun _ _ => (D.grp m).zero_mem⟩
  add_mem' := by
    intro u v hu hv m
    rcases hu m with ⟨N₁, hN₁⟩
    rcases hv m with ⟨N₂, hN₂⟩
    exact ⟨max N₁ N₂, fun i hi =>
      (D.grp m).add_mem (hN₁ i (le_trans (le_max_left _ _) hi))
        (hN₂ i (le_trans (le_max_right _ _) hi))⟩
  smul_mem' := by
    intro c u hu m
    rcases isCauchy_bounded D c.2 with ⟨K, hK⟩
    rcases hu (m + K) with ⟨N, hN⟩
    refine ⟨N, fun i hi => ?_⟩
    rcases hN i hi with ⟨a, ha, hea⟩
    change c.1 i * u.1 i ∈ D.grp m
    refine ⟨((D.ϖ : R) ^ K * c.1 i) * a, D.R₀.mul_mem (hK i) ha, ?_⟩
    rw [hea, pow_add]; ring

/-- The completion of `(R, D)` as Cauchy sequences modulo null sequences. -/
def Completion := cauchySubring D ⧸ nullIdeal D

instance instCommRingCompletion : CommRing (Completion D) :=
  Ideal.Quotient.commRing (nullIdeal D)

def mkCompletion (u : cauchySubring D) : Completion D :=
  Ideal.Quotient.mk (nullIdeal D) u

lemma mkCompletion_surjective : Function.Surjective (mkCompletion D) :=
  Ideal.Quotient.mk_surjective

lemma mkCompletion_eq_zero_iff (u : cauchySubring D) :
    mkCompletion D u = 0 ↔ u ∈ nullIdeal D :=
  Ideal.Quotient.eq_zero_iff_mem

lemma mkCompletion_eq_iff (u v : cauchySubring D) :
    mkCompletion D u = mkCompletion D v ↔ u - v ∈ nullIdeal D :=
  Ideal.Quotient.eq

def mkCompletionHom : cauchySubring D →+* Completion D :=
  Ideal.Quotient.mk (nullIdeal D)

/-- Canonical ring homomorphism `R →+* Completion D`. -/
def toCompletion : R →+* Completion D :=
  (mkCompletionHom D).comp
    { toFun := fun r => ⟨fun _ => r, fun m => ⟨0, fun _ _ _ _ => by simp [(D.grp m).zero_mem]⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

/-- The unit `toCompletion D ϖ`. -/
def ϖHat : (Completion D)ˣ := Units.map (toCompletion D).toMonoidHom D.ϖ

lemma ϖHat_val : (ϖHat D : Completion D) = toCompletion D D.ϖ := rfl

/-- The completion `R₀^` of `R₀` inside `Completion D`. -/
def R₀Hat : Subring (Completion D) where
  carrier := {x | ∀ u : cauchySubring D, mkCompletion D u = x →
    ∃ N : ℕ, ∀ i ≥ N, u.1 i ∈ D.R₀}
  zero_mem' := by
    intro u hu
    have hnull : u ∈ nullIdeal D := (mkCompletion_eq_zero_iff D u).mp hu
    rcases hnull 0 with ⟨N, hN⟩
    exact ⟨N, fun i hi => (D.mem_grp_zero_iff _).mp (hN i hi)⟩
  one_mem' := by
    intro u hu
    have hnull : u - 1 ∈ nullIdeal D := (mkCompletion_eq_iff D u 1).mp hu
    rcases hnull 0 with ⟨N, hN⟩
    refine ⟨N, fun i hi => ?_⟩
    have hsub : u.1 i - 1 ∈ D.R₀ := (D.mem_grp_zero_iff _).mp (hN i hi)
    have : u.1 i = (u.1 i - 1) + 1 := by ring
    rw [this]
    exact D.R₀.add_mem hsub D.R₀.one_mem
  neg_mem' := by
    intro x hx u hu
    have hneg : mkCompletion D (-u) = x := by
      change (mkCompletionHom D) (-u) = x
      rw [map_neg, show mkCompletionHom D u = -x from hu, neg_neg]
    rcases hx (-u) hneg with ⟨N, hN⟩
    exact ⟨N, fun i hi => by simpa using D.R₀.neg_mem (hN i hi)⟩
  add_mem' := by
    intro x y hx hy u hu
    rcases mkCompletion_surjective D x with ⟨ux, rfl⟩
    rcases mkCompletion_surjective D y with ⟨uy, rfl⟩
    rcases hx ux rfl with ⟨N₁, hN₁⟩
    rcases hy uy rfl with ⟨N₂, hN₂⟩
    have hnull : u - (ux + uy) ∈ nullIdeal D := (mkCompletion_eq_iff D u (ux + uy)).mp (by
      change mkCompletionHom D u = mkCompletionHom D (ux + uy)
      rw [map_add]; exact hu)
    rcases hnull 0 with ⟨N₃, hN₃⟩
    refine ⟨max (max N₁ N₂) N₃, fun i hi => ?_⟩
    have hi₁ : i ≥ N₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi
    have hi₂ : i ≥ N₂ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi
    have hi₃ : i ≥ N₃ := le_trans (le_max_right _ _) hi
    have hsub : u.1 i - (ux.1 i + uy.1 i) ∈ D.R₀ := (D.mem_grp_zero_iff _).mp (hN₃ i hi₃)
    have heq : u.1 i = (u.1 i - (ux.1 i + uy.1 i)) + (ux.1 i + uy.1 i) := by ring
    rw [heq]
    exact D.R₀.add_mem hsub (D.R₀.add_mem (hN₁ i hi₁) (hN₂ i hi₂))
  mul_mem' := by
    intro x y hx hy u hu
    rcases mkCompletion_surjective D x with ⟨ux, rfl⟩
    rcases mkCompletion_surjective D y with ⟨uy, rfl⟩
    rcases hx ux rfl with ⟨N₁, hN₁⟩
    rcases hy uy rfl with ⟨N₂, hN₂⟩
    have hnull : u - ux * uy ∈ nullIdeal D := (mkCompletion_eq_iff D u (ux * uy)).mp (by
      change mkCompletionHom D u = mkCompletionHom D (ux * uy)
      rw [map_mul]; exact hu)
    rcases hnull 0 with ⟨N₃, hN₃⟩
    refine ⟨max (max N₁ N₂) N₃, fun i hi => ?_⟩
    have hi₁ : i ≥ N₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hi
    have hi₂ : i ≥ N₂ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hi
    have hi₃ : i ≥ N₃ := le_trans (le_max_right _ _) hi
    have hsub : u.1 i - ux.1 i * uy.1 i ∈ D.R₀ := (D.mem_grp_zero_iff _).mp (hN₃ i hi₃)
    have heq : u.1 i = (u.1 i - ux.1 i * uy.1 i) + ux.1 i * uy.1 i := by ring
    rw [heq]
    exact D.R₀.add_mem hsub (D.R₀.mul_mem (hN₁ i hi₁) (hN₂ i hi₂))

lemma mk_mem_R₀Hat_iff (u : cauchySubring D) :
    mkCompletion D u ∈ R₀Hat D ↔ ∃ N : ℕ, ∀ i ≥ N, u.1 i ∈ D.R₀ := by
  constructor
  · intro h; exact h u rfl
  · rintro ⟨N₁, hN₁⟩ v hv
    have hnull : v - u ∈ nullIdeal D := (mkCompletion_eq_iff D v u).mp hv
    rcases hnull 0 with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun i hi => ?_⟩
    have hsub : v.1 i - u.1 i ∈ D.R₀ :=
      (D.mem_grp_zero_iff _).mp (hN₂ i (le_trans (le_max_right _ _) hi))
    have : v.1 i = (v.1 i - u.1 i) + u.1 i := by ring
    rw [this]
    exact D.R₀.add_mem hsub (hN₁ i (le_trans (le_max_left _ _) hi))

/-- `TateData` on `Completion D`. -/
def completionData : TateData (Completion D) where
  R₀ := R₀Hat D
  ϖ := ϖHat D
  ϖ_mem := by
    rw [ϖHat_val]
    change mkCompletion D _ ∈ R₀Hat D
    rw [mk_mem_R₀Hat_iff]
    exact ⟨0, fun _ _ => D.ϖ_mem⟩
  inv_gen := by
    intro x
    rcases mkCompletion_surjective D x with ⟨u, rfl⟩
    rcases isCauchy_bounded D u.2 with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    have heq : (ϖHat D : Completion D) ^ K * mkCompletion D u =
        mkCompletion D
          (⟨fun _ => (D.ϖ : R) ^ K, fun m => ⟨0, fun _ _ _ _ => by
            simp [(D.grp m).zero_mem]⟩⟩ * u) := by
      change (toCompletion D D.ϖ) ^ K * mkCompletionHom D u = mkCompletionHom D (_ * u)
      rw [map_mul, ← map_pow]
      rfl
    rw [heq, mk_mem_R₀Hat_iff]
    exact ⟨0, fun i _ => hK i⟩

lemma mk_mem_completionGrp_iff (m : ℕ) (u : cauchySubring D) :
    mkCompletion D u ∈ (completionData D).grp m ↔
      ∃ N : ℕ, ∀ i ≥ N, u.1 i ∈ D.grp m := by
  rw [(completionData D).mem_grp_iff_inv]
  have heq : (((completionData D).ϖ⁻¹ : (Completion D)ˣ) : Completion D) ^ m *
      mkCompletion D u =
      mkCompletion D
        (⟨fun _ => ((D.ϖ⁻¹ : Rˣ) : R) ^ m, fun k => ⟨0, fun _ _ _ _ => by
          simp [(D.grp k).zero_mem]⟩⟩ * u) := by
    change _ * mkCompletionHom D u = mkCompletionHom D (_ * u)
    rw [map_mul]
    have hpow : (((completionData D).ϖ⁻¹ : (Completion D)ˣ) : Completion D) ^ m =
        toCompletion D (((D.ϖ⁻¹ : Rˣ) : R) ^ m) := by
      rw [map_pow]; rfl
    rw [hpow]; rfl
  rw [heq, show (completionData D).R₀ = R₀Hat D from rfl, mk_mem_R₀Hat_iff]
  simp_rw [D.mem_grp_iff_inv]
  rfl

lemma toCompletion_mem_grp_iff (m : ℕ) (r : R) :
    toCompletion D r ∈ (completionData D).grp m ↔ r ∈ D.grp m := by
  change mkCompletion D _ ∈ (completionData D).grp m ↔ _
  rw [mk_mem_completionGrp_iff]
  constructor
  · rintro ⟨N, hN⟩; exact hN N le_rfl
  · intro h; exact ⟨0, fun _ _ => h⟩

lemma toCompletion_continuous :
    @Continuous R (Completion D) D.topology (completionData D).topology (toCompletion D) := by
  let _ : TopologicalSpace R := D.topology
  let _ : TopologicalSpace (Completion D) := (completionData D).topology
  have _ : IsTopologicalRing R := D.isTopologicalRing
  have _ : IsTopologicalRing (Completion D) := (completionData D).isTopologicalRing
  refine continuous_of_continuousAt_zero (toCompletion D).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, (completionData D).hasBasis_nhds_zero.tendsto_right_iff]
  intro m _
  filter_upwards [D.hasBasis_nhds_zero.mem_of_mem (i := m) trivial] with r hr
  exact (toCompletion_mem_grp_iff D m r).mpr hr

lemma exists_approx_of_mk (u : cauchySubring D) (m : ℕ) :
    ∃ r : R, mkCompletion D u - toCompletion D r ∈ (completionData D).grp m := by
  rcases u.2 m with ⟨N, hN⟩
  refine ⟨u.1 N, ?_⟩
  change mkCompletionHom D u - mkCompletionHom D _ ∈ _
  rw [← map_sub]
  exact (mk_mem_completionGrp_iff D m _).mpr ⟨N, fun i hi => hN i hi N le_rfl⟩

lemma exists_approx_of_mem_R₀Hat {x : Completion D} (hx : x ∈ R₀Hat D) (m : ℕ) :
    ∃ r ∈ D.R₀, x - toCompletion D r ∈ (completionData D).grp m := by
  rcases mkCompletion_surjective D x with ⟨u, rfl⟩
  rcases (mk_mem_R₀Hat_iff D u).mp hx with ⟨N₁, hN₁⟩
  rcases u.2 m with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  refine ⟨u.1 N, hN₁ N (le_max_left _ _), ?_⟩
  change mkCompletionHom D u - mkCompletionHom D _ ∈ _
  rw [← map_sub]
  exact (mk_mem_completionGrp_iff D m _).mpr
    ⟨N, fun i hi => hN₂ i (le_trans (le_max_right _ _) hi) N (le_max_right _ _)⟩

lemma isCompleteTateRing :
    @IsCompleteTateRing (Completion D) _ (completionData D).topology := by
  let _ : TopologicalSpace (Completion D) := (completionData D).topology
  refine ⟨(completionData D).isTateRing, ?_, ?_⟩
  · rw [(completionData D).t2Space_iff]
    intro x hx
    rcases mkCompletion_surjective D x with ⟨u, rfl⟩
    rw [mkCompletion_eq_zero_iff]
    intro m
    exact (mk_mem_completionGrp_iff D m u).mp (hx m)
  · intro seq hseq
    have hM : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, seq m - seq n ∈ (completionData D).grp k := by
      intro k
      exact hseq _ ((completionData D).hasBasis_nhds_zero.mem_of_mem (i := k) trivial)
    choose Nf hNf using hM
    let idx : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup Nf
    have hidx_ge : ∀ k : ℕ, Nf k ≤ idx k := fun k =>
      Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hidx_mono : ∀ {k l : ℕ}, k ≤ l → idx k ≤ idx l := fun h =>
      Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
    have happrox : ∀ k : ℕ, ∃ r : R, seq (idx k) - toCompletion D r ∈ (completionData D).grp k := by
      intro k
      rcases mkCompletion_surjective D (seq (idx k)) with ⟨u, hu⟩
      rw [← hu]
      exact exists_approx_of_mk D u k
    choose r hr using happrox
    have hrcauchy : isCauchy D r := by
      intro m
      refine ⟨m, fun i hi j hj => ?_⟩
      rw [← toCompletion_mem_grp_iff D m, map_sub]
      have h1 : toCompletion D (r i) - seq (idx i) ∈ (completionData D).grp m := by
        have := ((completionData D).grp i).neg_mem (hr i)
        simpa using (completionData D).grp_antitone hi this
      have h2 : seq (idx i) - seq (idx j) ∈ (completionData D).grp m :=
        hNf m (idx i) (le_trans (hidx_ge m) (hidx_mono hi))
          (idx j) (le_trans (hidx_ge m) (hidx_mono hj))
      have h3 : seq (idx j) - toCompletion D (r j) ∈ (completionData D).grp m :=
        (completionData D).grp_antitone hj (hr j)
      have heq : toCompletion D (r i) - toCompletion D (r j) =
          (toCompletion D (r i) - seq (idx i)) + (seq (idx i) - seq (idx j)) +
            (seq (idx j) - toCompletion D (r j)) := by ring
      rw [heq]
      exact ((completionData D).grp m).add_mem (((completionData D).grp m).add_mem h1 h2) h3
    let L : Completion D := mkCompletion D ⟨r, hrcauchy⟩
    refine ⟨L, ?_⟩
    rw [(completionData D).tendsto_iff]
    intro m
    refine ⟨idx m, fun n hn => ?_⟩
    have h1 : seq n - seq (idx m) ∈ (completionData D).grp m :=
      hNf m n (le_trans (hidx_ge m) hn) (idx m) (hidx_ge m)
    have h2 : seq (idx m) - toCompletion D (r m) ∈ (completionData D).grp m := hr m
    have h3 : toCompletion D (r m) - L ∈ (completionData D).grp m := by
      change mkCompletionHom D _ - mkCompletionHom D _ ∈ _
      rw [← map_sub]
      refine (mk_mem_completionGrp_iff D m _).mpr ?_
      rcases hrcauchy m with ⟨N, hN⟩
      refine ⟨max m N, fun i hi => ?_⟩
      have : r m - r i ∈ D.grp m := by
        rw [← toCompletion_mem_grp_iff D m, map_sub]
        have ha : toCompletion D (r m) - seq (idx m) ∈ (completionData D).grp m := by
          simpa using ((completionData D).grp m).neg_mem (hr m)
        have hb : seq (idx m) - seq (idx i) ∈ (completionData D).grp m :=
          hNf m (idx m) (hidx_ge m) (idx i)
            (le_trans (hidx_ge m) (hidx_mono (le_trans (le_max_left _ _) hi)))
        have hc : seq (idx i) - toCompletion D (r i) ∈ (completionData D).grp m :=
          (completionData D).grp_antitone (le_trans (le_max_left _ _) hi) (hr i)
        have heq : toCompletion D (r m) - toCompletion D (r i) =
            (toCompletion D (r m) - seq (idx m)) + (seq (idx m) - seq (idx i)) +
              (seq (idx i) - toCompletion D (r i)) := by ring
        rw [heq]
        exact ((completionData D).grp m).add_mem (((completionData D).grp m).add_mem ha hb) hc
      exact this
    have heq : seq n - L =
        (seq n - seq (idx m)) + (seq (idx m) - toCompletion D (r m)) +
          (toCompletion D (r m) - L) := by ring
    rw [heq]
    exact ((completionData D).grp m).add_mem (((completionData D).grp m).add_mem h1 h2) h3

/-- Universal property of `Completion D`: any continuous ring hom `ψ : R →+* C` into a complete
Hausdorff Tate ring `C` extends uniquely to a continuous ring hom `Completion D →+* C`. -/
lemma universal_property {C : Type v} [CommRing C] [TopologicalSpace C]
    (hC : IsCompleteTateRing C) (ψ : R →+* C)
    (hψ : @Continuous R C D.topology _ ψ) :
    ∃! χ : Completion D →+* C,
      @Continuous (Completion D) C (completionData D).topology _ χ ∧
      χ.comp (toCompletion D) = ψ := by
  let _ : TopologicalSpace R := D.topology
  have _ : IsTopologicalRing R := D.isTopologicalRing
  have _ : IsTopologicalRing C := hC.1.1
  have _ : T2Space C := hC.2.1
  have hpre_zero : ∀ U ∈ nhds (0 : C), ψ ⁻¹' U ∈ nhds (0 : R) := by
    intro U hU
    have hca : ContinuousAt ψ (0 : R) := hψ.continuousAt
    rw [ContinuousAt, map_zero] at hca
    exact hca hU
  have hlim_ex : ∀ u : cauchySubring D, ∃ L : C, Tendsto (fun i => ψ (u.1 i)) atTop (nhds L) := by
    intro u
    apply hC.2.2
    intro U hU
    rcases D.hasBasis_nhds_zero.mem_iff.mp (hpre_zero U hU) with ⟨m, -, hm⟩
    rcases u.2 m with ⟨N, hN⟩
    exact ⟨N, fun i hi j hj => by rw [← map_sub]; exact hm (hN i hi j hj)⟩
  choose limF hlimF using hlim_ex
  have hlim_null : ∀ u : cauchySubring D, u ∈ nullIdeal D → limF u = 0 := by
    intro u hu
    have h0 : Tendsto (fun i => ψ (u.1 i)) atTop (nhds (0 : C)) := by
      rw [Filter.tendsto_def]
      intro U hU
      rcases D.hasBasis_nhds_zero.mem_iff.mp (hpre_zero U hU) with ⟨m, -, hm⟩
      rcases hu m with ⟨N, hN⟩
      exact Filter.mem_atTop_sets.mpr ⟨N, fun i hi => hm (hN i hi)⟩
    exact tendsto_nhds_unique (hlimF u) h0
  let φ₀ : cauchySubring D →+* C :=
    { toFun := limF
      map_one' := tendsto_nhds_unique (hlimF 1) (by simp)
      map_zero' := tendsto_nhds_unique (hlimF 0) (by simp)
      map_add' := fun u v =>
        tendsto_nhds_unique (hlimF (u + v)) (by
          have := (hlimF u).add (hlimF v)
          simpa [map_add] using this)
      map_mul' := fun u v =>
        tendsto_nhds_unique (hlimF (u * v)) (by
          have := (hlimF u).mul (hlimF v)
          simpa [map_mul] using this) }
  let χ : Completion D →+* C := Ideal.Quotient.lift (nullIdeal D) φ₀ hlim_null
  have hχ_comp : χ.comp (toCompletion D) = ψ := by
    ext r
    exact tendsto_nhds_unique (hlimF _) (by simp)
  have hχ_cont : @Continuous (Completion D) C (completionData D).topology _ χ := by
    let _ : TopologicalSpace (Completion D) := (completionData D).topology
    have _ : IsTopologicalRing (Completion D) := (completionData D).isTopologicalRing
    refine continuous_of_continuousAt_zero χ.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    rcases isTateRing_toData hC.1 with ⟨DC, hDC⟩
    have hbasC := (hDC 0).2
    rw [hbasC.tendsto_right_iff]
    intro k _
    rcases D.hasBasis_nhds_zero.mem_iff.mp (hpre_zero _ (hbasC.mem_of_mem (i := k) trivial)) with
      ⟨m, -, hm⟩
    filter_upwards [(completionData D).hasBasis_nhds_zero.mem_of_mem (i := m) trivial] with x hx
    rcases mkCompletion_surjective D x with ⟨u, rfl⟩
    rcases (mk_mem_completionGrp_iff D m u).mp hx with ⟨N, hN⟩
    have hclosed : IsClosed (DC.grp k : Set C) := by
      have hopen : IsOpen (DC.grp k : Set C) :=
        AddSubgroup.isOpen_of_mem_nhds (DC.grp k) (hbasC.mem_of_mem (i := k) trivial)
      exact AddSubgroup.isClosed_of_isOpen (DC.grp k) hopen
    exact hclosed.mem_of_tendsto (hlimF u)
      (Filter.eventually_atTop.mpr ⟨N, fun i hi => hm (hN i hi)⟩)
  refine ⟨χ, ⟨hχ_cont, hχ_comp⟩, ?_⟩
  intro χ' ⟨hχ'_cont, hχ'_comp⟩
  refine RingHom.ext fun x => ?_
  rcases mkCompletion_surjective D x with ⟨u, rfl⟩
  have htend : @Tendsto ℕ (Completion D) (fun i => toCompletion D (u.1 i)) atTop
      (@nhds (Completion D) (completionData D).topology (mkCompletion D u)) := by
    rw [(completionData D).tendsto_iff]
    intro m
    rcases u.2 m with ⟨N, hN⟩
    refine ⟨N, fun i hi => ?_⟩
    change mkCompletionHom D _ - mkCompletionHom D u ∈ _
    rw [← map_sub]
    exact (mk_mem_completionGrp_iff D m _).mpr ⟨N, fun j hj => hN i hi j hj⟩
  have h1 : Tendsto (fun i => χ (toCompletion D (u.1 i))) atTop
      (nhds (χ (mkCompletion D u))) :=
    (@Continuous.tendsto (Completion D) C (completionData D).topology _ χ hχ_cont
      (mkCompletion D u)).comp htend
  have h2 : Tendsto (fun i => χ' (toCompletion D (u.1 i))) atTop
      (nhds (χ' (mkCompletion D u))) :=
    (@Continuous.tendsto (Completion D) C (completionData D).topology _ χ' hχ'_cont
      (mkCompletion D u)).comp htend
  have heq_fun :
      (fun i => χ' (toCompletion D (u.1 i))) = (fun i => χ (toCompletion D (u.1 i))) := by
    funext i
    have a1 := RingHom.congr_fun hχ'_comp (u.1 i)
    have a2 := RingHom.congr_fun hχ_comp (u.1 i)
    simpa [RingHom.comp_apply] using a1.trans a2.symm
  rw [heq_fun] at h2
  exact tendsto_nhds_unique h2 h1

end TateCompletion

end MO344770Proof

namespace MO344770Proof

open OMA.S_mo_344770 Filter Topology

/-! ### Section 3: Rational Localization Construction & Universal Property -/

/-- Boundedness of the subring generated by a bounded subring and a finite set of power-bounded
elements in a Tate ring. -/
lemma bounded_subring_closure_union_finite {C : Type u} [CommRing C] [TopologicalSpace C]
    (DC : TateData C)
    (hbasC : HasBasis (nhds (0 : C)) (fun _ : ℕ => True) (fun m => (DC.grp m : Set C)))
    {S₀ : Subring C} (hS₀ : ∃ M : ℕ, ∀ y ∈ S₀, (DC.ϖ : C) ^ M * y ∈ DC.R₀)
    {F : Set C} (hF_fin : F.Finite) (hF_pb : F ⊆ powerBoundedSet C) :
    ∃ M : ℕ, ∀ y ∈ Subring.closure ((S₀ : Set C) ∪ F), (DC.ϖ : C) ^ M * y ∈ DC.R₀ := by
  classical
  have hfinset : ∀ (s : Finset C), (s : Set C) ⊆ powerBoundedSet C →
      ∃ M : ℕ, ∀ y ∈ Subring.closure ((S₀ : Set C) ∪ (s : Set C)), (DC.ϖ : C) ^ M * y ∈ DC.R₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rcases hS₀ with ⟨M, hM⟩
      refine ⟨M, fun y hy => ?_⟩
      rw [Finset.coe_empty, Set.union_empty, Subring.closure_eq] at hy
      exact hM y hy
    | @insert c s hc_not ih =>
      intro hcs_pb
      have hs_pb : (s : Set C) ⊆ powerBoundedSet C := fun x hx =>
        hcs_pb (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
      have hc_pb : c ∈ powerBoundedSet C :=
        hcs_pb (Finset.mem_coe.mpr (Finset.mem_insert_self c s))
      rcases ih hs_pb with ⟨M, hM⟩
      rcases (mem_powerBoundedSet_iff_of_basis DC hbasC c).mp hc_pb with ⟨Nc, hNc⟩
      set S₁ : Subring C := Subring.closure ((S₀ : Set C) ∪ (s : Set C))
      let T : Subring C :=
        { carrier := {y : C | ∃ n : ℕ, ∃ f : Fin n → C, ∃ e : Fin n → ℕ,
            (∀ j, f j ∈ S₁) ∧ y = ∑ j : Fin n, f j * c ^ (e j)}
          zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
          one_mem' := ⟨1, fun _ => 1, fun _ => 0, fun _ => S₁.one_mem, by simp⟩
          neg_mem' := by
            rintro _ ⟨n, f, e, hf, rfl⟩
            exact ⟨n, fun j => -f j, e, fun j => S₁.neg_mem (hf j), by
              simp [Finset.sum_neg_distrib]⟩
          add_mem' := by
            rintro _ _ ⟨n₁, f₁, e₁, hf₁, rfl⟩ ⟨n₂, f₂, e₂, hf₂, rfl⟩
            refine ⟨n₁ + n₂, Fin.append f₁ f₂, Fin.append e₁ e₂, ?_, ?_⟩
            · intro j
              exact Fin.addCases (fun i => by simpa using hf₁ i)
                (fun i => by simpa using hf₂ i) j
            · rw [Fin.sum_univ_add]
              simp [Fin.append_left, Fin.append_right]
          mul_mem' := by
            rintro _ _ ⟨n₁, f₁, e₁, hf₁, rfl⟩ ⟨n₂, f₂, e₂, hf₂, rfl⟩
            let eqv := finProdFinEquiv (m := n₁) (n := n₂)
            refine ⟨n₁ * n₂, fun j => f₁ (eqv.symm j).1 * f₂ (eqv.symm j).2,
              fun j => e₁ (eqv.symm j).1 + e₂ (eqv.symm j).2,
              fun j => S₁.mul_mem (hf₁ _) (hf₂ _), ?_⟩
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
            refine (Equiv.sum_comp eqv.symm _).symm.trans ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [pow_add]; ring }
      have hsub : Subring.closure ((S₀ : Set C) ∪ (insert c s : Finset C)) ≤ T := by
        rw [Subring.closure_le]
        rintro z (hz | hz)
        · exact ⟨1, fun _ => z, fun _ => 0, fun _ => Subring.subset_closure (Or.inl hz), by simp⟩
        · rw [Finset.coe_insert] at hz
          rcases hz with rfl | hz
          · exact ⟨1, fun _ => 1, fun _ => 1, fun _ => S₁.one_mem, by simp⟩
          · exact ⟨1, fun _ => z, fun _ => 0, fun _ => Subring.subset_closure (Or.inr hz), by simp⟩
      refine ⟨M + Nc, fun y hy => ?_⟩
      rcases hsub hy with ⟨n, f, e, hf, rfl⟩
      rw [Finset.mul_sum]
      refine DC.R₀.sum_mem fun j _ => ?_
      have heq : (DC.ϖ : C) ^ (M + Nc) * (f j * c ^ e j) =
          ((DC.ϖ : C) ^ M * f j) * ((DC.ϖ : C) ^ Nc * c ^ e j) := by
        rw [pow_add]; ring
      rw [heq]
      exact DC.R₀.mul_mem (hM (f j) (hf j)) (hNc (e j))
  have hcoe : (hF_fin.toFinset : Set C) = F := hF_fin.coe_toFinset
  rw [← hcoe]
  exact hfinset hF_fin.toFinset (by rwa [hcoe])

/-- A continuous ring hom from a Tate ring `A` to a Tate ring `C` sends `D.R₀` into a bounded
subset of `C` and sends `D.ϖ^n` to `0`. -/
lemma continuous_hom_tate_bounds {A : Type u} [CommRing A] [TopologicalSpace A]
    (D : TateData A)
    (hbasA : HasBasis (nhds (0 : A)) (fun _ : ℕ => True) (fun m => (D.grp m : Set A)))
    {C : Type v} [CommRing C] [TopologicalSpace C]
    (DC : TateData C)
    (hbasC : HasBasis (nhds (0 : C)) (fun _ : ℕ => True) (fun m => (DC.grp m : Set C)))
    (ψ : A →+* C) (hψ : Continuous ψ) :
    (∃ M : ℕ, ∀ a ∈ D.R₀, (DC.ϖ : C) ^ M * ψ a ∈ DC.R₀) ∧
    (∀ k : ℕ, ∃ n : ℕ, ψ ((D.ϖ : A) ^ n) ∈ DC.grp k) := by
  have hpre : ∀ k : ℕ, ∃ m : ℕ, ∀ x ∈ D.grp m, ψ x ∈ DC.grp k := by
    intro k
    have hca : ContinuousAt ψ (0 : A) := hψ.continuousAt
    rw [ContinuousAt, map_zero] at hca
    have hmem : ψ ⁻¹' (DC.grp k : Set C) ∈ nhds (0 : A) :=
      hca (hbasC.mem_of_mem (i := k) trivial)
    rcases hbasA.mem_iff.mp hmem with ⟨m, -, hm⟩
    exact ⟨m, fun x hx => hm hx⟩
  constructor
  · rcases hpre 0 with ⟨m, hm⟩
    obtain ⟨r, hr⟩ := DC.inv_gen (ψ (((D.ϖ⁻¹ : Aˣ) : A) ^ m))
    refine ⟨r, fun a ha => ?_⟩
    have h1 : ψ ((D.ϖ : A) ^ m * a) ∈ DC.R₀ :=
      (DC.mem_grp_zero_iff _).mp (hm _ ⟨a, ha, rfl⟩)
    have heq : (DC.ϖ : C) ^ r * ψ a =
        ((DC.ϖ : C) ^ r * ψ (((D.ϖ⁻¹ : Aˣ) : A) ^ m)) * ψ ((D.ϖ : A) ^ m * a) := by
      rw [mul_assoc, ← map_mul, ← mul_assoc, ← mul_pow]
      simp
    rw [heq]
    exact DC.R₀.mul_mem hr h1
  · intro k
    rcases hpre k with ⟨m, hm⟩
    exact ⟨m, hm _ (D.pow_varpi_mem_grp m)⟩

/-- Construct `TateData` on `Localization.Away s` for a rational subset `(T, s)` with
`Ideal.span T = ⊤`. -/
noncomputable def ratLocPreData {A : Type u} [CommRing A] (D : TateData A)
    (T : Set A) (s : A) (hspan : Ideal.span T = ⊤) : TateData (Localization.Away s) :=
  let L := Localization.Away s
  let locMap : A →+* L := algebraMap A L
  let invS : L := IsLocalization.Away.invSelf s
  let R₀ : Subring L :=
    Subring.closure (locMap '' (D.R₀ : Set A) ∪ (fun t => locMap t * invS) '' T)
  let ϖL : Lˣ := Units.map locMap.toMonoidHom D.ϖ
  { R₀ := R₀
    ϖ := ϖL
    ϖ_mem := Subring.subset_closure (Or.inl ⟨D.ϖ, D.ϖ_mem, rfl⟩)
    inv_gen := by
      -- First prove ∃ k, ϖL^k * invS ∈ R₀ using Ideal.span T = ⊤
      have h1 : (1 : A) ∈ Ideal.span T := by rw [hspan]; trivial
      rcases Submodule.mem_span_set.mp h1 with ⟨c, hc_supp, hc_sum⟩
      have hfin : ∀ t : c.support, ∃ k : ℕ, (D.ϖ : A) ^ k * c t.1 ∈ D.R₀ :=
        fun t => D.inv_gen (c t.1)
      choose kf hkf using hfin
      let K := Finset.univ.sup kf
      have hinvS : (ϖL : L) ^ K * invS ∈ R₀ := by
        have hsumA : ∑ t ∈ c.support, c t * t = (1 : A) := by
          simpa [Finsupp.sum, smul_eq_mul] using hc_sum
        have hsumL : (ϖL : L) ^ K * invS =
            ∑ t ∈ c.support, locMap ((D.ϖ : A) ^ K * c t) * (locMap t * invS) := by
          have hmul : ∑ t ∈ c.support, locMap ((D.ϖ : A) ^ K * c t) * (locMap t * invS) =
              locMap ((D.ϖ : A) ^ K * ∑ t ∈ c.support, c t * t) * invS := by
            rw [Finset.mul_sum, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [map_mul]
            ring
          rw [hmul, hsumA, mul_one]
          simp [ϖL, map_pow]
        rw [hsumL]
        refine R₀.sum_mem fun t ht => ?_
        have hle : kf ⟨t, ht⟩ ≤ K := Finset.le_sup (Finset.mem_univ (⟨t, ht⟩ : c.support))
        have hc_mem : (D.ϖ : A) ^ K * c t ∈ D.R₀ := by
          have heq : (D.ϖ : A) ^ K * c t =
              (D.ϖ : A) ^ (K - kf ⟨t, ht⟩) * ((D.ϖ : A) ^ (kf ⟨t, ht⟩) * c t) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
          rw [heq]
          exact D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem _) (hkf ⟨t, ht⟩)
        exact R₀.mul_mem (Subring.subset_closure (Or.inl ⟨_, hc_mem, rfl⟩))
          (Subring.subset_closure (Or.inr ⟨t, hc_supp ht, rfl⟩))
      intro x
      rcases IsLocalization.Away.surj s x with ⟨d, a, hxd⟩
      obtain ⟨m, hm⟩ := D.inv_gen a
      refine ⟨m + d * K, ?_⟩
      have hx_eq : x = locMap a * invS ^ d := by
        have hsinv : locMap s * invS = 1 := IsLocalization.Away.mul_invSelf s
        calc x = x * (locMap s * invS) ^ d := by rw [hsinv, one_pow, mul_one]
          _ = (x * locMap s ^ d) * invS ^ d := by rw [mul_pow]; ring
          _ = locMap a * invS ^ d := by rw [hxd]
      rw [hx_eq]
      have hϖ_eq : (ϖL : L) = locMap (D.ϖ : A) := rfl
      have heq : (ϖL : L) ^ (m + d * K) * (locMap a * invS ^ d) =
          locMap ((D.ϖ : A) ^ m * a) * ((ϖL : L) ^ K * invS) ^ d := by
        rw [hϖ_eq, pow_add, mul_pow, ← pow_mul, mul_comm K d, map_mul, map_pow]
        ring
      rw [heq]
      exact R₀.mul_mem (Subring.subset_closure (Or.inl ⟨_, hm, rfl⟩)) (R₀.pow_mem hinvS d) }

/-- Given `TateData A` and a ring of integral elements `Aplus`, we can shrink the ring of
definition to `D.R₀ ⊓ Aplus` without changing the topology. -/
lemma exists_tateData_le_Aplus {A : Type u} [CommRing A] [TopologicalSpace A]
    (hA : IsTateRing A) (Aplus : Subring A) (hAplus : IsRingOfIntegralElements A Aplus) :
    ∃ D : TateData A,
      D.R₀ ≤ Aplus ∧
      HasBasis (nhds (0 : A)) (fun _ : ℕ => True) (fun m => (D.grp m : Set A)) := by
  rcases isTateRing_toData hA with ⟨D, hD⟩
  have hbas := (hD 0).2
  have hopen : (Aplus : Set A) ∈ nhds (0 : A) := hAplus.1.mem_nhds Aplus.zero_mem
  rcases hbas.mem_iff.mp hopen with ⟨k, -, hk⟩
  -- Prove D.ϖ ∈ Aplus using integral closure: D.ϖ ^ (k + 1) ∈ D.grp k ⊆ Aplus!
  have hϖ_pow : (D.ϖ : A) ^ (k + 1) ∈ Aplus :=
    hk (D.grp_antitone (Nat.le_succ k) (D.pow_varpi_mem_grp (k + 1)))
  have hϖ_mem : (D.ϖ : A) ∈ Aplus := by
    apply hAplus.2.2 (D.ϖ : A)
    refine ⟨Polynomial.X ^ (k + 1) - Polynomial.C ⟨(D.ϖ : A) ^ (k + 1), hϖ_pow⟩, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (Nat.succ_ne_zero k)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      exact sub_self _
  let D' : TateData A :=
    { R₀ := D.R₀ ⊓ Aplus
      ϖ := D.ϖ
      ϖ_mem := ⟨D.ϖ_mem, hϖ_mem⟩
      inv_gen := fun x => by
        obtain ⟨m, hm⟩ := D.inv_gen x
        refine ⟨k + m, ?_⟩
        have hmem_k : (D.ϖ : A) ^ (k + m) * x ∈ D.grp k := by
          refine ⟨(D.ϖ : A) ^ m * x, hm, ?_⟩
          rw [pow_add, mul_assoc]
        exact ⟨D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem k) hm |> fun h => by
          simpa [pow_add, mul_assoc] using h, hk hmem_k⟩ }
  refine ⟨D', inf_le_right, ?_⟩
  refine ⟨fun U => ?_⟩
  rw [hbas.mem_iff]
  constructor
  · rintro ⟨m, -, hm⟩
    refine ⟨m, trivial, fun x hx => hm ?_⟩
    rcases hx with ⟨a, ha, rfl⟩
    exact ⟨a, ha.1, rfl⟩
  · rintro ⟨m, -, hm⟩
    refine ⟨m + k, trivial, fun x hx => hm ?_⟩
    rcases hx with ⟨a, ha, rfl⟩
    have ha' : (D.ϖ : A) ^ k * a ∈ D'.R₀ :=
      ⟨D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem k) ha, hk ⟨a, ha, rfl⟩⟩
    refine ⟨(D.ϖ : A) ^ k * a, ha', ?_⟩
    rw [pow_add, mul_assoc]

/-- Integral closure of a subring `S` in `B`, packaged as a `Subring B`. -/
def integralClosureSubring {B : Type u} [CommRing B] (S : Subring B) : Subring B :=
  (integralClosure S B).toSubring

lemma mem_integralClosureSubring_of_mem {B : Type u} [CommRing B] {S : Subring B}
    {x : B} (hx : x ∈ S) : x ∈ integralClosureSubring S :=
  algebraMap_mem (integralClosure S B) ⟨x, hx⟩

lemma mem_integralClosureSubring_exists_rel {B : Type u} [CommRing B] (S : Subring B) {x : B}
    (hx : x ∈ integralClosureSubring S) :
    (1 : B) = 0 ∨
    ∃ (deg : ℕ) (b : ℕ → B), 0 < deg ∧ (∀ i, b i ∈ S) ∧
      x ^ deg + ∑ i ∈ Finset.range deg, b i * x ^ i = 0 := by
  rcases hx with ⟨P, hP_monic, hP_eval⟩
  by_cases h0 : P.natDegree = 0
  · left
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic h0
    rw [hP1, Polynomial.eval₂_one] at hP_eval
    exact hP_eval
  · right
    refine ⟨P.natDegree, fun i => (P.coeff i : B), Nat.pos_of_ne_zero h0,
      fun i => (P.coeff i).2, ?_⟩
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree,
      map_one, one_mul, add_comm] at hP_eval
    exact hP_eval

/-- Abstract helper: the integral closure in a Tate ring `B` of an open subring `Splus ⊆ B°`
is a ring of integral elements of `B`. -/
lemma isRingOfIntegralElements_integralClosure {B : Type u} [CommRing B] [TopologicalSpace B]
    (DB : TateData B)
    (hTR : IsTopologicalRing B)
    (hbasB : HasBasis (nhds (0 : B)) (fun _ : ℕ => True) (fun m => (DB.grp m : Set B)))
    (Splus : Subring B) (hR₀ : DB.R₀ ≤ Splus) (hpb : (Splus : Set B) ⊆ powerBoundedSet B) :
    IsRingOfIntegralElements B (integralClosureSubring Splus) := by
  have hTate : IsTateRing B := ⟨hTR, DB.R₀, DB.ϖ, DB.ϖ_mem, hbasB⟩
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (DB.R₀ : Set B) ∈ nhds (0 : B) := by
      rw [← DB.grp_zero_eq]
      exact hbasB.mem_of_mem (i := 0) trivial
    have hsub : (DB.R₀ : Set B) ⊆ (integralClosureSubring Splus : Set B) := fun x hx =>
      mem_integralClosureSubring_of_mem (hR₀ hx)
    exact AddSubgroup.isOpen_of_mem_nhds (integralClosureSubring Splus).toAddSubgroup
      (Filter.mem_of_superset h0 hsub)
  · intro x hx
    have hpb_ic := (isRingOfIntegralElements_powerBounded hTate).2.2
    have hx_int : IsIntegral (powerBoundedSubring hTate) x := by
      rcases hx with ⟨p, hp, hpx⟩
      let incl : Splus →+* powerBoundedSubring hTate := Subring.inclusion hpb
      refine ⟨p.map incl, hp.map incl, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hpx
    exact hpb_ic x hx_int
  · intro x hx
    have hx' : IsIntegral (integralClosure Splus B) x := hx
    exact isIntegral_trans (R := Splus) (A := integralClosure Splus B) (B := B) x hx'

/-- Abstract helper: any ring hom `χ : B →+* C` mapping `Splus` into an integrally closed subring
`Cplus` maps `integralClosureSubring Splus` into `Cplus`. -/
lemma map_integralClosure_subset {B : Type u} [CommRing B] {C : Type v} [CommRing C]
    (Splus : Subring B) (Cplus : Subring C) (hC_ic : ∀ x : C, IsIntegral Cplus x → x ∈ Cplus)
    (χ : B →+* C) (hχS : ∀ b ∈ Splus, χ b ∈ Cplus) :
    ∀ b ∈ integralClosureSubring Splus, χ b ∈ Cplus := by
  intro b hb
  rcases hb with ⟨p, hp, hpb⟩
  let mapS : Splus →+* Cplus :=
    (χ.comp Splus.subtype).codRestrict Cplus (fun x => hχS x.1 x.2)
  have hint : IsIntegral Cplus (χ b) := by
    refine ⟨p.map mapS, hp.map mapS, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap Cplus C).comp mapS = χ.comp (algebraMap Splus B) := rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hpb, map_zero]
  exact hC_ic (χ b) hint

/-- Canonical rational localization constructed as the completion of `Localization.Away s`. -/
lemma canonical_isRationalLoc {A : Type u} [CommRing A] [TopologicalSpace A]
    (hA : IsTateRing A) (Aplus : Subring A) (hAplus : IsRingOfIntegralElements A Aplus)
    (D : TateData A) (hDR₀_le : D.R₀ ≤ Aplus)
    (hbasA : HasBasis (nhds (0 : A)) (fun _ : ℕ => True) (fun m => (D.grp m : Set A)))
    (T : Set A) (s : A) (hT : T.Finite) (hspan : Ideal.span T = ⊤) :
    let L := Localization.Away s
    let DL : TateData L := ratLocPreData D T s hspan
    let B := TateCompletion.Completion DL
    let DB : TateData B := TateCompletion.completionData DL
    let _ : TopologicalSpace B := DB.topology
    let ι : L →+* B := TateCompletion.toCompletion DL
    let Rplus : Subring L :=
      Subring.closure (algebraMap A L '' (Aplus : Set A) ∪
        (fun t => algebraMap A L t * IsLocalization.Away.invSelf s) '' T)
    let Splus : Subring B := DB.R₀ ⊔ Subring.map ι Rplus
    IsRationalLoc A Aplus T s B (integralClosureSubring Splus) (ι.comp (algebraMap A L)) := by
  classical
  have _ : IsTopologicalRing A := hA.1
  let L := Localization.Away s
  let locMap : A →+* L := algebraMap A L
  let invS : L := IsLocalization.Away.invSelf s
  let DL : TateData L := ratLocPreData D T s hspan
  let B := TateCompletion.Completion DL
  let DB : TateData B := TateCompletion.completionData DL
  let _ : TopologicalSpace B := DB.topology
  have _ : IsTopologicalRing B := DB.isTopologicalRing
  have hBcomp : IsCompleteTateRing B := TateCompletion.isCompleteTateRing DL
  let ι : L →+* B := TateCompletion.toCompletion DL
  let φ : A →+* B := ι.comp locMap
  let Rplus : Subring L :=
    Subring.closure (locMap '' (Aplus : Set A) ∪ (fun t => locMap t * invS) '' T)
  let Splus : Subring B := DB.R₀ ⊔ Subring.map ι Rplus
  let Bplus : Subring B := integralClosureSubring Splus
  have hSplus_pb : (Splus : Set B) ⊆ powerBoundedSet B := by
    have hsub : Splus ≤ powerBoundedSubring DB.isTateRing := by
      refine sup_le ?_ ?_
      · intro x hx
        change x ∈ powerBoundedSet B
        rw [mem_powerBoundedSet_iff_of_basis DB DB.hasBasis_nhds_zero]
        exact ⟨0, fun n => by simp [DB.R₀.pow_mem hx n]⟩
      · rintro _ ⟨y, hy, rfl⟩
        have hle : Rplus ≤ (powerBoundedSubring DB.isTateRing).comap ι := by
          rw [Subring.closure_le]
          rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
          · change ι (locMap a) ∈ powerBoundedSet B
            rw [mem_powerBoundedSet_iff_of_basis DB DB.hasBasis_nhds_zero]
            rcases (mem_powerBoundedSet_iff_of_basis D hbasA a).mp (hAplus.2.1 ha) with ⟨N, hN⟩
            refine ⟨N, fun n => ?_⟩
            have hmemL : (DL.ϖ : L) ^ N * (locMap a) ^ n ∈ DL.R₀ := by
              have heq : (DL.ϖ : L) ^ N * (locMap a) ^ n = locMap ((D.ϖ : A) ^ N * a ^ n) := by
                change locMap (D.ϖ : A) ^ N * locMap a ^ n = _
                rw [map_mul, map_pow, map_pow]
              rw [heq]
              exact Subring.subset_closure (Or.inl ⟨_, hN n, rfl⟩)
            have hmemB : ι ((DL.ϖ : L) ^ N * (locMap a) ^ n) ∈ DB.R₀ :=
              (DB.mem_grp_zero_iff _).mp
                ((TateCompletion.toCompletion_mem_grp_iff DL 0 _).mpr
                  ((DL.mem_grp_zero_iff _).mpr hmemL))
            simpa [DB, TateCompletion.completionData, TateCompletion.ϖHat_val, map_mul, map_pow]
              using hmemB
          · change ι (locMap t * invS) ∈ powerBoundedSet B
            rw [mem_powerBoundedSet_iff_of_basis DB DB.hasBasis_nhds_zero]
            refine ⟨0, fun n => ?_⟩
            have hmemL : (locMap t * invS) ^ n ∈ DL.R₀ :=
              DL.R₀.pow_mem (Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩)) n
            have hmemB : ι ((locMap t * invS) ^ n) ∈ DB.R₀ :=
              (DB.mem_grp_zero_iff _).mp
                ((TateCompletion.toCompletion_mem_grp_iff DL 0 _).mpr
                  ((DL.mem_grp_zero_iff _).mpr hmemL))
            simpa [map_pow] using hmemB
        exact hle hy
    exact hsub
  have hBplus_ring : IsRingOfIntegralElements B Bplus :=
    isRingOfIntegralElements_integralClosure DB DB.isTopologicalRing DB.hasBasis_nhds_zero
      Splus le_sup_left hSplus_pb
  have hlocMap_cont : @Continuous A L _ DL.topology locMap := by
    let _ : TopologicalSpace L := DL.topology
    have _ : IsTopologicalRing L := DL.isTopologicalRing
    refine continuous_of_continuousAt_zero locMap.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, DL.hasBasis_nhds_zero.tendsto_right_iff]
    intro m _
    filter_upwards [hbasA.mem_of_mem (i := m) trivial] with a ha
    rcases ha with ⟨r, hr, rfl⟩
    refine ⟨locMap r, Subring.subset_closure (Or.inl ⟨r, hr, rfl⟩), ?_⟩
    change locMap ((D.ϖ : A) ^ m * r) = locMap (D.ϖ : A) ^ m * locMap r
    rw [map_mul, map_pow]
  have hφ_cont : Continuous φ := by
    let _ : TopologicalSpace L := DL.topology
    exact (TateCompletion.toCompletion_continuous DL).comp hlocMap_cont
  have hφ_plus : ∀ a ∈ Aplus, φ a ∈ Bplus := fun a ha =>
    mem_integralClosureSubring_of_mem
      ((le_sup_right : Subring.map ι Rplus ≤ Splus)
        ⟨locMap a, Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩), rfl⟩)
  have hunit_s : ∃ u : Bˣ, (u : B) = φ s ∧ ∀ t ∈ T, φ t * ((u⁻¹ : Bˣ) : B) ∈ Bplus := by
    have hmul1 : locMap s * invS = 1 := IsLocalization.Away.mul_invSelf s
    have hmul2 : invS * locMap s = 1 := by rw [mul_comm]; exact hmul1
    let uL : Lˣ := ⟨locMap s, invS, hmul1, hmul2⟩
    let u : Bˣ := Units.map ι.toMonoidHom uL
    refine ⟨u, rfl, fun t ht => ?_⟩
    have heq : φ t * ((u⁻¹ : Bˣ) : B) = ι (locMap t * invS) := by
      change ι (locMap t) * ι invS = _
      rw [← map_mul]
    rw [heq]
    exact mem_integralClosureSubring_of_mem
      ((le_sup_right : Subring.map ι Rplus ≤ Splus)
        ⟨locMap t * invS, Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩), rfl⟩)
  refine ⟨hBcomp, hBplus_ring, hφ_cont, hφ_plus, hunit_s, ?_⟩
  intro C _ _ Cplus ψ hC hCplus hψ_cont hψ_plus ⟨v, hv_eq, hv_T⟩
  have _ : IsTopologicalRing C := hC.1.1
  have _ : T2Space C := hC.2.1
  rcases isTateRing_toData hC.1 with ⟨DC, hDC⟩
  have hbasC := (hDC 0).2
  have hisu : IsUnit (ψ s) := ⟨v, hv_eq⟩
  let ψL : L →+* C := IsLocalization.Away.lift s hisu
  have hψL_comp : ψL.comp locMap = ψ := by
    ext a
    exact IsLocalization.Away.lift_eq s hisu a
  have hψL_invS : ψL invS = ((v⁻¹ : Cˣ) : C) := by
    have h1 : ψL (locMap s * invS) = 1 := by
      rw [IsLocalization.Away.mul_invSelf, map_one]
    rw [map_mul, show ψL (locMap s) = ψ s from IsLocalization.Away.lift_eq s hisu s, ← hv_eq] at h1
    calc ψL invS = ((v⁻¹ : Cˣ) : C) * ((v : C) * ψL invS) := by
          rw [← mul_assoc]; simp
      _ = ((v⁻¹ : Cˣ) : C) := by rw [h1, mul_one]
  have hψL_cont : @Continuous L C DL.topology _ ψL := by
    let _ : TopologicalSpace L := DL.topology
    have _ : IsTopologicalRing L := DL.isTopologicalRing
    refine continuous_of_continuousAt_zero ψL.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, hbasC.tendsto_right_iff]
    intro k _
    rcases continuous_hom_tate_bounds D hbasA DC hbasC ψ hψ_cont with ⟨⟨M₁, hM₁⟩, hnilp⟩
    have hF_fin : ((fun t => ψ t * ((v⁻¹ : Cˣ) : C)) '' T).Finite := hT.image _
    have hF_pb : (fun t => ψ t * ((v⁻¹ : Cˣ) : C)) '' T ⊆ powerBoundedSet C := by
      rintro _ ⟨t, ht, rfl⟩
      exact hCplus.2.1 (hv_T t ht)
    have hS₀_bd : ∃ M : ℕ, ∀ y ∈ Subring.map ψ D.R₀, (DC.ϖ : C) ^ M * y ∈ DC.R₀ :=
      ⟨M₁, by rintro _ ⟨a, ha, rfl⟩; exact hM₁ a ha⟩
    rcases bounded_subring_closure_union_finite DC hbasC hS₀_bd hF_fin hF_pb with ⟨M, hM⟩
    have hR₀_bd : ∀ y ∈ DL.R₀, (DC.ϖ : C) ^ M * ψL y ∈ DC.R₀ := by
      intro y hy
      have hmap : ψL '' (DL.R₀ : Set L) ⊆
          (Subring.closure ((Subring.map ψ D.R₀ : Set C) ∪
            (fun t => ψ t * ((v⁻¹ : Cˣ) : C)) '' T) : Set C) := by
        have hle : DL.R₀ ≤ (Subring.closure ((Subring.map ψ D.R₀ : Set C) ∪
            (fun t => ψ t * ((v⁻¹ : Cˣ) : C)) '' T)).comap ψL := by
          change Subring.closure _ ≤ _
          rw [Subring.closure_le]
          rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
          · change ψL (locMap a) ∈ Subring.closure _
            rw [IsLocalization.Away.lift_eq s hisu a]
            exact Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)
          · change ψL (locMap t * invS) ∈ Subring.closure _
            rw [map_mul, IsLocalization.Away.lift_eq s hisu t, hψL_invS]
            exact Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩)
        rintro _ ⟨z, hz, rfl⟩
        exact hle hz
      exact hM (ψL y) (hmap ⟨y, hy, rfl⟩)
    rcases hnilp (k + M) with ⟨n, hn⟩
    filter_upwards [DL.hasBasis_nhds_zero.mem_of_mem (i := n) trivial] with x hx
    rcases hx with ⟨y, hy, rfl⟩
    change ψL ((DL.ϖ : L) ^ n * y) ∈ DC.grp k
    rw [map_mul]
    have hϖ : ψL ((DL.ϖ : L) ^ n) = ψ ((D.ϖ : A) ^ n) := by
      have h1 : (DL.ϖ : L) ^ n = locMap ((D.ϖ : A) ^ n) := by
        change (locMap (D.ϖ : A)) ^ n = locMap ((D.ϖ : A) ^ n)
        rw [map_pow]
      rw [h1]
      exact IsLocalization.Away.lift_eq s hisu _
    rw [hϖ]
    rcases hn with ⟨c, hc, hceq⟩
    refine ⟨c * ((DC.ϖ : C) ^ M * ψL y), DC.R₀.mul_mem hc (hR₀_bd y hy), ?_⟩
    rw [hceq, pow_add]; ring
  rcases TateCompletion.universal_property DL hC ψL hψL_cont with ⟨χ, ⟨hχ_cont, hχ_comp⟩, hχ_uniq⟩
  have hχ_φ : χ.comp φ = ψ := by
    calc χ.comp (ι.comp locMap) = (χ.comp ι).comp locMap := rfl
      _ = ψL.comp locMap := by rw [hχ_comp]
      _ = ψ := hψL_comp
  have hχ_Bplus : ∀ b ∈ Bplus, χ b ∈ Cplus := by
    have hψL_Rplus : ∀ y ∈ Rplus, ψL y ∈ Cplus := by
      have hle : Rplus ≤ Cplus.comap ψL := by
        rw [Subring.closure_le]
        rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
        · change ψL (locMap a) ∈ Cplus
          rw [IsLocalization.Away.lift_eq s hisu a]
          exact hψ_plus a ha
        · change ψL (locMap t * invS) ∈ Cplus
          rw [map_mul, IsLocalization.Away.lift_eq s hisu t, hψL_invS]
          exact hv_T t ht
      exact hle
    have hDL_le_Rplus : DL.R₀ ≤ Rplus := by
      change Subring.closure _ ≤ Rplus
      rw [Subring.closure_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact Subring.subset_closure (Or.inl ⟨a, hDR₀_le ha, rfl⟩)
      · exact Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩)
    have hχ_Splus : ∀ b ∈ Splus, χ b ∈ Cplus := by
      have hle : Splus ≤ Cplus.comap χ := by
        refine sup_le ?_ ?_
        · intro b hb
          rcases TateCompletion.mkCompletion_surjective DL b with ⟨u, rfl⟩
          rcases (TateCompletion.mk_mem_R₀Hat_iff DL u).mp hb with ⟨N, hN⟩
          have htend : @Tendsto ℕ B (fun i => ι (u.1 i)) atTop
              (@nhds B DB.topology (TateCompletion.mkCompletion DL u)) := by
            rw [DB.tendsto_iff]
            intro m
            rcases u.2 m with ⟨M, hM⟩
            refine ⟨M, fun i hi => ?_⟩
            change TateCompletion.mkCompletionHom DL _ -
              TateCompletion.mkCompletionHom DL u ∈ _
            rw [← map_sub]
            exact (TateCompletion.mk_mem_completionGrp_iff DL m _).mpr
              ⟨M, fun j hj => hM i hi j hj⟩
          have hlim : Tendsto (fun i => χ (ι (u.1 i))) atTop
              (nhds (χ (TateCompletion.mkCompletion DL u))) :=
            (@Continuous.tendsto B C DB.topology _ χ hχ_cont _).comp htend
          have hclosed : IsClosed (Cplus : Set C) :=
            AddSubgroup.isClosed_of_isOpen Cplus.toAddSubgroup hCplus.1
          refine hclosed.mem_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, fun i hi => ?_⟩)
          have hci : χ (ι (u.1 i)) = ψL (u.1 i) := RingHom.congr_fun hχ_comp (u.1 i)
          rw [hci]
          exact hψL_Rplus (u.1 i) (hDL_le_Rplus (hN i hi))
        · rintro _ ⟨y, hy, rfl⟩
          change (χ.comp (TateCompletion.toCompletion DL)) y ∈ Cplus
          rw [hχ_comp]
          exact hψL_Rplus y hy
      exact hle
    exact map_integralClosure_subset Splus Cplus hCplus.2.2 χ hχ_Splus
  refine ⟨χ, ⟨hχ_cont, hχ_Bplus, hχ_φ⟩, ?_⟩
  intro χ' ⟨hχ'_cont, _, hχ'_φ⟩
  apply hχ_uniq
  refine ⟨hχ'_cont, ?_⟩
  refine IsLocalization.ringHom_ext (Submonoid.powers s) ?_
  calc (χ'.comp ι).comp locMap = χ'.comp φ := rfl
    _ = ψ := hχ'_φ
    _ = ψL.comp locMap := hψL_comp.symm

lemma exists_isRationalLoc {A : Type u} [CommRing A] [TopologicalSpace A]
    (hA : IsTateRing A) (Aplus : Subring A) (hAplus : IsRingOfIntegralElements A Aplus)
    (T : Set A) (s : A) (hT : T.Finite) (hspan : Ideal.span T = ⊤) :
    ∃ (B : Type u) (_ : CommRing B) (_ : TopologicalSpace B) (Bplus : Subring B) (φ : A →+* B),
      IsRationalLoc A Aplus T s B Bplus φ := by
  rcases exists_tateData_le_Aplus hA Aplus hAplus with ⟨D, hDR₀_le, hbasA⟩
  let L := Localization.Away s
  let DL : TateData L := ratLocPreData D T s hspan
  let B := TateCompletion.Completion DL
  let DB : TateData B := TateCompletion.completionData DL
  let _ : TopologicalSpace B := DB.topology
  let ι : L →+* B := TateCompletion.toCompletion DL
  let Rplus : Subring L :=
    Subring.closure (algebraMap A L '' (Aplus : Set A) ∪
      (fun t => algebraMap A L t * IsLocalization.Away.invSelf s) '' T)
  let Splus : Subring B := DB.R₀ ⊔ Subring.map ι Rplus
  exact ⟨B, inferInstance, DB.topology, integralClosureSubring Splus, ι.comp (algebraMap A L),
    canonical_isRationalLoc hA Aplus hAplus D hDR₀_le hbasA T s hT hspan⟩

end MO344770Proof

namespace MO344770Proof

open OMA.S_mo_344770 Filter Topology

/-! ### Section 4: Continuous Valuations on Complete Tate Huber Pairs -/

/-- In a complete Hausdorff Tate ring `B` with ring of integral elements `Bplus`, for any
`b ∈ Bplus` the element `1 - ϖ * b` has an inverse in `Bplus`. -/
lemma exists_inv_one_sub_mul_mem_plus {B : Type u} [CommRing B] [TopologicalSpace B]
    (hB : IsCompleteTateRing B) (Bplus : Subring B)
    (hBplus : IsRingOfIntegralElements B Bplus)
    (DB : TateData B) (hDR₀_le : DB.R₀ ≤ Bplus)
    (hbasB : HasBasis (nhds (0 : B)) (fun _ : ℕ => True) (fun m => (DB.grp m : Set B)))
    {b : B} (hb : b ∈ Bplus) :
    ∃ u ∈ Bplus, (1 - (DB.ϖ : B) * b) * u = 1 := by
  have _ : IsTopologicalRing B := hB.1.1
  have _ : T2Space B := hB.2.1
  rcases (mem_powerBoundedSet_iff_of_basis DB hbasB b).mp (hBplus.2.1 hb) with ⟨N, hN⟩
  let x : B := (DB.ϖ : B) * b
  have hx_mem : x ∈ Bplus := Bplus.mul_mem (hDR₀_le DB.ϖ_mem) hb
  have hx_pow : ∀ m : ℕ, ∀ i ≥ N + m, x ^ i ∈ DB.grp m := by
    intro m i hi
    refine ⟨(DB.ϖ : B) ^ (i - N - m) * ((DB.ϖ : B) ^ N * b ^ i),
      DB.R₀.mul_mem (DB.R₀.pow_mem DB.ϖ_mem _) (hN i), ?_⟩
    have hexp : m + (i - N - m) + N = i := by omega
    calc x ^ i = (DB.ϖ : B) ^ i * b ^ i := by rw [mul_pow]
      _ = (DB.ϖ : B) ^ (m + (i - N - m) + N) * b ^ i := by rw [hexp]
      _ = (DB.ϖ : B) ^ m * ((DB.ϖ : B) ^ (i - N - m) * ((DB.ϖ : B) ^ N * b ^ i)) := by
        rw [pow_add, pow_add]; ring
  let seq : ℕ → B := fun k => ∑ i ∈ Finset.range k, x ^ i
  have hseq_cauchy : ∀ U ∈ nhds (0 : B), ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, seq m - seq n ∈ U := by
    intro U hU
    rcases hbasB.mem_iff.mp hU with ⟨d, -, hd⟩
    refine ⟨N + d, fun m hm n hn => hd ?_⟩
    have hsub_le : ∀ p q : ℕ, N + d ≤ p → p ≤ q → seq q - seq p ∈ DB.grp d := by
      intro p q hp hpq
      have hdiff : seq q - seq p = ∑ i ∈ Finset.Ico p q, x ^ i := by
        have hsplit := Finset.sum_range_add_sum_Ico (fun i => x ^ i) hpq
        exact (eq_sub_of_add_eq' hsplit).symm
      rw [hdiff]
      refine (DB.grp d).sum_mem fun i hi => hx_pow d i (le_trans hp (Finset.mem_Ico.mp hi).1)
    rcases le_total m n with hmn | hnm
    · have := (DB.grp d).neg_mem (hsub_le m n hm hmn)
      simpa using this
    · exact hsub_le n m hn hnm
  rcases hB.2.2 seq hseq_cauchy with ⟨L, hL⟩
  have hL_mem : L ∈ Bplus := by
    have hclosed : IsClosed (Bplus : Set B) :=
      AddSubgroup.isClosed_of_isOpen Bplus.toAddSubgroup hBplus.1
    exact hclosed.mem_of_tendsto hL (Filter.Eventually.of_forall fun k =>
      Bplus.sum_mem fun i _ => Bplus.pow_mem hx_mem i)
  have hgeom : ∀ k : ℕ, (1 - x) * seq k = 1 - x ^ k := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      simp only [seq, Finset.sum_range_succ, mul_add]
      rw [show (1 - x) * ∑ i ∈ Finset.range k, x ^ i = 1 - x ^ k from ih, pow_succ]
      ring
  have hx_tend : Tendsto (fun k => x ^ k) atTop (nhds (0 : B)) := by
    rw [hbasB.tendsto_right_iff]
    intro d _
    exact Filter.eventually_atTop.mpr ⟨N + d, fun k hk => hx_pow d k hk⟩
  have h1 : Tendsto (fun k => (1 - x) * seq k) atTop (nhds ((1 - x) * L)) :=
    (tendsto_const_nhds.mul hL)
  have h2 : Tendsto (fun k => (1 - x) * seq k) atTop (nhds (1 : B)) := by
    simp_rw [hgeom]
    simpa using tendsto_const_nhds.sub hx_tend
  exact ⟨L, hL_mem, tendsto_nhds_unique h1 h2⟩

/-- Core valuation-truncation lemma: given a Tate Huber pair `(B, Bplus)` with `DB.R₀ ≤ Bplus`,
a field `K`, a ring hom `f : B →+* K`, and a `ValuationSubring K` containing `f '' Bplus` with
`f ϖ ∈ V.nonunits`, construct a continuous valuation `x : SpaPoint B Bplus` vanishing on `ker f`
and taking value `> 1` on any `b` with `f b ≠ 0` and `(f b)⁻¹ ∈ V.nonunits`. -/
lemma spaPoint_of_valuationSubring {B : Type u} [CommRing B] [TopologicalSpace B]
    (hB : IsTateRing B) (Bplus : Subring B) (_hBplus : IsRingOfIntegralElements B Bplus)
    (DB : TateData B) (hDR₀_le : DB.R₀ ≤ Bplus)
    (hbasB : HasBasis (nhds (0 : B)) (fun _ : ℕ => True) (fun m => (DB.grp m : Set B)))
    {K : Type u} [Field K] (f : B →+* K) (V : ValuationSubring K)
    (hf_plus : ∀ b ∈ Bplus, f b ∈ V) (hf_ϖ : f (DB.ϖ : B) ∈ V.nonunits) :
    ∃ x : SpaPoint B Bplus,
      (∀ b : B, f b = 0 → let _ := x.inst; x.val b = 0) ∧
      (∀ b : B, f b ≠ 0 → (f b)⁻¹ ∈ V.nonunits →
        let _ := x.inst; 1 < x.val b) := by
  have _ : IsTopologicalRing B := hB.1
  let ϖK : K := f (DB.ϖ : B)
  have hϖK_ne : ϖK ≠ 0 := by
    have hu : IsUnit (f (DB.ϖ : B)) := (Units.isUnit DB.ϖ).map f
    exact hu.ne_zero
  have hϖK_mem : ϖK ∈ V := hf_plus _ (hDR₀_le DB.ϖ_mem)
  let ϖV : V := ⟨ϖK, hϖK_mem⟩
  have hϖV_not_unit : ¬ IsUnit ϖV := fun hu =>
    ne_of_lt hf_ϖ ((V.valuation_eq_one_iff ϖV).mp hu)
  let q : Ideal V :=
    { carrier := {y : V | ∀ m : ℕ, ∃ z : V, (y : K) = ϖK ^ m * (z : K)}
      zero_mem' := fun m => ⟨0, by simp⟩
      add_mem' := by
        intro a b ha hb m
        rcases ha m with ⟨za, hza⟩
        rcases hb m with ⟨zb, hzb⟩
        exact ⟨za + zb, by simp [hza, hzb, mul_add]⟩
      smul_mem' := by
        intro c a ha m
        rcases ha m with ⟨za, hza⟩
        exact ⟨c * za, by
          change (c : K) * (a : K) = ϖK ^ m * ((c : K) * (za : K))
          rw [hza]; ring⟩ }
  have hq_prime : q.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : V) ∈ q := htop ▸ Submodule.mem_top
      rcases h1 1 with ⟨z, hz⟩
      simp only [Subring.coe_one, pow_one] at hz
      apply hϖV_not_unit
      exact isUnit_iff_exists_inv.mpr ⟨z, Subtype.ext hz.symm⟩
    · intro a b hab
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨ha, hb⟩
      have hnot_dvd : ∀ y : V, y ∉ q → ∃ m : ℕ, ∃ w : V, (ϖK ^ m) = (y : K) * (w : K) := by
        intro y hy
        change ¬ ∀ m : ℕ, ∃ z : V, (y : K) = ϖK ^ m * (z : K) at hy
        push Not at hy
        rcases hy with ⟨m, hm⟩
        have hy_ne : (y : K) ≠ 0 := fun hy0 => hm 0 (by simp [hy0])
        rcases V.mem_or_inv_mem ((y : K) / ϖK ^ m) with hmem | hinv
        · exfalso
          exact hm ⟨(y : K) / ϖK ^ m, hmem⟩ (by
            have hne : ϖK ^ m ≠ 0 := pow_ne_zero m hϖK_ne
            exact (mul_div_cancel₀ (y : K) hne).symm)
        · refine ⟨m, ⟨ϖK ^ m / (y : K), by simpa [inv_div] using hinv⟩, ?_⟩
          exact (mul_div_cancel₀ (ϖK ^ m) hy_ne).symm
      rcases hnot_dvd a ha with ⟨m₁, w₁, hw₁⟩
      rcases hnot_dvd b hb with ⟨m₂, w₂, hw₂⟩
      rcases hab (m₁ + m₂ + 1) with ⟨z, hz⟩
      have hmul : ϖK ^ (m₁ + m₂) = ϖK ^ (m₁ + m₂ + 1) * ((z : K) * (w₁ : K) * (w₂ : K)) := by
        calc ϖK ^ (m₁ + m₂) = ϖK ^ m₁ * ϖK ^ m₂ := pow_add _ _ _
          _ = ((a : K) * (w₁ : K)) * ((b : K) * (w₂ : K)) := by rw [hw₁, hw₂]
          _ = ((a * b : V) : K) * ((w₁ : K) * (w₂ : K)) := by push_cast; ring
          _ = ϖK ^ (m₁ + m₂ + 1) * ((z : K) * (w₁ : K) * (w₂ : K)) := by rw [hz]; ring
      have hne : ϖK ^ (m₁ + m₂) ≠ 0 := pow_ne_zero _ hϖK_ne
      have h1 : (1 : K) = ϖK * ((z * w₁ * w₂ : V) : K) := by
        have hmul' : ϖK ^ (m₁ + m₂) * 1 =
            ϖK ^ (m₁ + m₂) * (ϖK * ((z * w₁ * w₂ : V) : K)) := by
          rw [mul_one, ← mul_assoc, ← pow_succ]
          simpa [mul_assoc] using hmul
        exact mul_left_cancel₀ hne hmul'
      exact hϖV_not_unit (isUnit_iff_exists_inv.mpr ⟨z * w₁ * w₂, Subtype.ext h1.symm⟩)
  have _ : q.IsPrime := hq_prime
  let Q := V ⧸ q
  have _ : IsDomain Q := Ideal.Quotient.isDomain q
  have _ : ValuationRing Q := (Ideal.Quotient.mk_surjective (I := q)).valuationRing
  let F := FractionRing Q
  let vQ : Valuation F (ValuationRing.ValueGroup Q F) := ValuationRing.valuation Q F
  let f₀ : Bplus →+* V := (f.comp Bplus.subtype).codRestrict V (fun y => hf_plus y.1 y.2)
  let g₀ : Bplus →+* F := (algebraMap Q F).comp ((Ideal.Quotient.mk q).comp f₀)
  have hϖ_not_q : ϖV ∉ q := by
    intro hmem
    rcases hmem 2 with ⟨z, hz⟩
    have h1 : (1 : K) = ϖK * (z : K) := by
      have h2 : ϖK * 1 = ϖK * (ϖK * (z : K)) := by
        rw [mul_one, ← mul_assoc, ← sq]; exact hz
      exact mul_left_cancel₀ hϖK_ne h2
    exact hϖV_not_unit (isUnit_iff_exists_inv.mpr ⟨z, Subtype.ext h1.symm⟩)
  let ϖP : Bplus := ⟨(DB.ϖ : B), hDR₀_le DB.ϖ_mem⟩
  have hg₀_ϖ_ne : g₀ ϖP ≠ 0 := by
    intro h0
    have hmk : Ideal.Quotient.mk q (f₀ ϖP) = 0 :=
      (IsFractionRing.injective Q F) (by simpa [g₀] using h0)
    have hqmem : f₀ ϖP ∈ q := (Ideal.Quotient.eq_zero_iff_mem).mp hmk
    exact hϖ_not_q hqmem
  have hg₀_ϖ_unit : IsUnit (g₀ ϖP) := IsUnit.mk0 _ hg₀_ϖ_ne
  have hloc : IsLocalization.Away ϖP B := by
    refine IsLocalization.Away.mk ϖP ?_ ?_ ?_
    · exact Units.isUnit DB.ϖ
    · intro b
      obtain ⟨m, hm⟩ := DB.inv_gen b
      exact ⟨m, ⟨(DB.ϖ : B) ^ m * b, hDR₀_le hm⟩, by
        change b * (DB.ϖ : B) ^ m = (DB.ϖ : B) ^ m * b; ring⟩
    · intro a₁ a₂ heq
      exact ⟨0, by simpa using Subtype.ext heq⟩
  let ψ : B →+* F := IsLocalization.Away.lift (S := B) ϖP hg₀_ϖ_unit
  have hψ_plus : ∀ y : Bplus, ψ (y : B) = g₀ y :=
    fun y => IsLocalization.Away.lift_eq (S := B) ϖP hg₀_ϖ_unit y
  let vB : Valuation B (ValuationRing.ValueGroup Q F) := vQ.comap ψ
  have hvB_plus : ∀ b ∈ Bplus, vB b ≤ 1 := by
    intro b hb
    change vQ (ψ b) ≤ 1
    rw [show b = ((⟨b, hb⟩ : Bplus) : B) from rfl, hψ_plus]
    change vQ (algebraMap Q F _) ≤ 1
    exact (ValuationRing.mem_integer_iff Q F _).mpr ⟨_, rfl⟩
  have hf₀_ϖ : f₀ ϖP = ϖV := rfl
  have hg₀_ϖ_eq : g₀ ϖP = algebraMap Q F (Ideal.Quotient.mk q ϖV) := rfl
  have hψ_ϖ : ψ (DB.ϖ : B) = algebraMap Q F (Ideal.Quotient.mk q ϖV) := by
    rw [show (DB.ϖ : B) = (ϖP : B) from rfl, hψ_plus, hg₀_ϖ_eq]
  have hvB_ϖ_lt : vB (DB.ϖ : B) < 1 := by
    have hle : vB (DB.ϖ : B) ≤ 1 := hvB_plus _ (hDR₀_le DB.ϖ_mem)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hinv_int : (algebraMap Q F (Ideal.Quotient.mk q ϖV))⁻¹ ∈ vQ.integer := by
      change vQ _ ≤ 1
      rw [map_inv₀]
      have h1 : vQ (algebraMap Q F (Ideal.Quotient.mk q ϖV)) = 1 := by
        rw [← hψ_ϖ]; exact heq
      rw [h1, inv_one]
    rcases (ValuationRing.mem_integer_iff Q F _).mp hinv_int with ⟨uQ, huQ⟩
    rcases Ideal.Quotient.mk_surjective uQ with ⟨uV, rfl⟩
    have hmulF : algebraMap Q F (Ideal.Quotient.mk q (ϖV * uV)) = 1 := by
      rw [map_mul, map_mul, huQ, mul_inv_cancel₀]
      rw [← hg₀_ϖ_eq]; exact hg₀_ϖ_ne
    have hmulQ : Ideal.Quotient.mk q (ϖV * uV) = 1 :=
      IsFractionRing.injective Q F (by simpa using hmulF)
    have hsub_q : ϖV * uV - 1 ∈ q := (Ideal.Quotient.eq).mp hmulQ
    rcases hsub_q 1 with ⟨z, hz⟩
    have hz' : ϖK * (uV : K) - 1 = ϖK * (z : K) := by
      simpa [pow_one, ϖV] using hz
    have h1 : (1 : K) = ϖK * ((uV - z : V) : K) := by
      change (1 : K) = ϖK * ((uV : K) - (z : K))
      linear_combination -hz'
    exact hϖV_not_unit (isUnit_iff_exists_inv.mpr ⟨uV - z, Subtype.ext h1.symm⟩)
  -- Continuity of vB!
  have hvB_cont : IsContinuousValuation vB := by
    intro a ha
    have hψa_ne : ψ a ≠ 0 := by
      intro h0; exact ha (by simp [vB, h0])
    rcases IsLocalization.surj (nonZeroDivisors Q) (ψ a) with ⟨⟨xQ, yQ⟩, hxy⟩
    rcases Ideal.Quotient.mk_surjective xQ with ⟨xV, rfl⟩
    have hx_not_q : xV ∉ q := by
      intro hxq
      have hx0 : Ideal.Quotient.mk q xV = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hxq
      have hy0 : (algebraMap Q F yQ.1) ≠ 0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective Q F) yQ.2
      have hmul0 : ψ a * algebraMap Q F yQ.1 = 0 := by
        simpa [hx0] using hxy
      exact (mul_ne_zero hψa_ne hy0) hmul0
    -- Since xV ∉ q, ∃ m, xV ∉ ϖV^m V, so ϖK^m = xV * w for some w ∈ V!
    change ¬ ∀ m : ℕ, ∃ z : V, (xV : K) = ϖK ^ m * (z : K) at hx_not_q
    push Not at hx_not_q
    rcases hx_not_q with ⟨m, hm⟩
    have hxV_ne : (xV : K) ≠ 0 := fun h0 => hm 0 (by simp [h0])
    have hϖ_dvd : ∃ w : V, ϖK ^ m = (xV : K) * (w : K) := by
      rcases V.mem_or_inv_mem ((xV : K) / ϖK ^ m) with hmem | hinv
      · exfalso
        exact hm ⟨(xV : K) / ϖK ^ m, hmem⟩ (by
          have hne : ϖK ^ m ≠ 0 := pow_ne_zero m hϖK_ne
          exact (mul_div_cancel₀ (xV : K) hne).symm)
      · refine ⟨⟨ϖK ^ m / (xV : K), by simpa [inv_div] using hinv⟩, ?_⟩
        exact (mul_div_cancel₀ (ϖK ^ m) hxV_ne).symm
    rcases hϖ_dvd with ⟨wV, hwV⟩
    have hv_pow_le : vB ((DB.ϖ : B) ^ m) ≤ vB a := by
      have heqV : ϖV ^ m = xV * wV := Subtype.ext (by simpa [ϖV] using hwV)
      have hv_x : vB ((DB.ϖ : B) ^ m) ≤ vQ (algebraMap Q F (Ideal.Quotient.mk q xV)) := by
        have h1 : vB ((DB.ϖ : B) ^ m) = vQ (algebraMap Q F (Ideal.Quotient.mk q (ϖV ^ m))) := by
          change vQ (ψ ((DB.ϖ : B) ^ m)) = _
          rw [map_pow, hψ_ϖ, ← map_pow, ← map_pow]
        rw [h1, heqV, map_mul, map_mul, map_mul]
        have hw_le : vQ (algebraMap Q F (Ideal.Quotient.mk q wV)) ≤ 1 :=
          (ValuationRing.mem_integer_iff Q F _).mpr ⟨_, rfl⟩
        calc vQ (algebraMap Q F (Ideal.Quotient.mk q xV)) *
              vQ (algebraMap Q F (Ideal.Quotient.mk q wV))
            ≤ vQ (algebraMap Q F (Ideal.Quotient.mk q xV)) * 1 := by gcongr
          _ = vQ (algebraMap Q F (Ideal.Quotient.mk q xV)) := mul_one _
      have hy_le : vQ (algebraMap Q F yQ.1) ≤ 1 :=
        (ValuationRing.mem_integer_iff Q F _).mpr ⟨_, rfl⟩
      have hxa : vQ (algebraMap Q F (Ideal.Quotient.mk q xV)) ≤ vB a := by
        have hmul : vB a * vQ (algebraMap Q F yQ.1) =
            vQ (algebraMap Q F (Ideal.Quotient.mk q xV)) := by
          change vQ (ψ a) * vQ (algebraMap Q F yQ.1) = _
          rw [← map_mul, hxy]
        rw [← hmul]
        calc vB a * vQ (algebraMap Q F yQ.1) ≤ vB a * 1 := by gcongr
          _ = vB a := mul_one _
      exact le_trans hv_x hxa
    have hv_succ_lt : vB ((DB.ϖ : B) ^ (m + 1)) < vB a := by
      have hne : vB ((DB.ϖ : B) ^ m) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero m (by
          change vQ (ψ (ϖP : B)) ≠ 0
          rw [hψ_plus]
          exact (Valuation.ne_zero_iff vQ).mpr hg₀_ϖ_ne)
      rw [pow_succ, map_mul]
      calc vB ((DB.ϖ : B) ^ m) * vB (DB.ϖ : B)
          < vB ((DB.ϖ : B) ^ m) * 1 := mul_lt_mul_of_pos_left hvB_ϖ_lt (zero_lt_iff.mpr hne)
        _ = vB ((DB.ϖ : B) ^ m) := mul_one _
        _ ≤ vB a := hv_pow_le
    let H : AddSubgroup B :=
      { carrier := {z : B | vB z < vB a}
        zero_mem' := by change vB 0 < vB a; rw [map_zero]; exact zero_lt_iff.mpr ha
        add_mem' := fun hx hy => lt_of_le_of_lt (vB.map_add _ _) (max_lt hx hy)
        neg_mem' := fun hx => by change vB (-_) < vB a; rwa [vB.map_neg] }
    have hsub : (DB.grp (m + 1) : Set B) ⊆ (H : Set B) := by
      rintro _ ⟨r, hr, rfl⟩
      change vB ((DB.ϖ : B) ^ (m + 1) * r) < vB a
      rw [map_mul]
      have hr_le : vB r ≤ 1 := hvB_plus r (hDR₀_le hr)
      calc vB ((DB.ϖ : B) ^ (m + 1)) * vB r
          ≤ vB ((DB.ϖ : B) ^ (m + 1)) * 1 := by gcongr
        _ = vB ((DB.ϖ : B) ^ (m + 1)) := mul_one _
        _ < vB a := hv_succ_lt
    exact AddSubgroup.isOpen_of_mem_nhds H
      (Filter.mem_of_superset (hbasB.mem_of_mem (i := m + 1) trivial) hsub)
  refine ⟨⟨ValuationRing.ValueGroup Q F, inferInstance, vB, hvB_cont, hvB_plus⟩, ?_, ?_⟩
  · intro b hfb0
    obtain ⟨m, hm⟩ := DB.inv_gen b
    have hmul0 : ψ ((DB.ϖ : B) ^ m * b) = 0 := by
      have hmem : (DB.ϖ : B) ^ m * b ∈ Bplus := hDR₀_le hm
      rw [show (DB.ϖ : B) ^ m * b = ((⟨_, hmem⟩ : Bplus) : B) from rfl, hψ_plus]
      have hf0 : f₀ ⟨_, hmem⟩ = 0 := Subtype.ext (by
        change f ((DB.ϖ : B) ^ m * b) = 0
        rw [map_mul, hfb0, mul_zero])
      simp [g₀, hf0]
    rw [map_mul, map_pow] at hmul0
    have hϖF_ne : ψ (DB.ϖ : B) ≠ 0 := by
      rw [show (DB.ϖ : B) = (ϖP : B) from rfl, hψ_plus]; exact hg₀_ϖ_ne
    have hψb0 : ψ b = 0 := (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero m hϖF_ne)
    change vQ (ψ b) = 0
    rw [hψb0, map_zero]
  · intro b hfb_ne hinv_nu
    have hinv_mem : (f b)⁻¹ ∈ V := V.mem_of_valuation_le_one (f b)⁻¹ (le_of_lt hinv_nu)
    let invV : V := ⟨(f b)⁻¹, hinv_mem⟩
    have hinvV_not_unit : ¬ IsUnit invV := fun hu =>
      ne_of_lt hinv_nu ((V.valuation_eq_one_iff invV).mp hu)
    obtain ⟨k, hk⟩ := DB.inv_gen b
    have hk_plus : (DB.ϖ : B) ^ k * b ∈ Bplus := hDR₀_le hk
    let bkP : Bplus := ⟨(DB.ϖ : B) ^ k * b, hk_plus⟩
    have hrelV : invV * f₀ bkP = ϖV ^ k := by
      apply Subtype.ext
      change (f b)⁻¹ * f ((DB.ϖ : B) ^ k * b) = ϖK ^ k
      rw [map_mul, map_pow]
      calc (f b)⁻¹ * (ϖK ^ k * f b) = ϖK ^ k * ((f b)⁻¹ * f b) := by ring
        _ = ϖK ^ k := by rw [inv_mul_cancel₀ hfb_ne, mul_one]
    have hinvV_not_q : invV ∉ q := by
      intro hmem
      have hpow_q : ϖV ^ k ∈ q := by rw [← hrelV]; exact q.mul_mem_right (f₀ bkP) hmem
      have hϖ_q : ϖV ∈ q := hq_prime.mem_of_pow_mem k hpow_q
      exact hϖ_not_q hϖ_q
    have hmul_ψb : algebraMap Q F (Ideal.Quotient.mk q invV) * ψ b = 1 := by
      have hϖF_ne : ψ (DB.ϖ : B) ≠ 0 := by
        rw [show (DB.ϖ : B) = (ϖP : B) from rfl, hψ_plus]; exact hg₀_ϖ_ne
      have h1 : ψ ((DB.ϖ : B) ^ k) * (algebraMap Q F (Ideal.Quotient.mk q invV) * ψ b) =
          ψ ((DB.ϖ : B) ^ k) * 1 := by
        calc ψ ((DB.ϖ : B) ^ k) * (algebraMap Q F (Ideal.Quotient.mk q invV) * ψ b)
            = algebraMap Q F (Ideal.Quotient.mk q invV) * ψ ((DB.ϖ : B) ^ k * b) := by
              rw [map_mul]; ring
          _ = algebraMap Q F (Ideal.Quotient.mk q invV) *
              algebraMap Q F (Ideal.Quotient.mk q (f₀ bkP)) := by
              rw [show (DB.ϖ : B) ^ k * b = (bkP : B) from rfl, hψ_plus]; rfl
          _ = algebraMap Q F (Ideal.Quotient.mk q (invV * f₀ bkP)) := by
              rw [← map_mul, ← map_mul]
          _ = algebraMap Q F (Ideal.Quotient.mk q (ϖV ^ k)) := by rw [hrelV]
          _ = ψ ((DB.ϖ : B) ^ k) * 1 := by
              rw [mul_one, map_pow, map_pow, map_pow, hψ_ϖ]
      exact mul_left_cancel₀ (by rw [map_pow]; exact pow_ne_zero k hϖF_ne) h1
    have hv_inv_lt : vQ (algebraMap Q F (Ideal.Quotient.mk q invV)) < 1 := by
      have hle : vQ (algebraMap Q F (Ideal.Quotient.mk q invV)) ≤ 1 :=
        (ValuationRing.mem_integer_iff Q F _).mpr ⟨_, rfl⟩
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hψb_int : ψ b ∈ vQ.integer := by
        change vQ (ψ b) ≤ 1
        have hmulv : vQ (algebraMap Q F (Ideal.Quotient.mk q invV)) * vQ (ψ b) = 1 := by
          rw [← map_mul, hmul_ψb, map_one]
        rw [heq, one_mul] at hmulv
        exact le_of_eq hmulv
      rcases (ValuationRing.mem_integer_iff Q F _).mp hψb_int with ⟨uQ, huQ⟩
      rcases Ideal.Quotient.mk_surjective uQ with ⟨uV, rfl⟩
      have hmulF : algebraMap Q F (Ideal.Quotient.mk q (invV * uV)) = 1 := by
        rw [map_mul, map_mul, huQ, hmul_ψb]
      have hmulQ : Ideal.Quotient.mk q (invV * uV) = 1 :=
        IsFractionRing.injective Q F (by simpa using hmulF)
      have hsub_q : invV * uV - 1 ∈ q := (Ideal.Quotient.eq).mp hmulQ
      rcases hsub_q 1 with ⟨z, hz⟩
      have hz' : ((invV * uV : V) : K) - 1 = ϖK * (z : K) := by
        simpa [pow_one] using hz
      have hv_prod : V.valuation ((invV * uV : V) : K) = 1 := by
        have heqK : ((invV * uV : V) : K) = 1 + ϖK * (z : K) := by
          linear_combination hz'
        rw [heqK]
        have hlt : V.valuation (ϖK * (z : K)) < V.valuation (1 : K) := by
          rw [map_mul, map_one]
          have hz_le : V.valuation (z : K) ≤ 1 := V.valuation_le_one z
          calc V.valuation ϖK * V.valuation (z : K)
              ≤ V.valuation ϖK * 1 := by gcongr
            _ = V.valuation ϖK := mul_one _
            _ < 1 := hf_ϖ
        rw [V.valuation.map_add_eq_of_lt_left hlt, map_one]
      have hu_prod : IsUnit (invV * uV) := (V.valuation_eq_one_iff _).mpr hv_prod
      exact hinvV_not_unit (isUnit_of_mul_isUnit_left hu_prod)
    change 1 < vQ (ψ b)
    have hmulv : vQ (algebraMap Q F (Ideal.Quotient.mk q invV)) * vQ (ψ b) = 1 := by
      rw [← map_mul, hmul_ψb, map_one]
    by_contra hnot
    have hle : vQ (ψ b) ≤ 1 := le_of_not_gt hnot
    have hlt1 : vQ (algebraMap Q F (Ideal.Quotient.mk q invV)) * vQ (ψ b) < 1 := by
      calc vQ (algebraMap Q F (Ideal.Quotient.mk q invV)) * vQ (ψ b)
          ≤ vQ (algebraMap Q F (Ideal.Quotient.mk q invV)) * 1 := by gcongr
        _ = vQ (algebraMap Q F (Ideal.Quotient.mk q invV)) := mul_one _
        _ < 1 := hv_inv_lt
    rw [hmulv] at hlt1
    exact lt_irrefl 1 hlt1

/-- For any complete Hausdorff Tate Huber pair `(B, Bplus)` and any maximal ideal `m` of `B`,
there exists a continuous valuation `x : SpaPoint B Bplus` vanishing on `m`. -/
lemma exists_spa_of_maximal {B : Type u} [CommRing B] [TopologicalSpace B]
    (hB : IsCompleteTateRing B) (Bplus : Subring B)
    (hBplus : IsRingOfIntegralElements B Bplus)
    (m : Ideal B) (hm : m.IsMaximal) :
    ∃ x : SpaPoint B Bplus, ∀ b ∈ m, let _ := x.inst; x.val b = 0 := by
  have _ : m.IsMaximal := hm
  rcases exists_tateData_le_Aplus hB.1 Bplus hBplus with ⟨DB, hDR₀_le, hbasB⟩
  let K := B ⧸ m
  let _ : Field K := Ideal.Quotient.field m
  let f : B →+* K := Ideal.Quotient.mk m
  let Rsub : Subring K := Subring.map f Bplus
  let ϖR : Rsub := ⟨f (DB.ϖ : B), ⟨(DB.ϖ : B), hDR₀_le DB.ϖ_mem, rfl⟩⟩
  let I : Ideal Rsub := Ideal.span {ϖR}
  have hI_ne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : Rsub) ∈ I := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨⟨_, ⟨b, hb, rfl⟩⟩, heq⟩
    have heqK : (1 : K) = f (DB.ϖ : B) * f b := congrArg Subtype.val heq
    have hmem_m : 1 - (DB.ϖ : B) * b ∈ m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change f (1 - (DB.ϖ : B) * b) = 0
      rw [map_sub, map_one, map_mul, ← heqK, sub_self]
    rcases exists_inv_one_sub_mul_mem_plus hB Bplus hBplus DB hDR₀_le hbasB hb with ⟨u, -, hu⟩
    have h1m : (1 : B) ∈ m := by
      rw [← hu]; exact m.mul_mem_right u hmem_m
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)
  rcases Ideal.image_subset_nonunits_valuationSubring I hI_ne with ⟨V, hR_le, hI_nu⟩
  have hf_plus : ∀ b ∈ Bplus, f b ∈ V := fun b hb => hR_le ⟨b, hb, rfl⟩
  have hf_ϖ : f (DB.ϖ : B) ∈ V.nonunits :=
    hI_nu ⟨ϖR, Ideal.subset_span (Set.mem_singleton ϖR), rfl⟩
  rcases spaPoint_of_valuationSubring hB.1 Bplus hBplus DB hDR₀_le hbasB f V hf_plus hf_ϖ with
    ⟨x, hx_ker, _⟩
  exact ⟨x, fun b hb => hx_ker b ((Ideal.Quotient.eq_zero_iff_mem).mpr hb)⟩

/-- Abstract helper: given a maximal ideal `n` and prime ideal `p ≤ n` of a commutative ring `R`,
produce a `ValuationSubring` of `FractionRing (R ⧸ p)` containing the image of `R` and mapping `n`
into its nonunits. -/
lemma exists_valuationSubring_of_prime_le_maximal {R : Type u} [CommRing R]
    (n p : Ideal R) [hn_max : n.IsMaximal] [hp_prime : p.IsPrime] (hp_le_n : p ≤ n) :
    ∃ (V : ValuationSubring (FractionRing (R ⧸ p))),
      (∀ r : R, algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p r) ∈ V) ∧
      (∀ r ∈ n,
        algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p r) ∈ V.nonunits) := by
  let Rp := R ⧸ p
  have _ : IsDomain Rp := Ideal.Quotient.isDomain p
  let K := FractionRing Rp
  let toK : R →+* K := (algebraMap Rp K).comp (Ideal.Quotient.mk p)
  let Rsub : Subring K := toK.range
  let nImage : Ideal Rsub := Ideal.map toK.rangeRestrict n
  have hnImage_ne : nImage ≠ ⊤ := by
    intro htop
    have h1 : (1 : Rsub) ∈ nImage := htop ▸ Submodule.mem_top
    rcases (Ideal.mem_map_iff_of_surjective toK.rangeRestrict
      toK.rangeRestrict_surjective).mp h1 with ⟨y, hy, hy1⟩
    have hy1K : toK y = 1 := congrArg Subtype.val hy1
    have hy1Rp : Ideal.Quotient.mk p y = 1 :=
      IsFractionRing.injective Rp K (by simpa [toK] using hy1K)
    have hsub_p : y - 1 ∈ p := (Ideal.Quotient.eq).mp hy1Rp
    have h1n : (1 : R) ∈ n := by
      have : (1 : R) = y - (y - 1) := by ring
      rw [this]
      exact n.sub_mem hy (hp_le_n hsub_p)
    exact hn_max.ne_top ((Ideal.eq_top_iff_one n).mpr h1n)
  rcases Ideal.image_subset_nonunits_valuationSubring nImage hnImage_ne with ⟨V, hRsub_le, hn_nu⟩
  refine ⟨V, fun r => hRsub_le ⟨r, rfl⟩, fun r hr => ?_⟩
  exact hn_nu ⟨toK.rangeRestrict r, Ideal.mem_map_of_mem _ hr, rfl⟩

/-- Huber's characterization of `Bplus` (Huber 1993 Lemma 3.3(i)): in a complete Hausdorff Tate
Huber pair `(B, Bplus)`, an element `b : B` lies in `Bplus` iff `x.val b ≤ 1` for all
`x : SpaPoint B Bplus`. -/
lemma mem_plus_iff_forall_spa_le_one {B : Type u} [CommRing B] [TopologicalSpace B]
    (hB : IsCompleteTateRing B) (Bplus : Subring B)
    (hBplus : IsRingOfIntegralElements B Bplus) (b : B) :
    b ∈ Bplus ↔ ∀ x : SpaPoint B Bplus, let _ := x.inst; x.val b ≤ 1 := by
  constructor
  · intro hb x; exact x.bounded b hb
  · intro hall
    by_contra hb_not
    rcases exists_tateData_le_Aplus hB.1 Bplus hBplus with ⟨DB, hDR₀_le, hbasB⟩
    let L := Localization.Away b
    let locMap : B →+* L := algebraMap B L
    let invB : L := IsLocalization.Away.invSelf b
    let R : Subring L := Subring.closure (locMap '' (Bplus : Set B) ∪ {invB})
    let ϖR : R := ⟨locMap (DB.ϖ : B), Subring.subset_closure (Or.inl ⟨_, hDR₀_le DB.ϖ_mem, rfl⟩)⟩
    let invBR : R := ⟨invB, Subring.subset_closure (Or.inr rfl)⟩
    let J : Ideal R := Ideal.span {ϖR, invBR}
    -- Prove J ≠ ⊤ using our 4-line geometric-series + monic-polynomial miracle!
    have hJ_ne : J ≠ ⊤ := by
      intro htop
      have h1 : (1 : R) ∈ J := htop ▸ Submodule.mem_top
      rw [Ideal.mem_span_pair] at h1
      rcases h1 with ⟨qR, pR, hqp⟩
      -- Every element of R is a polynomial in invB with coefficients in Bplus!
      have hR_poly : ∀ r : R, ∃ P : Polynomial Bplus,
          (r : L) = Polynomial.eval₂ (locMap.comp Bplus.subtype) invB P := by
        let T : Subring L :=
          { carrier := {y : L | ∃ P : Polynomial Bplus,
              y = Polynomial.eval₂ (locMap.comp Bplus.subtype) invB P}
            zero_mem' := ⟨0, by simp⟩
            one_mem' := ⟨1, by simp⟩
            neg_mem' := by
              rintro _ ⟨P, rfl⟩
              exact ⟨-P, by simp [Polynomial.eval₂_neg]⟩
            add_mem' := by
              rintro _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩
              exact ⟨P₁ + P₂, by simp [Polynomial.eval₂_add]⟩
            mul_mem' := by
              rintro _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩
              exact ⟨P₁ * P₂, by simp [Polynomial.eval₂_mul]⟩ }
        have hle : R ≤ T := by
          rw [Subring.closure_le]
          rintro _ (⟨a, ha, rfl⟩ | rfl)
          · exact ⟨Polynomial.C ⟨a, ha⟩, by simp⟩
          · exact ⟨Polynomial.X, by simp⟩
        intro r; exact hle r.2
      rcases hR_poly qR with ⟨Q, hQ⟩
      rcases hR_poly pR with ⟨P, hP⟩
      let q₀ : Bplus := Q.coeff 0
      have hQ_split : Q = Polynomial.C q₀ + Polynomial.X * Q.divX :=
        (Polynomial.X_mul_divX_add Q).symm.trans (add_comm _ _)
      rcases exists_inv_one_sub_mul_mem_plus hB Bplus hBplus DB hDR₀_le hbasB q₀.2 with
        ⟨u, hu_mem, hu_eq⟩
      let uP : Bplus := ⟨u, hu_mem⟩
      let ϖP : Bplus := ⟨(DB.ϖ : B), hDR₀_le DB.ϖ_mem⟩
      let S : Polynomial Bplus := Polynomial.C uP * (P + Polynomial.C ϖP * Q.divX)
      have h1L : (1 : L) = invB * Polynomial.eval₂ (locMap.comp Bplus.subtype) invB S := by
        have hqpL : (qR : L) * locMap (DB.ϖ : B) + (pR : L) * invB = 1 :=
          congrArg Subtype.val hqp
        rw [hQ, hP, hQ_split, Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_mul,
          Polynomial.eval₂_X] at hqpL
        have hsub : locMap (1 - (DB.ϖ : B) * (q₀ : B)) =
            invB * (Polynomial.eval₂ (locMap.comp Bplus.subtype) invB P +
              locMap (DB.ϖ : B) * Polynomial.eval₂ (locMap.comp Bplus.subtype) invB Q.divX) := by
          rw [map_sub, map_one, map_mul]
          change 1 - locMap (DB.ϖ : B) * locMap (q₀ : B) = _
          have h1' : (locMap (q₀ : B) +
              invB * Polynomial.eval₂ (locMap.comp Bplus.subtype) invB Q.divX) *
                locMap (DB.ϖ : B) +
              Polynomial.eval₂ (locMap.comp Bplus.subtype) invB P * invB = 1 := hqpL
          linear_combination -h1'
        have huL : locMap u * locMap (1 - (DB.ϖ : B) * (q₀ : B)) = 1 := by
          rw [← map_mul, mul_comm, hu_eq, map_one]
        rw [← huL, hsub]
        rw [show S = Polynomial.C uP * (P + Polynomial.C ϖP * Q.divX) from rfl,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_add,
          Polynomial.eval₂_mul, Polynomial.eval₂_C]
        change locMap u * (invB * (Polynomial.eval₂ (locMap.comp Bplus.subtype) invB P +
            locMap (DB.ϖ : B) * Polynomial.eval₂ (locMap.comp Bplus.subtype) invB Q.divX)) =
          invB * (locMap u * (Polynomial.eval₂ (locMap.comp Bplus.subtype) invB P +
            locMap (DB.ϖ : B) * Polynomial.eval₂ (locMap.comp Bplus.subtype) invB Q.divX))
        ring
      -- Clear denominators: multiply by b^(d+1) to get a monic polynomial vanishing at b!
      let d := S.natDegree
      have hmonL : locMap (b ^ (d + 1) -
          ∑ i ∈ Finset.range (d + 1), (S.coeff i : B) * b ^ (d - i)) = 0 := by
        have hbd : locMap b ^ (d + 1) =
            locMap b ^ (d + 1) * (invB * Polynomial.eval₂ (locMap.comp Bplus.subtype) invB S) := by
          rw [← h1L, mul_one]
        rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.mul_sum] at hbd
        have hsinv : locMap b * invB = 1 := IsLocalization.Away.mul_invSelf b
        have hterm : ∀ i ∈ Finset.range (d + 1),
            locMap b ^ (d + 1) * (invB * (locMap (S.coeff i : B) * invB ^ i)) =
            locMap ((S.coeff i : B) * b ^ (d - i)) := by
          intro i hi
          have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hexp : d + 1 = (d - i) + (i + 1) := by omega
          rw [map_mul, map_pow, hexp, pow_add]
          calc locMap b ^ (d - i) * locMap b ^ (i + 1) *
                (invB * (locMap (S.coeff i : B) * invB ^ i))
              = locMap (S.coeff i : B) * locMap b ^ (d - i) * (locMap b * invB) ^ (i + 1) := by
                rw [mul_pow, pow_succ]; ring
            _ = locMap (S.coeff i : B) * locMap b ^ (d - i) := by rw [hsinv, one_pow, mul_one]
        have hsum_eq : locMap b ^ (d + 1) =
            ∑ i ∈ Finset.range (d + 1), locMap ((S.coeff i : B) * b ^ (d - i)) := by
          rw [hbd]
          exact Finset.sum_congr rfl hterm
        rw [map_sub, map_pow, map_sum, ← hsum_eq, sub_self]
      -- Since locMap x = 0 in Localization.Away b, ∃ k, b^k * x = 0 in B!
      have hzero : ∃ k : ℕ, b ^ k * (b ^ (d + 1) -
          ∑ i ∈ Finset.range (d + 1), (S.coeff i : B) * b ^ (d - i)) = 0 := by
        rcases (IsLocalization.map_eq_zero_iff (Submonoid.powers b) L _).mp hmonL with
          ⟨⟨_, k, rfl⟩, hk⟩
        exact ⟨k, hk⟩
      rcases hzero with ⟨k, hk⟩
      have _ : Nontrivial Bplus := ⟨⟨1, 0, fun h => by
        have h10 : (1 : B) = 0 := congrArg Subtype.val h
        have hb0 : b = 0 := by rw [← one_mul b, h10, zero_mul]
        exact hb_not (hb0 ▸ Bplus.zero_mem)⟩⟩
      let poly : Polynomial Bplus :=
        Polynomial.X ^ k * (Polynomial.X ^ (d + 1) -
          ∑ i ∈ Finset.range (d + 1), Polynomial.C (S.coeff i) * Polynomial.X ^ (d - i))
      have hpoly_monic : poly.Monic := by
        refine (Polynomial.monic_X_pow k).mul ?_
        refine Polynomial.monic_of_degree_le (d + 1) ?_ ?_
        · refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
          · rw [Polynomial.degree_X_pow]
          · refine le_trans (Polynomial.degree_sum_le _ _) ?_
            rw [Finset.sup_le_iff]
            intro i _
            refine le_trans (Polynomial.degree_C_mul_X_pow_le _ _) ?_
            exact WithBot.coe_le_coe.mpr (Nat.le_succ_of_le (Nat.sub_le d i))
        · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff]
          have hsum0 : ∑ i ∈ Finset.range (d + 1),
              (Polynomial.C (S.coeff i) * Polynomial.X ^ (d - i)).coeff (d + 1) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have hne : d + 1 ≠ d - i := by omega
            simp [hne]
          rw [hsum0, sub_zero]
      have hpoly_eval : Polynomial.eval₂ (algebraMap Bplus B) b poly = 0 := by
        simp only [poly, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_sub,
          Polynomial.eval₂_finsetSum, Polynomial.eval₂_C]
        exact hk
      exact hb_not (hBplus.2.2 b ⟨poly, hpoly_monic, hpoly_eval⟩)
    rcases J.exists_le_maximal hJ_ne with ⟨n, hn_max, hJ_le_n⟩
    have _ : n.IsMaximal := hn_max
    let S_mult : Submonoid R :=
      { carrier := {r : R | ∃ m : ℕ, ∃ y : R, y ∉ n ∧ r = ϖR ^ m * y}
        one_mem' := ⟨0, 1, fun h1 => hn_max.ne_top ((Ideal.eq_top_iff_one n).mpr h1), by simp⟩
        mul_mem' := by
          rintro _ _ ⟨m₁, y₁, hy₁, rfl⟩ ⟨m₂, y₂, hy₂, rfl⟩
          exact ⟨m₁ + m₂, y₁ * y₂, fun h => (hn_max.isPrime.mem_or_mem h).elim hy₁ hy₂,
            by rw [pow_add]; ring⟩ }
    have hdisj : Disjoint ((⊥ : Ideal R) : Set R) (S_mult : Set R) := by
      rw [Set.disjoint_right]
      rintro _ ⟨m, y, hy, rfl⟩ h0
      have h0L : (locMap (DB.ϖ : B)) ^ m * (y : L) = 0 := by
        have := congrArg Subtype.val (Ideal.mem_bot.mp h0)
        simpa [ϖR] using this
      have hϖL_unit : IsUnit (locMap (DB.ϖ : B)) := (Units.isUnit DB.ϖ).map locMap
      have hy0 : (y : L) = 0 := by
        have hunit_pow : IsUnit ((locMap (DB.ϖ : B)) ^ m) := hϖL_unit.pow m
        rcases hunit_pow with ⟨u, hu⟩
        calc (y : L) = ((u⁻¹ : Lˣ) : L) * ((u : L) * (y : L)) := by rw [← mul_assoc]; simp
          _ = ((u⁻¹ : Lˣ) : L) * 0 := by rw [hu, h0L]
          _ = 0 := mul_zero _
      have hy_eq : y = 0 := Subtype.ext hy0
      exact hy (hy_eq ▸ n.zero_mem)
    rcases Ideal.exists_le_prime_disjoint (⊥ : Ideal R) S_mult hdisj with ⟨p, hp_prime, _, hp_disj⟩
    have _ : p.IsPrime := hp_prime
    have hp_le_n : p ≤ n := by
      intro r hr
      by_contra hrn
      exact Set.disjoint_left.mp hp_disj hr ⟨0, r, hrn, by simp⟩
    have hϖ_not_p : ϖR ∉ p := fun h =>
      Set.disjoint_left.mp hp_disj h
        ⟨1, 1, fun h1 => hn_max.ne_top ((Ideal.eq_top_iff_one n).mpr h1), by simp⟩
    let Rp := R ⧸ p
    have _ : IsDomain Rp := Ideal.Quotient.isDomain p
    let K := FractionRing Rp
    let mkRp : R →+* Rp := Ideal.Quotient.mk p
    let toK : R →+* K := (algebraMap Rp K).comp mkRp
    rcases exists_valuationSubring_of_prime_le_maximal n p hp_le_n with ⟨V, hV_mem, hV_nu⟩
    let ϖP : Bplus := ⟨(DB.ϖ : B), hDR₀_le DB.ϖ_mem⟩
    have hlocB : IsLocalization.Away ϖP B := by
      refine IsLocalization.Away.mk ϖP ?_ ?_ ?_
      · exact Units.isUnit DB.ϖ
      · intro x
        obtain ⟨m, hm⟩ := DB.inv_gen x
        exact ⟨m, ⟨(DB.ϖ : B) ^ m * x, hDR₀_le hm⟩, by
          change x * (DB.ϖ : B) ^ m = (DB.ϖ : B) ^ m * x; ring⟩
      · intro a₁ a₂ heq
        exact ⟨0, by simpa using Subtype.ext heq⟩
    let BplusToR : Bplus →+* R :=
      (locMap.comp Bplus.subtype).codRestrict R
        (fun y => Subring.subset_closure (Or.inl ⟨y.1, y.2, rfl⟩))
    have hBplus_ϖ : BplusToR ϖP = ϖR := rfl
    let gBplus : Bplus →+* K := toK.comp BplusToR
    have hg_ϖ_eq : gBplus ϖP = toK ϖR := by
      change toK (BplusToR ϖP) = toK ϖR
      rw [hBplus_ϖ]
    have hg_ϖ_ne : gBplus ϖP ≠ 0 := by
      intro h0
      rw [hg_ϖ_eq] at h0
      have hmk0 : mkRp ϖR = 0 := IsFractionRing.injective Rp K (by simpa [toK] using h0)
      exact hϖ_not_p ((Ideal.Quotient.eq_zero_iff_mem).mp hmk0)
    let f : B →+* K := IsLocalization.Away.lift (S := B) ϖP (IsUnit.mk0 _ hg_ϖ_ne)
    have hf_plus_eq : ∀ y : Bplus, f (y : B) = toK (BplusToR y) :=
      fun y => IsLocalization.Away.lift_eq (S := B) ϖP (IsUnit.mk0 _ hg_ϖ_ne) y
    have hf_ϖ_eq : f (DB.ϖ : B) = toK ϖR := by
      rw [show (DB.ϖ : B) = (ϖP : B) from rfl, hf_plus_eq, hBplus_ϖ]
    have hf_plus : ∀ y ∈ Bplus, f y ∈ V := fun y hy => by
      rw [show y = ((⟨y, hy⟩ : Bplus) : B) from rfl, hf_plus_eq]
      exact hV_mem (BplusToR ⟨y, hy⟩)
    have hf_ϖ : f (DB.ϖ : B) ∈ V.nonunits := by
      rw [hf_ϖ_eq]
      exact hV_nu ϖR (hJ_le_n (Ideal.subset_span (Set.mem_insert ϖR {invBR})))
    have hfb_inv : f b * toK invBR = 1 := by
      obtain ⟨k, hk⟩ := DB.inv_gen b
      have hk_plus : (DB.ϖ : B) ^ k * b ∈ Bplus := hDR₀_le hk
      let bkP : Bplus := ⟨(DB.ϖ : B) ^ k * b, hk_plus⟩
      have hrelR : BplusToR bkP * invBR = ϖR ^ k := by
        apply Subtype.ext
        change locMap ((DB.ϖ : B) ^ k * b) * invB = locMap (DB.ϖ : B) ^ k
        rw [map_mul, map_pow, mul_assoc, IsLocalization.Away.mul_invSelf b, mul_one]
      have h1 : f ((DB.ϖ : B) ^ k) * (f b * toK invBR) = f ((DB.ϖ : B) ^ k) * 1 := by
        calc f ((DB.ϖ : B) ^ k) * (f b * toK invBR)
            = f ((DB.ϖ : B) ^ k * b) * toK invBR := by rw [map_mul]; ring
          _ = toK (BplusToR bkP) * toK invBR := by
              rw [show (DB.ϖ : B) ^ k * b = (bkP : B) from rfl, hf_plus_eq]
          _ = toK (BplusToR bkP * invBR) := (map_mul toK _ _).symm
          _ = toK (ϖR ^ k) := by rw [hrelR]
          _ = f ((DB.ϖ : B) ^ k) * 1 := by
              rw [mul_one, map_pow, map_pow, hf_ϖ_eq]
      have hϖK_ne : f ((DB.ϖ : B) ^ k) ≠ 0 := by
        rw [map_pow, hf_ϖ_eq, ← hg_ϖ_eq]
        exact pow_ne_zero k hg_ϖ_ne
      exact mul_left_cancel₀ hϖK_ne h1
    have hfb_ne : f b ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfb_inv; exact zero_ne_one hfb_inv
    have hinv_eq : (f b)⁻¹ = toK invBR := by
      calc (f b)⁻¹ = (f b)⁻¹ * (f b * toK invBR) := by rw [hfb_inv, mul_one]
        _ = toK invBR := by rw [← mul_assoc, inv_mul_cancel₀ hfb_ne, one_mul]
    have hinv_nu : (f b)⁻¹ ∈ V.nonunits := by
      rw [hinv_eq]
      exact hV_nu invBR (hJ_le_n (Ideal.subset_span (Set.mem_insert_of_mem ϖR rfl)))
    rcases spaPoint_of_valuationSubring hB.1 Bplus hBplus DB hDR₀_le hbasB f V hf_plus hf_ϖ with
      ⟨x, _, hx_gt⟩
    let _ := x.inst
    exact not_lt_of_ge (hall x) (hx_gt b hfb_ne hinv_nu)

/-- Pull back a `SpaPoint` along a continuous morphism of Huber pairs. -/
def SpaPoint.comap {A : Type u} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}
    {B : Type u} [CommRing B] [TopologicalSpace B] {Bplus : Subring B}
    (φ : A →+* B) (hφ_cont : Continuous φ) (hφ_plus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (x : SpaPoint B Bplus) : SpaPoint A Aplus :=
  let _ := x.inst
  { Γ := x.Γ
    inst := x.inst
    val := x.val.comap φ
    continuous := fun a ha => by
      have hopen := x.continuous (φ a) ha
      exact hopen.preimage hφ_cont
    bounded := fun a ha => x.bounded (φ a) (hφ_plus a ha) }

/-- If `U(T₁/s₁) ⊆ U(T₀/s₀)` in `Spa(A, Aplus)`, then any rational localization `(B₁, B₁plus, φ₁)`
of `(T₁, s₁)` receives a unique continuous Huber-pair restriction homomorphism from any rational
localization `(B₀, B₀plus, φ₀)` of `(T₀, s₀)`. -/
lemma exists_unique_restriction_of_subset
    {A : Type u} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}
    {T₀ T₁ : Set A} {s₀ s₁ : A}
    (hsub : ∀ x : SpaPoint A Aplus, InRational T₁ s₁ x → InRational T₀ s₀ x)
    {B₀ : Type u} [CommRing B₀] [TopologicalSpace B₀] {B₀plus : Subring B₀} {φ₀ : A →+* B₀}
    (hloc₀ : IsRationalLoc A Aplus T₀ s₀ B₀ B₀plus φ₀)
    {B₁ : Type u} [CommRing B₁] [TopologicalSpace B₁] {B₁plus : Subring B₁} {φ₁ : A →+* B₁}
    (hloc₁ : IsRationalLoc A Aplus T₁ s₁ B₁ B₁plus φ₁) :
    ∃! res : B₀ →+* B₁,
      Continuous res ∧ (∀ b ∈ B₀plus, res b ∈ B₁plus) ∧ res.comp φ₀ = φ₁ := by
  have hB₁_comp := hloc₁.1
  have hB₁_plus := hloc₁.2.1
  have hφ₁_cont := hloc₁.2.2.1
  have hφ₁_plus := hloc₁.2.2.2.1
  rcases hloc₁.2.2.2.2.1 with ⟨u₁, hu₁_eq, hu₁_T⟩
  -- Every SpaPoint of (B₁, B₁plus) pulls back to a point in U(T₁/s₁) ⊆ U(T₀/s₀)!
  have hpull : ∀ x : SpaPoint B₁ B₁plus,
      InRational T₀ s₀ (SpaPoint.comap φ₁ hφ₁_cont hφ₁_plus x) := by
    intro x
    apply hsub
    let _ := x.inst
    have hxs₁ : x.val (φ₁ s₁) ≠ 0 := by
      intro h0
      have hmul : x.val (φ₁ s₁) * x.val ((u₁⁻¹ : B₁ˣ) : B₁) = 1 := by
        rw [← map_mul, ← hu₁_eq, Units.mul_inv, map_one]
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    refine ⟨hxs₁, fun t ht => ?_⟩
    have hle1 : x.val (φ₁ t * ((u₁⁻¹ : B₁ˣ) : B₁)) ≤ 1 := x.bounded _ (hu₁_T t ht)
    rw [map_mul] at hle1
    have hmul : x.val (φ₁ s₁) * x.val ((u₁⁻¹ : B₁ˣ) : B₁) = 1 := by
      rw [← map_mul, ← hu₁_eq, Units.mul_inv, map_one]
    calc x.val (φ₁ t) = x.val (φ₁ t) * (x.val (φ₁ s₁) * x.val ((u₁⁻¹ : B₁ˣ) : B₁)) := by
          rw [hmul, mul_one]
      _ = (x.val (φ₁ t) * x.val ((u₁⁻¹ : B₁ˣ) : B₁)) * x.val (φ₁ s₁) := by
          rw [mul_comm (x.val (φ₁ s₁)), ← mul_assoc]
      _ ≤ 1 * x.val (φ₁ s₁) := by gcongr
      _ = x.val (φ₁ s₁) := one_mul _
  have hunit_s₀ : IsUnit (φ₁ s₀) := by
    by_contra hnot
    have hspan_ne : Ideal.span {φ₁ s₀} ≠ ⊤ := by
      intro htop
      exact hnot (Ideal.span_singleton_eq_top.mp htop)
    rcases (Ideal.span {φ₁ s₀}).exists_le_maximal hspan_ne with ⟨m, hm_max, hle⟩
    rcases exists_spa_of_maximal hB₁_comp B₁plus hB₁_plus m hm_max with ⟨x, hx⟩
    have hmem : φ₁ s₀ ∈ m := hle (Ideal.subset_span rfl)
    exact (hpull x).1 (hx (φ₁ s₀) hmem)
  rcases hunit_s₀ with ⟨v₀, hv₀_eq⟩
  have hv₀_T : ∀ t ∈ T₀, φ₁ t * ((v₀⁻¹ : B₁ˣ) : B₁) ∈ B₁plus := by
    intro t ht
    rw [mem_plus_iff_forall_spa_le_one hB₁_comp B₁plus hB₁_plus]
    intro x
    let _ := x.inst
    have hle : x.val (φ₁ t) ≤ x.val (φ₁ s₀) := (hpull x).2 t ht
    have hmul : x.val (φ₁ s₀) * x.val ((v₀⁻¹ : B₁ˣ) : B₁) = 1 := by
      rw [← map_mul, ← hv₀_eq, Units.mul_inv, map_one]
    rw [map_mul]
    calc x.val (φ₁ t) * x.val ((v₀⁻¹ : B₁ˣ) : B₁)
        ≤ x.val (φ₁ s₀) * x.val ((v₀⁻¹ : B₁ˣ) : B₁) := by gcongr
      _ = 1 := hmul
  exact hloc₀.2.2.2.2.2 B₁ B₁plus φ₁ hB₁_comp hB₁_plus hφ₁_cont hφ₁_plus ⟨v₀, hv₀_eq, hv₀_T⟩

/-- Two rational localizations of the same rational subset are canonically homeomorphic
and ring-isomorphic (preserving `Bplus` and `φ`). -/
lemma isRationalLoc_equiv
    {A : Type u} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}
    {T : Set A} {s : A}
    {B₁ : Type u} [CommRing B₁] [TopologicalSpace B₁] {B₁plus : Subring B₁} {φ₁ : A →+* B₁}
    (hloc₁ : IsRationalLoc A Aplus T s B₁ B₁plus φ₁)
    {B₂ : Type u} [CommRing B₂] [TopologicalSpace B₂] {B₂plus : Subring B₂} {φ₂ : A →+* B₂}
    (hloc₂ : IsRationalLoc A Aplus T s B₂ B₂plus φ₂) :
    ∃ (e : B₁ ≃+* B₂),
      Continuous e ∧ Continuous e.symm ∧
      (∀ b ∈ B₁plus, e b ∈ B₂plus) ∧ (∀ b ∈ B₂plus, e.symm b ∈ B₁plus) ∧
      e.toRingHom.comp φ₁ = φ₂ ∧ e.symm.toRingHom.comp φ₂ = φ₁ := by
  rcases hloc₁.2.2.2.2.2 B₂ B₂plus φ₂ hloc₂.1 hloc₂.2.1 hloc₂.2.2.1 hloc₂.2.2.2.1
    hloc₂.2.2.2.2.1 with ⟨f, ⟨hf_cont, hf_plus, hf_φ⟩, _⟩
  rcases hloc₂.2.2.2.2.2 B₁ B₁plus φ₁ hloc₁.1 hloc₁.2.1 hloc₁.2.2.1 hloc₁.2.2.2.1
    hloc₁.2.2.2.2.1 with ⟨g, ⟨hg_cont, hg_plus, hg_φ⟩, _⟩
  have hgf : g.comp f = RingHom.id B₁ := by
    rcases hloc₁.2.2.2.2.2 B₁ B₁plus φ₁ hloc₁.1 hloc₁.2.1 hloc₁.2.2.1 hloc₁.2.2.2.1
      hloc₁.2.2.2.2.1 with ⟨id1, _, huniq⟩
    have h1 := huniq (g.comp f) ⟨hg_cont.comp hf_cont, fun b hb => hg_plus _ (hf_plus b hb), by
      rw [RingHom.comp_assoc, hf_φ, hg_φ]⟩
    have h2 := huniq (RingHom.id B₁) ⟨continuous_id, fun _ hb => hb, RingHom.id_comp φ₁⟩
    exact h1.trans h2.symm
  have hfg : f.comp g = RingHom.id B₂ := by
    rcases hloc₂.2.2.2.2.2 B₂ B₂plus φ₂ hloc₂.1 hloc₂.2.1 hloc₂.2.2.1 hloc₂.2.2.2.1
      hloc₂.2.2.2.2.1 with ⟨id2, _, huniq⟩
    have h1 := huniq (f.comp g) ⟨hf_cont.comp hg_cont, fun b hb => hf_plus _ (hg_plus b hb), by
      rw [RingHom.comp_assoc, hg_φ, hf_φ]⟩
    have h2 := huniq (RingHom.id B₂) ⟨continuous_id, fun _ hb => hb, RingHom.id_comp φ₂⟩
    exact h1.trans h2.symm
  let e : B₁ ≃+* B₂ := RingEquiv.ofRingHom f g hfg hgf
  exact ⟨e, hf_cont, hg_cont, hf_plus, hg_plus, hf_φ, hg_φ⟩

end MO344770Proof


namespace MO344770Proof

open OMA.S_mo_344770 Filter Topology

/-! ### Section 5a: Transitivity of Rational Localizations & Alain's Lemma -/

/-- A Tate ring is uniform if its set of power-bounded elements is bounded. -/
def IsUniform (A : Type u) [CommRing A] [TopologicalSpace A] : Prop :=
  IsBounded (powerBoundedSet A)

/-- A Tate Huber pair `(A, Aplus)` is stably uniform if every rational localization of
`(A, Aplus)` is uniform. -/
def IsStablyUniformPair (A : Type u) [CommRing A] [TopologicalSpace A] (Aplus : Subring A) : Prop :=
  ∀ (T : Set A) (s : A), T.Finite → Ideal.span T = ⊤ →
    ∀ (B : Type u) [CommRing B] [TopologicalSpace B] (Bplus : Subring B) (φ : A →+* B),
      IsRationalLoc A Aplus T s B Bplus φ → IsUniform B

/-- A Tate ring is stably uniform if every rational localization of `(A, A⁺)` (for every ring of
integral elements `A⁺`) is uniform. -/
def IsStablyUniform (A : Type u) [CommRing A] [TopologicalSpace A] : Prop :=
  ∀ (Aplus : Subring A), IsRingOfIntegralElements A Aplus → IsStablyUniformPair A Aplus

/-- Uniformity is invariant under continuous ring equivalences with continuous inverse. -/
lemma isUniform_of_equiv {A : Type u} [CommRing A] [TopologicalSpace A]
    {B : Type u} [CommRing B] [TopologicalSpace B]
    (e : A ≃+* B) (he : Continuous e) (he_inv : Continuous e.symm)
    (hA : IsUniform A) : IsUniform B := by
  intro U hU
  have hpre : e ⁻¹' U ∈ nhds (0 : A) := by
    have hca : ContinuousAt e (0 : A) := he.continuousAt
    rw [ContinuousAt, map_zero] at hca
    exact hca hU
  rcases hA (e ⁻¹' U) hpre with ⟨V, hV, hVpb⟩
  have hV' : e.symm ⁻¹' V ∈ nhds (0 : B) := by
    have hca : ContinuousAt e.symm (0 : B) := he_inv.continuousAt
    rw [ContinuousAt, map_zero] at hca
    exact hca hV
  refine ⟨e.symm ⁻¹' V, hV', fun v hv s hs => ?_⟩
  have hs_A : e.symm s ∈ powerBoundedSet A := by
    intro W hW
    have hW' : e.symm ⁻¹' W ∈ nhds (0 : B) := by
      have hca : ContinuousAt e.symm (0 : B) := he_inv.continuousAt
      rw [ContinuousAt, map_zero] at hca
      exact hca hW
    rcases hs (e.symm ⁻¹' W) hW' with ⟨W₀, hW₀, hW₀s⟩
    have hW₀' : e ⁻¹' W₀ ∈ nhds (0 : A) := by
      have hca : ContinuousAt e (0 : A) := he.continuousAt
      rw [ContinuousAt, map_zero] at hca
      exact hca hW₀
    refine ⟨e ⁻¹' W₀, hW₀', ?_⟩
    rintro w hw _ ⟨n, rfl⟩
    have hmem := hW₀s (e w) hw (s ^ n) ⟨n, rfl⟩
    change e.symm (e w * s ^ n) ∈ W at hmem
    rw [map_mul, e.symm_apply_apply, map_pow] at hmem
    exact hmem
  have hmem := hVpb (e.symm v) hv (e.symm s) hs_A
  change e (e.symm v * e.symm s) ∈ U at hmem
  rw [map_mul, e.apply_symm_apply, e.apply_symm_apply] at hmem
  exact hmem

/-- On a Tate ring, every continuous valuation `x : SpaPoint A Aplus` satisfies
`0 < x.val ϖ < 1`. -/
lemma spaPoint_val_varpi {A : Type u} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}
    (D : TateData A)
    (hbasA : HasBasis (nhds (0 : A)) (fun _ : ℕ => True) (fun m => (D.grp m : Set A)))
    (x : SpaPoint A Aplus) :
    let _ := x.inst
    x.val (D.ϖ : A) ≠ 0 ∧ x.val (D.ϖ : A) < 1 := by
  let _ := x.inst
  have hne : x.val (D.ϖ : A) ≠ 0 := by
    intro h0
    have hmul : x.val (D.ϖ : A) * x.val ((D.ϖ⁻¹ : Aˣ) : A) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  refine ⟨hne, ?_⟩
  have hopen : IsOpen {z : A | x.val z < x.val (1 : A)} :=
    x.continuous 1 (by rw [map_one]; exact one_ne_zero)
  have h0mem : (0 : A) ∈ {z : A | x.val z < x.val (1 : A)} := by
    change x.val 0 < x.val 1
    rw [map_zero, map_one]
    exact zero_lt_one
  rcases hbasA.mem_iff.mp (hopen.mem_nhds h0mem) with ⟨m, -, hm⟩
  have hlt_pow : x.val ((D.ϖ : A) ^ m) < 1 := by
    have := hm (D.pow_varpi_mem_grp m)
    simpa [map_one] using this
  by_contra hnot
  have hge : (1 : x.Γ) ≤ x.val (D.ϖ : A) := le_of_not_gt hnot
  have hge_pow : (1 : x.Γ) ≤ x.val ((D.ϖ : A) ^ m) := by
    rw [map_pow]
    exact one_le_pow₀ hge
  exact not_lt_of_ge hge_pow hlt_pow

/-- `IsRationalLoc` depends only on the rational subset `InRational T s` in `Spa(A, Aplus)`. -/
lemma isRationalLoc_of_same_subset
    {A : Type u} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}
    {T₁ T₂ : Set A} {s₁ s₂ : A}
    (hsame : ∀ x : SpaPoint A Aplus, InRational T₁ s₁ x ↔ InRational T₂ s₂ x)
    {B : Type u} [CommRing B] [TopologicalSpace B] {Bplus : Subring B} {φ : A →+* B}
    (hloc : IsRationalLoc A Aplus T₁ s₁ B Bplus φ) :
    IsRationalLoc A Aplus T₂ s₂ B Bplus φ := by
  have hconvert :
      ∀ (C : Type u) [CommRing C] [TopologicalSpace C] (Cplus : Subring C) (ψ : A →+* C),
      IsCompleteTateRing C → IsRingOfIntegralElements C Cplus →
      Continuous ψ → (∀ a ∈ Aplus, ψ a ∈ Cplus) →
      ∀ (Ta Tb : Set A) (sa sb : A),
      (∀ x : SpaPoint A Aplus, InRational Ta sa x → InRational Tb sb x) →
      (∃ u : Cˣ, (u : C) = ψ sa ∧ ∀ t ∈ Ta, ψ t * ((u⁻¹ : Cˣ) : C) ∈ Cplus) →
      (∃ v : Cˣ, (v : C) = ψ sb ∧ ∀ t ∈ Tb, ψ t * ((v⁻¹ : Cˣ) : C) ∈ Cplus) := by
    intro C _ _ Cplus ψ hC hCplus hψ_cont hψ_plus Ta Tb sa sb hsub ⟨u, hu_eq, hu_T⟩
    have hpull : ∀ x : SpaPoint C Cplus,
        InRational Tb sb (SpaPoint.comap ψ hψ_cont hψ_plus x) := by
      intro x
      apply hsub
      let _ := x.inst
      have hxsa : x.val (ψ sa) ≠ 0 := by
        intro h0
        have hmul : x.val (ψ sa) * x.val ((u⁻¹ : Cˣ) : C) = 1 := by
          rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
        rw [h0, zero_mul] at hmul
        exact zero_ne_one hmul
      refine ⟨hxsa, fun t ht => ?_⟩
      have hle1 : x.val (ψ t * ((u⁻¹ : Cˣ) : C)) ≤ 1 := x.bounded _ (hu_T t ht)
      rw [map_mul] at hle1
      have hmul : x.val (ψ sa) * x.val ((u⁻¹ : Cˣ) : C) = 1 := by
        rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
      calc x.val (ψ t) = x.val (ψ t) * (x.val (ψ sa) * x.val ((u⁻¹ : Cˣ) : C)) := by
            rw [hmul, mul_one]
        _ = (x.val (ψ t) * x.val ((u⁻¹ : Cˣ) : C)) * x.val (ψ sa) := by
            rw [mul_comm (x.val (ψ sa)), ← mul_assoc]
        _ ≤ 1 * x.val (ψ sa) := by gcongr
        _ = x.val (ψ sa) := one_mul _
    have hunit : IsUnit (ψ sb) := by
      by_contra hnot
      have hne : Ideal.span {ψ sb} ≠ ⊤ := fun htop => hnot (Ideal.span_singleton_eq_top.mp htop)
      rcases (Ideal.span {ψ sb}).exists_le_maximal hne with ⟨m, hm_max, hle⟩
      rcases exists_spa_of_maximal hC Cplus hCplus m hm_max with ⟨x, hx⟩
      exact (hpull x).1 (hx (ψ sb) (hle (Ideal.subset_span rfl)))
    rcases hunit with ⟨v, hv_eq⟩
    refine ⟨v, hv_eq, fun t ht => ?_⟩
    rw [mem_plus_iff_forall_spa_le_one hC Cplus hCplus]
    intro x
    let _ := x.inst
    have hle : x.val (ψ t) ≤ x.val (ψ sb) := (hpull x).2 t ht
    have hmul : x.val (ψ sb) * x.val ((v⁻¹ : Cˣ) : C) = 1 := by
      rw [← map_mul, ← hv_eq, Units.mul_inv, map_one]
    rw [map_mul]
    calc x.val (ψ t) * x.val ((v⁻¹ : Cˣ) : C)
        ≤ x.val (ψ sb) * x.val ((v⁻¹ : Cˣ) : C) := by gcongr
      _ = 1 := hmul
  refine ⟨hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2.1,
    hconvert B Bplus φ hloc.1 hloc.2.1 hloc.2.2.1 hloc.2.2.2.1 T₁ T₂ s₁ s₂
      (fun x => (hsame x).mp) hloc.2.2.2.2.1, ?_⟩
  intro C _ _ Cplus ψ hC hCplus hψ_cont hψ_plus hv₂
  exact hloc.2.2.2.2.2 C Cplus ψ hC hCplus hψ_cont hψ_plus
    (hconvert C Cplus ψ hC hCplus hψ_cont hψ_plus T₂ T₁ s₂ s₁ (fun x => (hsame x).mpr) hv₂)

/-- Transitivity of `IsRationalLoc` when `s₀ ∈ T₀` and `s₁ ∈ T₁`. -/
lemma isRationalLoc_trans
    {A : Type u} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}
    {T₀ T₁ : Set A} {s₀ s₁ : A} (hs₀ : s₀ ∈ T₀) (hs₁ : s₁ ∈ T₁)
    {B : Type u} [CommRing B] [TopologicalSpace B] {Bplus : Subring B} {φ : A →+* B}
    (hlocB : IsRationalLoc A Aplus T₀ s₀ B Bplus φ)
    {C : Type u} [CommRing C] [TopologicalSpace C] {Cplus : Subring C} {ψ : B →+* C}
    (hlocC : IsRationalLoc B Bplus (φ '' T₁) (φ s₁) C Cplus ψ) :
    IsRationalLoc A Aplus (setMul T₀ T₁) (s₀ * s₁) C Cplus (ψ.comp φ) := by
  rcases hlocB.2.2.2.2.1 with ⟨u₀, hu₀_eq, hu₀_T⟩
  rcases hlocC.2.2.2.2.1 with ⟨u₁, hu₁_eq, hu₁_T⟩
  let u₀C : Cˣ := Units.map ψ.toMonoidHom u₀
  let uProd : Cˣ := u₀C * u₁
  have huProd_eq : (uProd : C) = (ψ.comp φ) (s₀ * s₁) := by
    change ψ (u₀ : B) * (u₁ : C) = ψ (φ (s₀ * s₁))
    rw [hu₀_eq, hu₁_eq, map_mul, map_mul]
  have huProd_T : ∀ t ∈ setMul T₀ T₁, (ψ.comp φ) t * ((uProd⁻¹ : Cˣ) : C) ∈ Cplus := by
    rintro _ ⟨t₀, ht₀, t₁, ht₁, rfl⟩
    have heq : (ψ.comp φ) (t₀ * t₁) * ((uProd⁻¹ : Cˣ) : C) =
        ψ (φ t₀ * ((u₀⁻¹ : Bˣ) : B)) * (ψ (φ t₁) * ((u₁⁻¹ : Cˣ) : C)) := by
      change ψ (φ (t₀ * t₁)) * (((u₁⁻¹ : Cˣ) : C) * ψ ((u₀⁻¹ : Bˣ) : B)) = _
      rw [map_mul, map_mul, map_mul]
      ring
    rw [heq]
    exact Cplus.mul_mem (hlocC.2.2.2.1 _ (hu₀_T t₀ ht₀)) (hu₁_T (φ t₁) ⟨t₁, ht₁, rfl⟩)
  refine ⟨hlocC.1, hlocC.2.1, hlocC.2.2.1.comp hlocB.2.2.1,
    fun a ha => hlocC.2.2.2.1 _ (hlocB.2.2.2.1 a ha), ⟨uProd, huProd_eq, huProd_T⟩, ?_⟩
  intro E _ _ Eplus γ hE hEplus hγ_cont hγ_plus ⟨w, hw_eq, hw_T⟩
  have hγ_s₀_unit : IsUnit (γ s₀) := by
    have hmul : IsUnit (γ s₀ * γ s₁) := by rw [← map_mul, ← hw_eq]; exact Units.isUnit w
    exact isUnit_of_mul_isUnit_left hmul
  have hγ_s₁_unit : IsUnit (γ s₁) := by
    have hmul : IsUnit (γ s₀ * γ s₁) := by rw [← map_mul, ← hw_eq]; exact Units.isUnit w
    exact isUnit_of_mul_isUnit_right hmul
  rcases hγ_s₀_unit with ⟨w₀, hw₀_eq⟩
  rcases hγ_s₁_unit with ⟨w₁, hw₁_eq⟩
  have hw_eq_prod : w = w₀ * w₁ := by
    apply Units.ext
    change (w : E) = (w₀ : E) * (w₁ : E)
    rw [hw_eq, map_mul, hw₀_eq, hw₁_eq]
  have hw₀_T : ∀ t ∈ T₀, γ t * ((w₀⁻¹ : Eˣ) : E) ∈ Eplus := by
    intro t ht
    have hmem := hw_T (t * s₁) ⟨t, ht, s₁, hs₁, rfl⟩
    have heq : γ (t * s₁) * ((w⁻¹ : Eˣ) : E) = γ t * ((w₀⁻¹ : Eˣ) : E) := by
      rw [hw_eq_prod, mul_inv_rev, Units.val_mul, map_mul, ← hw₁_eq]
      calc γ t * (w₁ : E) * (((w₁⁻¹ : Eˣ) : E) * ((w₀⁻¹ : Eˣ) : E))
          = γ t * ((w₁ : E) * ((w₁⁻¹ : Eˣ) : E)) * ((w₀⁻¹ : Eˣ) : E) := by ring
        _ = γ t * ((w₀⁻¹ : Eˣ) : E) := by rw [Units.mul_inv, mul_one]
    rwa [heq] at hmem
  rcases hlocB.2.2.2.2.2 E Eplus γ hE hEplus hγ_cont hγ_plus ⟨w₀, hw₀_eq, hw₀_T⟩ with
    ⟨χB, ⟨hχB_cont, hχB_plus, hχB_comp⟩, hχB_uniq⟩
  have hw₁_T : ∀ t ∈ φ '' T₁, χB t * ((w₁⁻¹ : Eˣ) : E) ∈ Eplus := by
    rintro _ ⟨t₁, ht₁, rfl⟩
    have hmem := hw_T (s₀ * t₁) ⟨s₀, hs₀, t₁, ht₁, rfl⟩
    have hχB_t₁ : χB (φ t₁) = γ t₁ := RingHom.congr_fun hχB_comp t₁
    rw [hχB_t₁]
    have heq : γ (s₀ * t₁) * ((w⁻¹ : Eˣ) : E) = γ t₁ * ((w₁⁻¹ : Eˣ) : E) := by
      rw [hw_eq_prod, mul_inv_rev, Units.val_mul, map_mul, ← hw₀_eq]
      calc (w₀ : E) * γ t₁ * (((w₁⁻¹ : Eˣ) : E) * ((w₀⁻¹ : Eˣ) : E))
          = ((w₀ : E) * ((w₀⁻¹ : Eˣ) : E)) * (γ t₁ * ((w₁⁻¹ : Eˣ) : E)) := by ring
        _ = γ t₁ * ((w₁⁻¹ : Eˣ) : E) := by rw [Units.mul_inv, one_mul]
    rwa [heq] at hmem
  have hw₁_eqB : (w₁ : E) = χB (φ s₁) := by
    rw [hw₁_eq]; exact (RingHom.congr_fun hχB_comp s₁).symm
  rcases hlocC.2.2.2.2.2 E Eplus χB hE hEplus hχB_cont hχB_plus ⟨w₁, hw₁_eqB, hw₁_T⟩ with
    ⟨χC, ⟨hχC_cont, hχC_plus, hχC_comp⟩, hχC_uniq⟩
  refine ⟨χC, ⟨hχC_cont, hχC_plus, ?_⟩, ?_⟩
  · calc χC.comp (ψ.comp φ) = (χC.comp ψ).comp φ := rfl
      _ = χB.comp φ := by rw [hχC_comp]
      _ = γ := hχB_comp
  · intro χ' ⟨hχ'_cont, hχ'_plus, hχ'_comp⟩
    have hχ'ψ : χ'.comp ψ = χB := hχB_uniq (χ'.comp ψ)
      ⟨hχ'_cont.comp hlocC.2.2.1, fun b hb => hχ'_plus _ (hlocC.2.2.2.1 b hb), hχ'_comp⟩
    exact hχC_uniq χ' ⟨hχ'_cont, hχ'_plus, hχ'ψ⟩

/-- Helper: `InRational (insert s T) s x ↔ InRational T s x`. -/
lemma inRational_insert_self {A : Type u} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}
    (T : Set A) (s : A) (x : SpaPoint A Aplus) :
    InRational (insert s T) s x ↔ InRational T s x := by
  let _ := x.inst
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, fun t ht => h2 t (Set.mem_insert_of_mem s ht)⟩
  · intro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro t (rfl | ht)
    · exact le_rfl
    · exact h2 t ht

/-- Density of `φ(A)[1/φ(s₀)]` in any rational localization `(B, Bplus, φ)` of `(T₀, s₀)`. -/
lemma isRationalLoc_dense
    {A : Type u} [CommRing A] [TopologicalSpace A]
    (hA : IsTateRing A) (Aplus : Subring A) (hAplus : IsRingOfIntegralElements A Aplus)
    {T₀ : Set A} {s₀ : A} (hT₀ : T₀.Finite) (hspan₀ : Ideal.span T₀ = ⊤)
    {B : Type u} [CommRing B] [TopologicalSpace B] {Bplus : Subring B} {φ : A →+* B}
    (hlocB : IsRationalLoc A Aplus T₀ s₀ B Bplus φ)
    (u₀ : Bˣ) (hu₀ : (u₀ : B) = φ s₀) :
    ∀ (b : B) (U : Set B), U ∈ nhds (0 : B) →
      ∃ (d : ℕ) (a : A), b - φ a * ((u₀⁻¹ : Bˣ) : B) ^ d ∈ U := by
  classical
  rcases exists_tateData_le_Aplus hA Aplus hAplus with ⟨D, hDR₀_le, hbasA⟩
  let L := Localization.Away s₀
  let DL : TateData L := ratLocPreData D T₀ s₀ hspan₀
  let B₀ := TateCompletion.Completion DL
  let DB₀ : TateData B₀ := TateCompletion.completionData DL
  let _ : TopologicalSpace B₀ := DB₀.topology
  let ι : L →+* B₀ := TateCompletion.toCompletion DL
  let φ₀ : A →+* B₀ := ι.comp (algebraMap A L)
  have hloc₀ := canonical_isRationalLoc hA Aplus hAplus D hDR₀_le hbasA T₀ s₀ hT₀ hspan₀
  rcases isRationalLoc_equiv hloc₀ hlocB with ⟨e, he_cont, _, _, _, he_comp, _⟩
  have he_inv : e (ι (IsLocalization.Away.invSelf s₀)) = ((u₀⁻¹ : Bˣ) : B) := by
    have hmul : (u₀ : B) * e (ι (IsLocalization.Away.invSelf s₀)) = 1 := by
      have hs : e (ι (algebraMap A L s₀)) = (u₀ : B) := by
        rw [hu₀]; exact RingHom.congr_fun he_comp s₀
      rw [← hs, ← map_mul, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, map_one]
    calc e (ι (IsLocalization.Away.invSelf s₀))
        = ((u₀⁻¹ : Bˣ) : B) * ((u₀ : B) * e (ι (IsLocalization.Away.invSelf s₀))) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u₀⁻¹ : Bˣ) : B) := by rw [hmul, mul_one]
  intro b U hU
  have hpre : e ⁻¹' U ∈ @nhds B₀ DB₀.topology 0 := by
    have hca : @ContinuousAt B₀ B DB₀.topology _ e 0 := he_cont.continuousAt
    rw [ContinuousAt, map_zero] at hca
    exact hca hU
  rcases DB₀.hasBasis_nhds_zero.mem_iff.mp hpre with ⟨m, _, hm⟩
  rcases TateCompletion.mkCompletion_surjective DL (e.symm b) with ⟨seq, hseq⟩
  rcases TateCompletion.exists_approx_of_mk DL seq m with ⟨y, hy⟩
  rw [hseq] at hy
  rcases IsLocalization.Away.surj s₀ y with ⟨d, a, hya⟩
  have hy_eq : y = algebraMap A L a * (IsLocalization.Away.invSelf s₀) ^ d := by
    calc y = y * ((algebraMap A L s₀) ^ d * (IsLocalization.Away.invSelf s₀) ^ d) := by
          rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
      _ = (y * (algebraMap A L s₀) ^ d) * (IsLocalization.Away.invSelf s₀) ^ d := by ring
      _ = algebraMap A L a * (IsLocalization.Away.invSelf s₀) ^ d := by rw [hya]
  refine ⟨d, a, ?_⟩
  have hmem : e (e.symm b - ι y) ∈ U := hm hy
  have heq : e (e.symm b - ι y) = b - φ a * ((u₀⁻¹ : Bˣ) : B) ^ d := by
    rw [map_sub, e.apply_symm_apply, hy_eq, map_mul, map_pow, map_mul, map_pow, he_inv]
    have ha : e (ι (algebraMap A L a)) = φ a := RingHom.congr_fun he_comp a
    rw [ha]
  rwa [heq] at hmem

/-- Huber (1993) Prop. 3.8(iv): every rational localization of a rational localization of
`(A, Aplus)` is itself a rational localization of `(A, Aplus)`. -/
lemma ratLoc_of_ratLoc_is_ratLoc
    {A : Type u} [CommRing A] [TopologicalSpace A]
    (hA : IsTateRing A) (Aplus : Subring A) (hAplus : IsRingOfIntegralElements A Aplus)
    {T₀ : Set A} {s₀ : A} (hT₀ : T₀.Finite) (hspan₀ : Ideal.span T₀ = ⊤)
    {B : Type u} [CommRing B] [TopologicalSpace B] {Bplus : Subring B} {φ : A →+* B}
    (hlocB : IsRationalLoc A Aplus T₀ s₀ B Bplus φ)
    {T₁ : Set B} {s₁ : B} (hT₁ : T₁.Finite) (hspan₁ : Ideal.span T₁ = ⊤)
    {C : Type u} [CommRing C] [TopologicalSpace C] {Cplus : Subring C} {ψ : B →+* C}
    (hlocC : IsRationalLoc B Bplus T₁ s₁ C Cplus ψ) :
    ∃ (TA : Set A) (sA : A), TA.Finite ∧ Ideal.span TA = ⊤ ∧
      IsRationalLoc A Aplus TA sA C Cplus (ψ.comp φ) := by
  classical
  rcases exists_tateData_le_Aplus hA Aplus hAplus with ⟨D, _, hbasA⟩
  rcases exists_tateData_le_Aplus hlocB.1.1 Bplus hlocB.2.1 with ⟨DB, hDB₀_le, hbasB⟩
  rcases hlocB.2.2.2.2.1 with ⟨u₀, hu₀_eq, _⟩
  let T₁' : Set B := insert s₁ T₁
  have hT₁' : T₁'.Finite := hT₁.insert s₁
  let F : Finset B := hT₁'.toFinset
  have hs₁F : s₁ ∈ F := hT₁'.mem_toFinset.mpr (Set.mem_insert s₁ T₁)
  have hspanF : Ideal.span (F : Set B) = ⊤ := by
    rw [hT₁'.coe_toFinset]
    exact top_unique (hspan₁ ▸ Ideal.span_mono (Set.subset_insert s₁ T₁))
  have h1mem : (1 : B) ∈ Ideal.span (F : Set B) := by rw [hspanF]; trivial
  rcases Submodule.mem_span_set.mp h1mem with ⟨c, hc_supp, hc_sum⟩
  have hc_sumF : ∑ t ∈ F, c t * t = 1 := by
    have hsub : c.support ⊆ F := fun t ht => Finset.mem_coe.mp (hc_supp ht)
    have h1 : ∑ t ∈ c.support, c t * t = 1 := by
      simpa [Finsupp.sum, smul_eq_mul] using hc_sum
    rw [← h1]
    exact (Finset.sum_subset hsub fun t _ ht => by simp [Finsupp.notMem_support_iff.mp ht]).symm
  have hMc' : ∀ t : B, ∃ m : ℕ, (DB.ϖ : B) ^ m * c t ∈ DB.R₀ := fun t => DB.inv_gen (c t)
  choose mf hmf using hMc'
  let M₀ : ℕ := F.sup mf
  have hc_mem : ∀ t ∈ F, (DB.ϖ : B) ^ M₀ * c t ∈ DB.R₀ := by
    intro t ht
    have hle : mf t ≤ M₀ := Finset.le_sup ht
    have heq : (DB.ϖ : B) ^ M₀ * c t = (DB.ϖ : B) ^ (M₀ - mf t) * ((DB.ϖ : B) ^ mf t * c t) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [heq]
    exact DB.R₀.mul_mem (DB.R₀.pow_mem DB.ϖ_mem _) (hmf t)
  have hmax_val : ∀ x : SpaPoint B Bplus,
      ∃ t ∈ F, let _ := x.inst; x.val ((DB.ϖ : B) ^ M₀) ≤ x.val t := by
    intro x
    let _ := x.inst
    by_contra hall
    push Not at hall
    have hsum_eq : (DB.ϖ : B) ^ M₀ = ∑ t ∈ F, ((DB.ϖ : B) ^ M₀ * c t) * t := by
      calc (DB.ϖ : B) ^ M₀ = (DB.ϖ : B) ^ M₀ * 1 := (mul_one _).symm
        _ = (DB.ϖ : B) ^ M₀ * ∑ t ∈ F, c t * t := by rw [hc_sumF]
        _ = ∑ t ∈ F, ((DB.ϖ : B) ^ M₀ * c t) * t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    have hlt_all : ∀ t ∈ F, x.val (((DB.ϖ : B) ^ M₀ * c t) * t) < x.val ((DB.ϖ : B) ^ M₀) := by
      intro t ht
      rw [map_mul]
      have h1 : x.val ((DB.ϖ : B) ^ M₀ * c t) ≤ 1 := x.bounded _ (hDB₀_le (hc_mem t ht))
      calc x.val ((DB.ϖ : B) ^ M₀ * c t) * x.val t
          ≤ 1 * x.val t := by gcongr
        _ = x.val t := one_mul _
        _ < x.val ((DB.ϖ : B) ^ M₀) := lt_of_not_ge (hall t ht)
    have hval_lt : ∀ (S : Finset B), (∀ t ∈ S, x.val (((DB.ϖ : B) ^ M₀ * c t) * t) <
        x.val ((DB.ϖ : B) ^ M₀)) →
        x.val (∑ t ∈ S, ((DB.ϖ : B) ^ M₀ * c t) * t) < x.val ((DB.ϖ : B) ^ M₀) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sum_empty, map_zero]
        have hne : x.val ((DB.ϖ : B) ^ M₀) ≠ 0 := by
          rw [map_pow]
          exact pow_ne_zero M₀ (spaPoint_val_varpi DB hbasB x).1
        exact lt_of_le_of_ne zero_le hne.symm
      | @insert a S ha ih =>
        intro hS
        rw [Finset.sum_insert ha]
        have h1 := hS a (Finset.mem_insert_self a S)
        have h2 := ih (fun t ht => hS t (Finset.mem_insert_of_mem ht))
        exact lt_of_le_of_lt (x.val.map_add _ _) (max_lt h1 h2)
    have hcontr := hval_lt F hlt_all
    rw [← hsum_eq] at hcontr
    exact lt_irrefl _ hcontr
  -- Approximate every t ∈ F modulo DB.grp (M₀ + 1) by φ a_t * u₀⁻¹ ^ d_t
  have happrox : ∀ t : B, ∃ (dt : ℕ) (at_ : A),
      t - φ at_ * ((u₀⁻¹ : Bˣ) : B) ^ dt ∈ DB.grp (M₀ + 1) :=
    fun t => isRationalLoc_dense hA Aplus hAplus hT₀ hspan₀ hlocB u₀ hu₀_eq t _
      (hbasB.mem_of_mem (i := M₀ + 1) trivial)
  choose dt at_ hat using happrox
  let d : ℕ := F.sup dt
  let a' : B → A := fun t => at_ t * s₀ ^ (d - dt t)
  have ht_approx : ∀ t ∈ F, t - φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d ∈ DB.grp (M₀ + 1) := by
    intro t ht
    have hle : dt t ≤ d := Finset.le_sup ht
    have heq : φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d = φ (at_ t) * ((u₀⁻¹ : Bˣ) : B) ^ dt t := by
      dsimp [a']
      rw [map_mul, map_pow, ← hu₀_eq]
      have hpow_d : ((u₀⁻¹ : Bˣ) : B) ^ d =
          ((u₀⁻¹ : Bˣ) : B) ^ (d - dt t) * ((u₀⁻¹ : Bˣ) : B) ^ dt t := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow_d]
      calc φ (at_ t) * (u₀ : B) ^ (d - dt t) *
            (((u₀⁻¹ : Bˣ) : B) ^ (d - dt t) * ((u₀⁻¹ : Bˣ) : B) ^ dt t)
          = φ (at_ t) * (((u₀ : B) * ((u₀⁻¹ : Bˣ) : B)) ^ (d - dt t)) *
            ((u₀⁻¹ : Bˣ) : B) ^ dt t := by rw [mul_pow]; ring
        _ = φ (at_ t) * ((u₀⁻¹ : Bˣ) : B) ^ dt t := by rw [Units.mul_inv, one_pow, mul_one]
    rw [heq]
    exact hat t
  -- Choose L with φ (D.ϖ ^ L) = (DB.ϖ ^ M₀) * (u₀ ^ d) * r for some r ∈ DB.R₀
  rcases DB.inv_gen (((u₀⁻¹ : Bˣ) : B) ^ d) with ⟨K, hK⟩
  rcases continuous_hom_tate_bounds D hbasA DB hbasB φ hlocB.2.2.1 with ⟨_, hnilp⟩
  rcases hnilp (M₀ + K) with ⟨L, hL⟩
  have hϖL_factor : ∃ r ∈ DB.R₀, φ ((D.ϖ : A) ^ L) = (DB.ϖ : B) ^ M₀ * (u₀ : B) ^ d * r := by
    rcases hL with ⟨cL, hcL, hcLeq⟩
    refine ⟨cL * ((DB.ϖ : B) ^ K * ((u₀⁻¹ : Bˣ) : B) ^ d), DB.R₀.mul_mem hcL hK, ?_⟩
    rw [hcLeq, pow_add]
    calc (DB.ϖ : B) ^ M₀ * (DB.ϖ : B) ^ K * cL
        = (DB.ϖ : B) ^ M₀ * (DB.ϖ : B) ^ K * cL * (((u₀ : B) * ((u₀⁻¹ : Bˣ) : B)) ^ d) := by
          rw [Units.mul_inv, one_pow, mul_one]
      _ = (DB.ϖ : B) ^ M₀ * (u₀ : B) ^ d * (cL * ((DB.ϖ : B) ^ K * ((u₀⁻¹ : Bˣ) : B) ^ d)) := by
          rw [mul_pow]; ring
  let T_A1 : Set A := (F.image a' : Set A)
  let s_A1 : A := a' s₁
  let T_A2 : Set A := insert ((D.ϖ : A) ^ L) T_A1
  have hs_A1_mem : s_A1 ∈ T_A1 := Finset.mem_coe.mpr (Finset.mem_image_of_mem a' hs₁F)
  have hT_A2_fin : T_A2.Finite := (F.image a').finite_toSet.insert _
  -- Helper: ultrametric equality if val(x - y) < val(x) then val(y) = val(x)
  have hval_eq_of_sub_lt : ∀ (x : SpaPoint B Bplus) (b₁ b₂ : B),
      (let _ := x.inst; x.val (b₁ - b₂) < x.val b₁) → x.val b₂ = x.val b₁ := by
    intro x b₁ b₂ hlt
    let _ := x.inst
    have hle1 : x.val b₂ ≤ x.val b₁ := by
      have heq : b₂ = b₁ - (b₁ - b₂) := by ring
      rw [heq]
      exact (x.val.map_sub _ _).trans (max_le le_rfl (le_of_lt hlt))
    have hle2 : x.val b₁ ≤ x.val b₂ := by
      by_contra hnot
      push Not at hnot
      have heq : b₁ = b₂ + (b₁ - b₂) := by ring
      have hbad : x.val b₁ < x.val b₁ := by
        calc x.val b₁ = x.val (b₂ + (b₁ - b₂)) := by rw [← heq]
          _ ≤ max (x.val b₂) (x.val (b₁ - b₂)) := x.val.map_add _ _
          _ < x.val b₁ := max_lt hnot hlt
      exact lt_irrefl _ hbad
    exact le_antisymm hle1 hle2
  have hdiff_lt : ∀ (x : SpaPoint B Bplus) (t : B), t ∈ F →
      (let _ := x.inst
       x.val (t - φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d) < x.val ((DB.ϖ : B) ^ M₀)) := by
    intro x t ht
    let _ := x.inst
    rcases ht_approx t ht with ⟨rt, hrt, hrt_eq⟩
    rw [hrt_eq, map_mul, pow_succ, map_mul]
    have hϖ_ne := (spaPoint_val_varpi DB hbasB x).1
    have hϖ_lt := (spaPoint_val_varpi DB hbasB x).2
    have hpow_pos : 0 < x.val ((DB.ϖ : B) ^ M₀) :=
      lt_of_le_of_ne zero_le (Ne.symm (by rw [map_pow]; exact pow_ne_zero M₀ hϖ_ne))
    have hrt_le : x.val rt ≤ 1 := x.bounded _ (hDB₀_le hrt)
    calc x.val ((DB.ϖ : B) ^ M₀) * x.val (DB.ϖ : B) * x.val rt
        ≤ x.val ((DB.ϖ : B) ^ M₀) * x.val (DB.ϖ : B) * 1 := by gcongr
      _ = x.val ((DB.ϖ : B) ^ M₀) * x.val (DB.ϖ : B) := mul_one _
      _ < x.val ((DB.ϖ : B) ^ M₀) * 1 := mul_lt_mul_of_pos_left hϖ_lt hpow_pos
      _ = x.val ((DB.ϖ : B) ^ M₀) := mul_one _
  -- Show InRational T₁ s₁ x ↔ InRational (φ '' T_A2) (φ s_A1) x for all x : SpaPoint B Bplus
  have hsame : ∀ x : SpaPoint B Bplus,
      InRational T₁ s₁ x ↔ InRational (φ '' T_A2) (φ s_A1) x := by
    intro x
    let _ := x.inst
    have hu_ne : x.val ((u₀ : B) ^ d) ≠ 0 := by
      intro h0
      have hmul : x.val ((u₀ : B) ^ d) * x.val (((u₀⁻¹ : Bˣ) : B) ^ d) = 1 := by
        rw [← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one]
      rw [h0, zero_mul] at hmul
      exact zero_ne_one hmul
    have hu_inv_mul : x.val ((u₀ : B) ^ d) * x.val (((u₀⁻¹ : Bˣ) : B) ^ d) = 1 := by
      rw [← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one]
    have hscale : ∀ t : B,
        x.val (φ (a' t)) = x.val (φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d) * x.val ((u₀ : B) ^ d) := by
      intro t
      rw [← map_mul]
      congr 1
      calc φ (a' t) = φ (a' t) * ((((u₀⁻¹ : Bˣ) : B) * (u₀ : B)) ^ d) := by
            rw [Units.inv_mul, one_pow, mul_one]
        _ = φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d * (u₀ : B) ^ d := by rw [mul_pow]; ring
    have hsame1 : InRational T₁' s₁ x ↔ InRational (φ '' T_A1) (φ s_A1) x := by
      constructor
      · intro ⟨hs₁_ne, hle_T⟩
        rcases hmax_val x with ⟨t₀, ht₀F, ht₀_ge⟩
        have hϖ_le_s₁ : x.val ((DB.ϖ : B) ^ M₀) ≤ x.val s₁ :=
          ht₀_ge.trans (hle_T t₀ (hT₁'.mem_toFinset.mp ht₀F))
        have hs₁_eq : x.val (φ s_A1 * ((u₀⁻¹ : Bˣ) : B) ^ d) = x.val s₁ :=
          hval_eq_of_sub_lt x s₁ _ (lt_of_lt_of_le (hdiff_lt x s₁ hs₁F) hϖ_le_s₁)
        refine ⟨?_, ?_⟩
        · rw [hscale s₁, hs₁_eq]; exact mul_ne_zero hs₁_ne hu_ne
        · rintro _ ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨t, htF, rfl⟩
          rw [hscale t, hscale s₁, hs₁_eq]
          have hle_t : x.val (φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d) ≤ x.val s₁ := by
            have heq : φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d =
                t - (t - φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d) := by ring
            rw [heq]
            refine (x.val.map_sub _ _).trans (max_le (hle_T t (hT₁'.mem_toFinset.mp htF)) ?_)
            exact le_of_lt (lt_of_lt_of_le (hdiff_lt x t htF) hϖ_le_s₁)
          gcongr
      · intro ⟨hsA_ne, hle_A⟩
        have hle_scaled : ∀ t ∈ F,
            x.val (φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d) ≤
              x.val (φ s_A1 * ((u₀⁻¹ : Bˣ) : B) ^ d) := by
          intro t htF
          have h1 := hle_A (φ (a' t))
            ⟨a' t, Finset.mem_coe.mpr (Finset.mem_image_of_mem a' htF), rfl⟩
          rw [hscale t, hscale s₁] at h1
          calc x.val (φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d)
              = (x.val (φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d) * x.val ((u₀ : B) ^ d)) *
                x.val (((u₀⁻¹ : Bˣ) : B) ^ d) := by rw [mul_assoc, hu_inv_mul, mul_one]
            _ ≤ (x.val (φ s_A1 * ((u₀⁻¹ : Bˣ) : B) ^ d) * x.val ((u₀ : B) ^ d)) *
                x.val (((u₀⁻¹ : Bˣ) : B) ^ d) := by gcongr
            _ = x.val (φ s_A1 * ((u₀⁻¹ : Bˣ) : B) ^ d) := by rw [mul_assoc, hu_inv_mul, mul_one]
        rcases hmax_val x with ⟨t₀, ht₀F, ht₀_ge⟩
        have ht₀_eq : x.val (φ (a' t₀) * ((u₀⁻¹ : Bˣ) : B) ^ d) = x.val t₀ :=
          hval_eq_of_sub_lt x t₀ _ (lt_of_lt_of_le (hdiff_lt x t₀ ht₀F) ht₀_ge)
        have hϖ_le_s₁' : x.val ((DB.ϖ : B) ^ M₀) ≤ x.val (φ s_A1 * ((u₀⁻¹ : Bˣ) : B) ^ d) :=
          ht₀_ge.trans (ht₀_eq ▸ hle_scaled t₀ ht₀F)
        have hdiff_s₁' : x.val (φ s_A1 * ((u₀⁻¹ : Bˣ) : B) ^ d - s₁) <
            x.val (φ s_A1 * ((u₀⁻¹ : Bˣ) : B) ^ d) := by
          have hneg : φ s_A1 * ((u₀⁻¹ : Bˣ) : B) ^ d - s₁ =
              -(s₁ - φ s_A1 * ((u₀⁻¹ : Bˣ) : B) ^ d) := by ring
          rw [hneg, x.val.map_neg]
          exact lt_of_lt_of_le (hdiff_lt x s₁ hs₁F) hϖ_le_s₁'
        have hs₁_eq : x.val s₁ = x.val (φ s_A1 * ((u₀⁻¹ : Bˣ) : B) ^ d) :=
          hval_eq_of_sub_lt x _ s₁ hdiff_s₁'
        refine ⟨?_, ?_⟩
        · intro hs₁0
          rw [hscale s₁, ← hs₁_eq, hs₁0, zero_mul] at hsA_ne
          exact hsA_ne rfl
        · intro t ht'
          have htF : t ∈ F := hT₁'.mem_toFinset.mpr ht'
          have heq : t = φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d +
              (t - φ (a' t) * ((u₀⁻¹ : Bˣ) : B) ^ d) := by ring
          rw [heq, hs₁_eq]
          refine (x.val.map_add _ _).trans (max_le (hle_scaled t htF) ?_)
          exact le_of_lt (lt_of_lt_of_le (hdiff_lt x t htF) hϖ_le_s₁')
    rw [← inRational_insert_self T₁ s₁ x, hsame1]
    constructor
    · intro ⟨hsA_ne, hle_A⟩
      refine ⟨hsA_ne, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      rcases Set.mem_insert_iff.mp ha with rfl | ha1
      · rcases hϖL_factor with ⟨r, hr, hr_eq⟩
        rw [hr_eq, map_mul, map_mul]
        have hr_le : x.val r ≤ 1 := x.bounded _ (hDB₀_le hr)
        rcases hmax_val x with ⟨t₀, ht₀F, ht₀_ge⟩
        have ht₀_eq : x.val (φ (a' t₀) * ((u₀⁻¹ : Bˣ) : B) ^ d) = x.val t₀ :=
          hval_eq_of_sub_lt x t₀ _ (lt_of_lt_of_le (hdiff_lt x t₀ ht₀F) ht₀_ge)
        have hle_t₀ := hle_A (φ (a' t₀))
          ⟨a' t₀, Finset.mem_coe.mpr (Finset.mem_image_of_mem a' ht₀F), rfl⟩
        calc x.val ((DB.ϖ : B) ^ M₀) * x.val ((u₀ : B) ^ d) * x.val r
            ≤ x.val ((DB.ϖ : B) ^ M₀) * x.val ((u₀ : B) ^ d) * 1 := by gcongr
          _ = x.val ((DB.ϖ : B) ^ M₀) * x.val ((u₀ : B) ^ d) := mul_one _
          _ ≤ x.val t₀ * x.val ((u₀ : B) ^ d) := by gcongr
          _ = x.val (φ (a' t₀) * ((u₀⁻¹ : Bˣ) : B) ^ d) * x.val ((u₀ : B) ^ d) := by rw [ht₀_eq]
          _ = x.val (φ (a' t₀)) := (hscale t₀).symm
          _ ≤ x.val (φ s_A1) := hle_t₀
      · exact hle_A (φ a) ⟨a, ha1, rfl⟩
    · intro ⟨hsA_ne, hle_A2⟩
      exact ⟨hsA_ne, fun b ⟨a, ha, hb⟩ => hle_A2 b ⟨a, Set.mem_insert_of_mem _ ha, hb⟩⟩
  have hlocB' : IsRationalLoc A Aplus (insert s₀ T₀) s₀ B Bplus φ :=
    isRationalLoc_of_same_subset (fun x => (inRational_insert_self T₀ s₀ x).symm) hlocB
  have hlocC' : IsRationalLoc B Bplus (φ '' T_A2) (φ s_A1) C Cplus ψ :=
    isRationalLoc_of_same_subset hsame hlocC
  refine ⟨setMul (insert s₀ T₀) T_A2, s₀ * s_A1, ?_, ?_,
    isRationalLoc_trans (Set.mem_insert s₀ T₀) (Set.mem_insert_of_mem _ hs_A1_mem) hlocB' hlocC'⟩
  · have heq : setMul (insert s₀ T₀) T_A2 = Set.image2 (· * ·) (insert s₀ T₀) T_A2 := by
      ext x
      simp only [setMul, Set.mem_image2, Set.mem_ofPred_eq]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩,
        fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩⟩
    rw [heq]
    exact (hT₀.insert s₀).image2 (· * ·) hT_A2_fin
  · rw [eq_top_iff]
    intro a _
    have h1 : (1 : A) ∈ Ideal.span (insert s₀ T₀) := by
      have htop : Ideal.span (insert s₀ T₀) = ⊤ :=
        top_unique (hspan₀ ▸ Ideal.span_mono (Set.subset_insert s₀ T₀))
      rw [htop]; trivial
    have hsub_span : Ideal.span (insert s₀ T₀) ≤ Ideal.span (setMul (insert s₀ T₀) T_A2) := by
      rw [Ideal.span_le]
      intro t ht
      have hmem : t * (D.ϖ : A) ^ L ∈ Ideal.span (setMul (insert s₀ T₀) T_A2) :=
        Ideal.subset_span ⟨t, ht, (D.ϖ : A) ^ L, Set.mem_insert _ _, rfl⟩
      have heq : ((D.ϖ⁻¹ : Aˣ) : A) ^ L * (t * (D.ϖ : A) ^ L) = t := by
        calc ((D.ϖ⁻¹ : Aˣ) : A) ^ L * (t * (D.ϖ : A) ^ L)
            = t * ((((D.ϖ⁻¹ : Aˣ) : A) * (D.ϖ : A)) ^ L) := by rw [mul_pow]; ring
          _ = t := by rw [Units.inv_mul, one_pow, mul_one]
      rw [← heq]
      exact Ideal.mul_mem_left _ _ hmem
    have h1' : (1 : A) ∈ Ideal.span (setMul (insert s₀ T₀) T_A2) := hsub_span h1
    simpa using Ideal.mul_mem_left _ a h1'

/-- Any rational localization of a stably uniform Tate Huber pair is stably uniform. -/
lemma isStablyUniformPair_of_isRationalLoc
    {A : Type u} [CommRing A] [TopologicalSpace A]
    (hA : IsTateRing A) (Aplus : Subring A) (hAplus : IsRingOfIntegralElements A Aplus)
    (hsu : IsStablyUniformPair A Aplus)
    {T₀ : Set A} {s₀ : A} (hT₀ : T₀.Finite) (hspan₀ : Ideal.span T₀ = ⊤)
    {B : Type u} [CommRing B] [TopologicalSpace B] {Bplus : Subring B} {φ : A →+* B}
    (hlocB : IsRationalLoc A Aplus T₀ s₀ B Bplus φ) :
    IsStablyUniformPair B Bplus := by
  intro T₁ s₁ hT₁ hspan₁ C _ _ Cplus ψ hlocC
  rcases ratLoc_of_ratLoc_is_ratLoc hA Aplus hAplus hT₀ hspan₀ hlocB hT₁ hspan₁ hlocC with
    ⟨TA, sA, hTA, hspanA, hlocA⟩
  exact hsu TA sA hTA hspanA C Cplus (ψ.comp φ) hlocA

/-- Buzzard-Verberkmoes Lemma 3 (`Lemma \ref{alain}`): if `t₁, ..., tₙ` generate `R` and
`r ∈ R` becomes integral-in-`R₀[t_j / t_i]` on every `Localization.Away (t i)`, then `r` is
power-bounded in `R`. -/
lemma alain_lemma {R : Type u} [CommRing R] (D : TateData R)
    {n : ℕ} (t a : Fin n → R) (hgen : ∑ i : Fin n, a i * t i = 1)
    {r : R}
    (hloc : ∀ i : Fin n,
      algebraMap R (Localization.Away (t i)) r ∈
        Subring.closure (algebraMap R (Localization.Away (t i)) '' (D.R₀ : Set R) ∪
          Set.range (fun j : Fin n =>
            algebraMap R (Localization.Away (t i)) (t j) * IsLocalization.Away.invSelf (t i)))) :
    ∃ M : ℕ, ∀ m : ℕ, (D.ϖ : R) ^ M * r ^ m ∈ D.R₀ := by
  classical
  -- Step 1: For each i, extract degree d_i relation: t_i^{d_i} * r = ∑ c_l * ∏ t_j^{e_l j}
  have hhom : ∀ i : Fin n, ∃ (d : ℕ) (k : ℕ) (c : Fin k → R) (e : Fin k → Fin n → ℕ),
      (∀ l, c l ∈ D.R₀) ∧ (∀ l, ∑ j : Fin n, e l j = d) ∧
      (t i) ^ d * r = ∑ l : Fin k, c l * ∏ j : Fin n, (t j) ^ (e l j) := by
    intro i
    let L := Localization.Away (t i)
    let f : R →+* L := algebraMap R L
    let invT : L := IsLocalization.Away.invSelf (t i)
    let Tsub : Subring L :=
      { carrier := {y : L | ∃ (d : ℕ) (k : ℕ) (c : Fin k → R) (e : Fin k → Fin n → ℕ),
          (∀ l, c l ∈ D.R₀) ∧ (∀ l, ∑ j : Fin n, e l j = d) ∧
          y * (f (t i)) ^ d = ∑ l : Fin k, f (c l) * ∏ j : Fin n, (f (t j)) ^ (e l j)}
        zero_mem' := ⟨0, 0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0, by simp⟩
        one_mem' := ⟨0, 1, fun _ => 1, fun _ => fun _ => 0, fun _ => D.R₀.one_mem,
          fun _ => by simp, by simp⟩
        neg_mem' := by
          rintro _ ⟨d, k, c, e, hc, he, hy⟩
          refine ⟨d, k, fun l => -c l, e, fun l => D.R₀.neg_mem (hc l), he, ?_⟩
          rw [neg_mul, hy, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => by rw [map_neg]; ring
        add_mem' := by
          rintro x y ⟨d₁, k₁, c₁, e₁, hc₁, he₁, hx⟩ ⟨d₂, k₂, c₂, e₂, hc₂, he₂, hy⟩
          -- Multiply hx by (f (t i))^d₂ and hy by (f (t i))^d₁ to bring to common degree d₁ + d₂!
          refine ⟨d₁ + d₂, k₁ + k₂, Fin.append c₁ c₂,
            Fin.append (fun l j => e₁ l j + if j = i then d₂ else 0)
              (fun l j => e₂ l j + if j = i then d₁ else 0),
            fun l => Fin.addCases (fun l₁ => by simpa using hc₁ l₁)
              (fun l₂ => by simpa using hc₂ l₂) l,
            fun l => Fin.addCases
              (fun l₁ => by
                simp only [Fin.append_left, Finset.sum_add_distrib, Finset.sum_ite_eq',
                  Finset.mem_univ, ↓reduceIte, he₁ l₁])
              (fun l₂ => by
                simp only [Fin.append_right, Finset.sum_add_distrib, Finset.sum_ite_eq',
                  Finset.mem_univ, ↓reduceIte, he₂ l₂, add_comm d₂ d₁]) l, ?_⟩
          rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right]
          have h1 : x * f (t i) ^ (d₁ + d₂) =
              ∑ l : Fin k₁,
                f (c₁ l) * ∏ j : Fin n, f (t j) ^ (e₁ l j + if j = i then d₂ else 0) := by
            rw [pow_add, ← mul_assoc, hx, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hprod : (∏ j : Fin n, f (t j) ^ (e₁ l j + if j = i then d₂ else 0)) =
                (∏ j : Fin n, f (t j) ^ (e₁ l j)) * f (t i) ^ d₂ := by
              simp_rw [pow_add]
              rw [Finset.prod_mul_distrib]
              congr 1
              rw [Finset.prod_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro h; exact (h (Finset.mem_univ i)).elim
            rw [hprod]; ring
          have h2 : y * f (t i) ^ (d₁ + d₂) =
              ∑ l : Fin k₂,
                f (c₂ l) * ∏ j : Fin n, f (t j) ^ (e₂ l j + if j = i then d₁ else 0) := by
            rw [add_comm d₁ d₂, pow_add, ← mul_assoc, hy, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hprod : (∏ j : Fin n, f (t j) ^ (e₂ l j + if j = i then d₁ else 0)) =
                (∏ j : Fin n, f (t j) ^ (e₂ l j)) * f (t i) ^ d₁ := by
              simp_rw [pow_add]
              rw [Finset.prod_mul_distrib]
              congr 1
              rw [Finset.prod_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro h; exact (h (Finset.mem_univ i)).elim
            rw [hprod]; ring
          rw [add_mul, h1, h2]
        mul_mem' := by
          rintro x y ⟨d₁, k₁, c₁, e₁, hc₁, he₁, hx⟩ ⟨d₂, k₂, c₂, e₂, hc₂, he₂, hy⟩
          let eqv := finProdFinEquiv (m := k₁) (n := k₂)
          refine ⟨d₁ + d₂, k₁ * k₂,
            fun l => c₁ (eqv.symm l).1 * c₂ (eqv.symm l).2,
            fun l j => e₁ (eqv.symm l).1 j + e₂ (eqv.symm l).2 j,
            fun l => D.R₀.mul_mem (hc₁ _) (hc₂ _),
            fun l => by rw [Finset.sum_add_distrib, he₁, he₂], ?_⟩
          have hmul : (x * y) * f (t i) ^ (d₁ + d₂) = (x * f (t i) ^ d₁) * (y * f (t i) ^ d₂) := by
            rw [pow_add]; ring
          rw [hmul, hx, hy, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine (Equiv.sum_comp eqv.symm _).symm.trans ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul]
          simp_rw [pow_add, Finset.prod_mul_distrib]
          ring }
    have hsub : Subring.closure (f '' (D.R₀ : Set R) ∪
        Set.range (fun j : Fin n => f (t j) * invT)) ≤ Tsub := by
      rw [Subring.closure_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨0, 1, fun _ => a, fun _ => fun _ => 0, fun _ => ha, fun _ => by simp, by simp⟩
      · refine ⟨1, 1, fun _ => 1, fun _ => fun k => if k = j then 1 else 0,
          fun _ => D.R₀.one_mem, fun _ => by simp, ?_⟩
        simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
          map_one, one_mul]
        rw [Finset.prod_eq_single j]
        · simp only [↓reduceIte, pow_one]
          calc f (t j) * invT * f (t i) = f (t j) * (f (t i) * invT) := by ring
            _ = f (t j) := by rw [IsLocalization.Away.mul_invSelf (t i), mul_one]
        · intro k _ hkj; simp [hkj]
        · intro h; exact (h (Finset.mem_univ j)).elim
    rcases hsub (hloc i) with ⟨d, k, c, e, hc, he, hrel⟩
    have hrel0 : f ((t i) ^ d * r - ∑ l : Fin k, c l * ∏ j : Fin n, (t j) ^ (e l j)) = 0 := by
      rw [map_sub, map_mul, map_pow, map_sum]
      simp_rw [map_mul, map_prod, map_pow]
      rw [mul_comm (f (t i) ^ d), hrel, sub_self]
    rcases (IsLocalization.map_eq_zero_iff (Submonoid.powers (t i)) L _).mp hrel0 with
      ⟨⟨_, s, rfl⟩, hs⟩
    refine ⟨s + d, k, c, fun l j => e l j + if j = i then s else 0, hc,
      fun l => by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, he l,
          add_comm s d], ?_⟩
    have hmul0 : (t i) ^ (s + d) * r -
        ∑ l : Fin k, c l * ∏ j : Fin n, (t j) ^ (e l j + if j = i then s else 0) = 0 := by
      have hsum_eq : ∑ l : Fin k, c l * ∏ j : Fin n, (t j) ^ (e l j + if j = i then s else 0) =
          (t i) ^ s * ∑ l : Fin k, c l * ∏ j : Fin n, (t j) ^ (e l j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hprod : (∏ j : Fin n, (t j) ^ (e l j + if j = i then s else 0)) =
            (∏ j : Fin n, (t j) ^ (e l j)) * (t i) ^ s := by
          simp_rw [pow_add]
          rw [Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hprod]; ring
      rw [hsum_eq, pow_add, mul_assoc, ← mul_sub]
      exact hs
    exact sub_eq_zero.mp hmul0
  choose d k c e hc he hrel using hhom
  let N : ℕ := ∑ i : Fin n, d i
  -- Choose A_deg with ϖ^A_deg * t i ∈ D.R₀ for all i, and B_deg with ϖ^B_deg * a i ∈ D.R₀
  have hAt : ∀ i : Fin n, ∃ A : ℕ, (D.ϖ : R) ^ A * t i ∈ D.R₀ := fun i => D.inv_gen (t i)
  choose Af hAf using hAt
  let A_deg : ℕ := Finset.univ.sup Af
  have ht_mem : ∀ i : Fin n, (D.ϖ : R) ^ A_deg * t i ∈ D.R₀ := by
    intro i
    have hle : Af i ≤ A_deg := Finset.le_sup (Finset.mem_univ i)
    have heq : (D.ϖ : R) ^ A_deg * t i =
        (D.ϖ : R) ^ (A_deg - Af i) * ((D.ϖ : R) ^ (Af i) * t i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [heq]
    exact D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem _) (hAf i)
  have hBa : ∀ i : Fin n, ∃ B : ℕ, (D.ϖ : R) ^ B * a i ∈ D.R₀ := fun i => D.inv_gen (a i)
  choose Bf hBf using hBa
  let B_deg : ℕ := Finset.univ.sup Bf
  have ha_mem : ∀ i : Fin n, (D.ϖ : R) ^ B_deg * a i ∈ D.R₀ := by
    intro i
    have hle : Bf i ≤ B_deg := Finset.le_sup (Finset.mem_univ i)
    have heq : (D.ϖ : R) ^ B_deg * a i =
        (D.ϖ : R) ^ (B_deg - Bf i) * ((D.ϖ : R) ^ (Bf i) * a i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [heq]
    exact D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem _) (hBf i)
  -- Handle n = 0 (then 0 = 1 so R is trivial!)
  by_cases hn0 : n = 0
  · subst hn0
    have h01 : (0 : R) = 1 := by simpa using hgen
    refine ⟨0, fun m => ?_⟩
    have hzero : ∀ x : R, x = 0 := fun x => by rw [← one_mul x, ← h01, zero_mul]
    rw [hzero ((D.ϖ : R) ^ 0 * r ^ m)]; exact D.R₀.zero_mem
  -- Induction on m: for every exp with ∑ exp = N, ϖ^(N * A_deg) * (∏ t_j^{exp j}) * r^m ∈ D.R₀!
  have hind : ∀ (m : ℕ) (exp : Fin n → ℕ), (∑ j : Fin n, exp j = N) →
      (D.ϖ : R) ^ (N * A_deg) * (∏ j : Fin n, (t j) ^ (exp j)) * r ^ m ∈ D.R₀ := by
    intro m
    induction m with
    | zero =>
      intro exp hexp
      rw [pow_zero, mul_one]
      have heq : (D.ϖ : R) ^ (N * A_deg) * ∏ j : Fin n, (t j) ^ (exp j) =
          ∏ j : Fin n, ((D.ϖ : R) ^ A_deg * t j) ^ (exp j) := by
        simp_rw [mul_pow, ← pow_mul]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hexp,
          mul_comm A_deg N]
      rw [heq]
      exact D.R₀.prod_mem fun j _ => D.R₀.pow_mem (ht_mem j) (exp j)
    | succ m ih =>
      intro exp hexp
      have hexists : ∃ i₀ : Fin n, d i₀ ≤ exp i₀ := by
        by_contra hall
        push Not at hall
        have hlt : ∑ j : Fin n, exp j < ∑ j : Fin n, d j :=
          Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩ (fun j _ => hall j)
        exact ne_of_lt hlt hexp
      rcases hexists with ⟨i₀, hi₀⟩
      have hsplit : (∏ j : Fin n, (t j) ^ (exp j)) * r ^ (m + 1) =
          ∑ l : Fin (k i₀), c i₀ l *
            ((∏ j : Fin n, (t j) ^ ((if j = i₀ then exp i₀ - d i₀ else exp j) + e i₀ l j)) *
              r ^ m) := by
        have hprod_split : (∏ j : Fin n, (t j) ^ (exp j)) =
            (∏ j : Fin n, (t j) ^ (if j = i₀ then exp i₀ - d i₀ else exp j)) * (t i₀) ^ (d i₀) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte]
          have hpow : (t i₀) ^ (exp i₀) = (t i₀) ^ (exp i₀ - d i₀) * (t i₀) ^ (d i₀) := by
            rw [← pow_add, Nat.sub_add_cancel hi₀]
          have hrest : (∏ x ∈ Finset.univ.erase i₀, (t x) ^ (exp x)) =
              ∏ x ∈ Finset.univ.erase i₀, (t x) ^ (if x = i₀ then exp i₀ - d i₀ else exp x) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            simp [(Finset.mem_erase.mp hx).1]
          rw [hpow, hrest]; ring
        rw [hprod_split, pow_succ', ← mul_assoc, mul_assoc _ ((t i₀) ^ (d i₀)) r, hrel i₀,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp_rw [pow_add, Finset.prod_mul_distrib]
        ring
      rw [mul_assoc, hsplit, Finset.mul_sum]
      refine D.R₀.sum_mem fun l _ => ?_
      have hexp' : ∑ j : Fin n, ((if j = i₀ then exp i₀ - d i₀ else exp j) + e i₀ l j) = N := by
        rw [Finset.sum_add_distrib, he i₀ l]
        have hsub_sum : ∑ j : Fin n, (if j = i₀ then exp i₀ - d i₀ else exp j) = N - d i₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          simp only [↓reduceIte]
          have hrest : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then exp i₀ - d i₀ else exp x) =
              ∑ x ∈ Finset.univ.erase i₀, exp x := by
            refine Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
          rw [hrest]
          have htot : exp i₀ + ∑ x ∈ Finset.univ.erase i₀, exp x = N := by
            rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]; exact hexp
          omega
        have hd_le_N : d i₀ ≤ N :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
        omega
      have heq : (D.ϖ : R) ^ (N * A_deg) * (c i₀ l *
            ((∏ j : Fin n, (t j) ^ ((if j = i₀ then exp i₀ - d i₀ else exp j) + e i₀ l j)) *
              r ^ m)) =
          c i₀ l * ((D.ϖ : R) ^ (N * A_deg) *
            (∏ j : Fin n, (t j) ^ ((if j = i₀ then exp i₀ - d i₀ else exp j) + e i₀ l j)) *
              r ^ m) := by
        ring
      rw [heq]
      exact D.R₀.mul_mem (hc i₀ l) (ih _ hexp')
  -- Final step: expand (ϖ^B_deg)^N = (∑ (ϖ^B_deg * a i) * t i)^N!
  refine ⟨N * (A_deg + B_deg), fun m => ?_⟩
  have h1pow : (D.ϖ : R) ^ (N * B_deg) =
      (∑ i : Fin n, ((D.ϖ : R) ^ B_deg * a i) * t i) ^ N := by
    have hsum : ∑ i : Fin n, ((D.ϖ : R) ^ B_deg * a i) * t i = (D.ϖ : R) ^ B_deg := by
      calc ∑ i : Fin n, ((D.ϖ : R) ^ B_deg * a i) * t i
          = (D.ϖ : R) ^ B_deg * ∑ i : Fin n, a i * t i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (D.ϖ : R) ^ B_deg := by rw [hgen, mul_one]
    rw [hsum, ← pow_mul, mul_comm B_deg N]
  have hmul_eq : (D.ϖ : R) ^ (N * (A_deg + B_deg)) * r ^ m =
      (D.ϖ : R) ^ (N * B_deg) * ((D.ϖ : R) ^ (N * A_deg) * r ^ m) := by
    rw [mul_add, pow_add]; ring
  rw [hmul_eq, h1pow, Finset.sum_pow', Finset.sum_mul]
  refine D.R₀.sum_mem fun g _ => ?_
  let exp : Fin n → ℕ := fun j => (Finset.univ.filter (fun k : Fin N => g k = j)).card
  have hexp : ∑ j : Fin n, exp j = N := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := Finset.univ)
      (fun k _ => Finset.mem_univ (g k))
    simpa [exp] using hcard.symm
  have hprod_g : (∏ k : Fin N, ((D.ϖ : R) ^ B_deg * a (g k)) * t (g k)) =
      (∏ k : Fin N, (D.ϖ : R) ^ B_deg * a (g k)) * (∏ j : Fin n, (t j) ^ (exp j)) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_fiberwise_of_maps_to (g := g) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin N => g k = j), t (g k) = t j :=
      fun k hk => congrArg t (Finset.mem_filter.mp hk).2
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  rw [hprod_g]
  have hrearr : (∏ k : Fin N, (D.ϖ : R) ^ B_deg * a (g k)) * (∏ j : Fin n, (t j) ^ (exp j)) *
        ((D.ϖ : R) ^ (N * A_deg) * r ^ m) =
      (∏ k : Fin N, (D.ϖ : R) ^ B_deg * a (g k)) *
        ((D.ϖ : R) ^ (N * A_deg) * (∏ j : Fin n, (t j) ^ (exp j)) * r ^ m) := by ring
  rw [hrearr]
  exact D.R₀.mul_mem (D.R₀.prod_mem fun k _ => ha_mem (g k)) (hind m exp hexp)

end MO344770Proof


namespace MO344770Proof

open OMA.S_mo_344770 Filter Topology

/-! ### Section 5b: Buzzard-Verberkmoes Theorem (Stably Uniform Implies Sheafy) -/

/-- Any complete Tate Huber pair `(R, Rplus)` is its own rational localization at `({1}, 1)`. -/
lemma isRationalLoc_self {R : Type u} [CommRing R] [TopologicalSpace R]
    (hR : IsCompleteTateRing R) (Rplus : Subring R) (hRplus : IsRingOfIntegralElements R Rplus) :
    IsRationalLoc R Rplus {1} 1 R Rplus (RingHom.id R) := by
  refine ⟨hR, hRplus, continuous_id, fun a ha => ha, ⟨1, rfl, fun t ht => ?_⟩, ?_⟩
  · rcases Set.mem_singleton_iff.mp ht with rfl
    simp [Rplus.one_mem]
  · intro C _ _ Cplus ψ _ _ hψ_cont hψ_plus _
    exact ⟨ψ, ⟨hψ_cont, hψ_plus, RingHom.comp_id ψ⟩, fun χ' ⟨_, _, hcomp⟩ => by
      rwa [RingHom.comp_id] at hcomp⟩

/-- Huber (1994) Lemma 2.6: every finite rational cover of `Spa(R, Rplus)` is refined by a
standard rational cover `{U(Set.range w / w j)}_{j : Fin n}` with `∑ j, a j * w j = 1`. -/
lemma huber_lemma_2_6 {R : Type u} [CommRing R] [TopologicalSpace R]
    (hR : IsCompleteTateRing R) (Rplus : Subring R) (hRplus : IsRingOfIntegralElements R Rplus)
    {m : ℕ} (T : Fin m → Set R) (s : Fin m → R)
    (hT : ∀ i, (T i).Finite ∧ Ideal.span (T i) = ⊤)
    (hcov : ∀ x : SpaPoint R Rplus, ∃ i, InRational (T i) (s i) x) :
    ∃ (n : ℕ) (w a : Fin n → R) (k : Fin n → Fin m),
      ∑ j : Fin n, a j * w j = 1 ∧
      (∀ x : SpaPoint R Rplus, ∃ j : Fin n, InRational (Set.range w) (w j) x) ∧
      (∀ (j : Fin n) (x : SpaPoint R Rplus),
        InRational (Set.range w) (w j) x → InRational (T (k j)) (s (k j)) x) := by
  classical
  let F : Fin m → Finset R := fun i => ((hT i).1.insert (s i)).toFinset
  have hsF : ∀ i, s i ∈ F i := fun i =>
    ((hT i).1.insert (s i)).mem_toFinset.mpr (Set.mem_insert (s i) (T i))
  have hF_mem : ∀ i t, t ∈ F i ↔ t = s i ∨ t ∈ T i := fun i t => by
    simp [F]
  let P : Finset (Fin m → R) := Fintype.piFinset F
  let Pgood : Finset (Fin m → R) := P.filter (fun f => ∃ i : Fin m, f i = s i)
  let n : ℕ := Pgood.card
  let e : Fin n ≃ Pgood := Pgood.equivFin.symm
  let w : Fin n → R := fun j => ∏ i : Fin m, (e j).1 i
  let k : Fin n → Fin m := fun j => Classical.choose (Finset.mem_filter.mp (e j).2).2
  have hk_eq : ∀ j : Fin n, (e j).1 (k j) = s (k j) :=
    fun j => Classical.choose_spec (Finset.mem_filter.mp (e j).2).2
  have hbest : ∀ x : SpaPoint R Rplus,
      let _ := x.inst
      ∃ j₀ : Fin n, x.val (w j₀) ≠ 0 ∧ ∀ g ∈ P, x.val (∏ i : Fin m, g i) ≤ x.val (w j₀) := by
    intro x
    let _ := x.inst
    rcases hcov x with ⟨i₀, hi₀_ne, hi₀_le⟩
    have hmax_i : ∀ i : Fin m, ∃ t ∈ F i, x.val t ≠ 0 ∧ ∀ u ∈ F i, x.val u ≤ x.val t := by
      intro i
      rcases Finset.exists_max_image (F i) x.val ⟨s i, hsF i⟩ with ⟨t, htF, ht_max⟩
      refine ⟨t, htF, ?_, ht_max⟩
      intro ht0
      have h1 : (1 : R) ∈ Ideal.span (T i) := by rw [(hT i).2]; trivial
      rcases Submodule.mem_span_set.mp h1 with ⟨c, hc_supp, hc_sum⟩
      have hsum1 : ∑ u ∈ c.support, c u * u = 1 := by
        simpa [Finsupp.sum, smul_eq_mul] using hc_sum
      have hall0 : ∀ u ∈ c.support, x.val (c u * u) = 0 := by
        intro u hu
        have huF : u ∈ F i := (hF_mem i u).mpr (Or.inr (hc_supp hu))
        have hu0 : x.val u = 0 := le_antisymm ((ht_max u huF).trans (le_of_eq ht0)) zero_le
        rw [map_mul, hu0, mul_zero]
      have hval_sum : ∀ (S : Finset R), (∀ u ∈ S, x.val (c u * u) = 0) →
          x.val (∑ u ∈ S, c u * u) = 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert b S hb ih =>
          intro hS
          rw [Finset.sum_insert hb]
          have h1 := hS b (Finset.mem_insert_self b S)
          have h2 := ih (fun u hu => hS u (Finset.mem_insert_of_mem hu))
          exact le_antisymm ((x.val.map_add _ _).trans (by rw [h1, h2, max_self])) zero_le
      have h10 : x.val 1 = 0 := by rw [← hsum1]; exact hval_sum c.support hall0
      rw [map_one] at h10
      exact one_ne_zero h10
    choose fm hfmF hfm_ne hfm_max using hmax_i
    let f₀ : Fin m → R := fun i => if i = i₀ then s i₀ else fm i
    have hf₀P : f₀ ∈ P := by
      rw [Fintype.mem_piFinset]
      intro i
      dsimp [f₀]
      split_ifs with h
      · subst h; exact hsF i
      · exact hfmF i
    have hf₀_good : f₀ ∈ Pgood := Finset.mem_filter.mpr ⟨hf₀P, i₀, by simp [f₀]⟩
    let j₀ : Fin n := e.symm ⟨f₀, hf₀_good⟩
    have hwj₀ : w j₀ = ∏ i : Fin m, f₀ i := by simp [w, j₀]
    refine ⟨j₀, ?_, ?_⟩
    · rw [hwj₀, map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      dsimp [f₀]
      split_ifs with h
      · subst h; exact hi₀_ne
      · exact hfm_ne i
    · intro g hgP
      rw [hwj₀, map_prod, map_prod]
      refine Finset.prod_le_prod' fun i _ => ?_
      have hgi : g i ∈ F i := Fintype.mem_piFinset.mp hgP i
      dsimp [f₀]
      split_ifs with h
      · subst h
        rcases (hF_mem i (g i)).mp hgi with heq | ht
        · rw [heq]
        · exact hi₀_le (g i) ht
      · exact hfm_max i (g i) hgi
  have hspanW : Ideal.span (Set.range w) = ⊤ := by
    by_contra hne
    rcases (Ideal.span (Set.range w)).exists_le_maximal hne with ⟨M, hM_max, hle⟩
    rcases exists_spa_of_maximal hR Rplus hRplus M hM_max with ⟨x, hx⟩
    rcases hbest x with ⟨j₀, hj₀_ne, _⟩
    exact hj₀_ne (hx (w j₀) (hle (Ideal.subset_span ⟨j₀, rfl⟩)))
  have h1W : (1 : R) ∈ Ideal.span (Set.range w) := by rw [hspanW]; trivial
  rcases Submodule.mem_span_set.mp h1W with ⟨c, hc_supp, hc_sum⟩
  have hsum1 : ∑ r ∈ c.support, c r * r = 1 := by simpa [Finsupp.sum, smul_eq_mul] using hc_sum
  have hpick : ∀ r : R, r ∈ c.support → ∃ j : Fin n, w j = r := fun r hr => hc_supp hr
  by_cases hn0 : n = 0
  · have hrange : Set.range w = ∅ := Set.range_eq_empty_iff.mpr (by rw [hn0]; infer_instance)
    rw [hrange, Ideal.span_empty] at hspanW
    have h10 : (1 : R) = 0 := Ideal.mem_bot.mp (by rw [hspanW]; trivial)
    refine ⟨n, w, fun _ => 0, k, ?_, ?_, ?_⟩
    · simp [h10]
    · intro x
      let _ := x.inst
      exfalso
      have h01 : x.val (0 : R) = x.val (1 : R) := congrArg x.val h10.symm
      rw [map_zero, map_one] at h01
      exact zero_ne_one h01
    · intro j; exact (Nat.not_lt_zero j.1 (hn0 ▸ j.2)).elim
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  let idx' : R → Fin n := fun r =>
    if h : r ∈ c.support then Classical.choose (hpick r h) else ⟨0, hnpos⟩
  let a : Fin n → R := fun j => ∑ r ∈ c.support.filter (fun r => idx' r = j), c r
  have ha_gen : ∑ j : Fin n, a j * w j = 1 := by
    calc ∑ j : Fin n, a j * w j
        = ∑ j : Fin n, ∑ r ∈ c.support.filter (fun r => idx' r = j), c r * w j := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
      _ = ∑ j : Fin n, ∑ r ∈ c.support.filter (fun r => idx' r = j), c r * r := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r hr => ?_
          rcases Finset.mem_filter.mp hr with ⟨hrc, hidx⟩
          have hw : w (idx' r) = r := by
            dsimp [idx']; rw [dif_pos hrc]; exact Classical.choose_spec (hpick r hrc)
          rw [← hidx, hw]
      _ = ∑ r ∈ c.support, c r * r :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = 1 := hsum1
  refine ⟨n, w, a, k, ha_gen, ?_, ?_⟩
  · intro x
    let _ := x.inst
    rcases hbest x with ⟨j₀, hj₀_ne, hj₀_max⟩
    refine ⟨j₀, hj₀_ne, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hj₀_max (e j).1 (Finset.mem_filter.mp (e j).2).1
  · intro j x ⟨hwj_ne, hwj_max⟩
    let _ := x.inst
    rcases hbest x with ⟨j₀, _, hj₀_max⟩
    have hall_le : ∀ g ∈ P, x.val (∏ i : Fin m, g i) ≤ x.val (w j) :=
      fun g hg => (hj₀_max g hg).trans (hwj_max (w j₀) ⟨j₀, rfl⟩)
    let f := (e j).1
    let i₀ := k j
    have hfP : f ∈ P := (Finset.mem_filter.mp (e j).2).1
    have hfi₀ : f i₀ = s i₀ := hk_eq j
    have hwj_split : w j = s i₀ * ∏ i ∈ Finset.univ.erase i₀, f i := by
      change ∏ i : Fin m, f i = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hfi₀]
    rw [hwj_split, map_mul] at hwj_ne
    have hsi₀_ne : x.val (s i₀) ≠ 0 := left_ne_zero_of_mul hwj_ne
    have hrest_ne : x.val (∏ i ∈ Finset.univ.erase i₀, f i) ≠ 0 := right_ne_zero_of_mul hwj_ne
    have hrest_pos : 0 < x.val (∏ i ∈ Finset.univ.erase i₀, f i) :=
      lt_of_le_of_ne zero_le hrest_ne.symm
    refine ⟨hsi₀_ne, fun t ht => ?_⟩
    let g : Fin m → R := Function.update f i₀ t
    have hgP : g ∈ P := by
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [g, hF_mem]; exact Or.inr ht
      · simp [g, hi, Fintype.mem_piFinset.mp hfP i]
    have hgle := hall_le g hgP
    have hg_split : (∏ i : Fin m, g i) = t * ∏ i ∈ Finset.univ.erase i₀, f i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      simp only [g, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hg_split, hwj_split, map_mul, map_mul] at hgle
    by_contra hnot
    push Not at hnot
    exact not_lt_of_ge hgle (mul_lt_mul_of_pos_right hnot hrest_pos)

/-- Every finite rational cover of a uniform complete Tate Huber pair satisfies strict topological
embedding and injectivity (`0 → R → ∏ Bi` is a strict topological embedding). -/
lemma universal_strict_and_injective {R : Type u} [CommRing R] [TopologicalSpace R]
    (hR : IsCompleteTateRing R) (Rplus : Subring R) (hRplus : IsRingOfIntegralElements R Rplus)
    (hunif : IsUniform R)
    {m : ℕ} (T : Fin m → Set R) (s : Fin m → R)
    (hT : ∀ i, (T i).Finite ∧ Ideal.span (T i) = ⊤)
    (hcov : ∀ x : SpaPoint R Rplus, ∃ i, InRational (T i) (s i) x)
    (Bi : Fin m → Type u) [∀ i, CommRing (Bi i)] [∀ i, TopologicalSpace (Bi i)]
    (Biplus : ∀ i, Subring (Bi i)) (φi : ∀ i, R →+* Bi i)
    (hloc_Bi : ∀ i, IsRationalLoc R Rplus (T i) (s i) (Bi i) (Biplus i) (φi i)) :
    (∀ U ∈ nhds (0 : R), ∃ V : ∀ i, Set (Bi i),
      (∀ i, V i ∈ nhds (0 : Bi i)) ∧
      ∀ r : R, (∀ i, φi i r ∈ V i) → r ∈ U) ∧
    (∀ r₁ r₂ : R, (∀ i, φi i r₁ = φi i r₂) → r₁ = r₂) := by
  classical
  have _ : IsTopologicalRing R := hR.1.1
  have _ : T2Space R := hR.2.1
  rcases exists_tateData_le_Aplus hR.1 Rplus hRplus with ⟨D, hDR₀_le, hbasR⟩
  rcases (isBounded_iff_of_basis D hbasR (powerBoundedSet R)).mp hunif with ⟨K, hK⟩
  rcases huber_lemma_2_6 hR Rplus hRplus T s hT hcov with ⟨n, w, a, k, hgen, _, hrefine⟩
  have hspanW : Ideal.span (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have h1 : (1 : R) ∈ Ideal.span (Set.range w) := by
      rw [← hgen]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ (a j) (Ideal.subset_span ⟨j, rfl⟩)
    simpa using Ideal.mul_mem_left _ r h1
  let DL : ∀ j : Fin n, TateData (Localization.Away (w j)) :=
    fun j => ratLocPreData D (Set.range w) (w j) hspanW
  let C : Fin n → Type u := fun j => TateCompletion.Completion (DL j)
  let DC : ∀ j, TateData (C j) := fun j => TateCompletion.completionData (DL j)
  let _ : ∀ j, TopologicalSpace (C j) := fun j => (DC j).topology
  let φC : ∀ j, R →+* C j := fun j =>
    (TateCompletion.toCompletion (DL j)).comp (algebraMap R (Localization.Away (w j)))
  have hloc_C : ∀ j, IsRationalLoc R Rplus (Set.range w) (w j) (C j) _ (φC j) :=
    fun j => canonical_isRationalLoc hR.1 Rplus hRplus D hDR₀_le hbasR (Set.range w) (w j)
      (Set.finite_range w) hspanW
  have hres_ex : ∀ j : Fin n, ∃ ρ : Bi (k j) →+* C j,
      Continuous ρ ∧ ρ.comp (φi (k j)) = φC j := by
    intro j
    rcases exists_unique_restriction_of_subset (hrefine j) (hloc_Bi (k j)) (hloc_C j) with
      ⟨ρ, ⟨hρ_cont, _, hρ_comp⟩, _⟩
    exact ⟨ρ, hρ_cont, hρ_comp⟩
  choose ρ hρ_cont hρ_comp using hres_ex
  have hstrict : ∀ U ∈ nhds (0 : R), ∃ V : ∀ i, Set (Bi i),
      (∀ i, V i ∈ nhds (0 : Bi i)) ∧
      ∀ r : R, (∀ i, φi i r ∈ V i) → r ∈ U := by
    intro U hU
    rcases hbasR.mem_iff.mp hU with ⟨m₀, _, hm₀⟩
    let V : ∀ i, Set (Bi i) := fun i =>
      ⋂ j : Fin n, if h : k j = i then
        (fun b : Bi i => ρ j (h.symm ▸ b)) ⁻¹' ((DC j).grp (m₀ + K) : Set (C j))
      else Set.univ
    refine ⟨V, ?_, ?_⟩
    · intro i
      refine Filter.iInter_mem.mpr fun j => ?_
      split_ifs with h
      · subst h
        have hca : ContinuousAt (ρ j) (0 : Bi (k j)) := (hρ_cont j).continuousAt
        rw [ContinuousAt, map_zero] at hca
        exact hca ((DC j).hasBasis_nhds_zero.mem_of_mem (i := m₀ + K) trivial)
      · exact Filter.univ_mem
    · intro r hr
      let r' : R := ((D.ϖ⁻¹ : Rˣ) : R) ^ (m₀ + K) * r
      have hloc_r' : ∀ j : Fin n,
          algebraMap R (Localization.Away (w j)) r' ∈
            Subring.closure (algebraMap R (Localization.Away (w j)) '' (D.R₀ : Set R) ∪
              Set.range (fun l : Fin n =>
                algebraMap R (Localization.Away (w j)) (w l) *
                  IsLocalization.Away.invSelf (w j))) := by
        intro j
        have hmem_V := Set.mem_iInter.mp (hr (k j)) j
        simp only [↓reduceDIte] at hmem_V
        have hφCr : φC j r ∈ (DC j).grp (m₀ + K) := by
          change ρ j (φi (k j) r) ∈ (DC j).grp (m₀ + K) at hmem_V
          have heq : ρ j (φi (k j) r) = φC j r := RingHom.congr_fun (hρ_comp j) r
          rwa [heq] at hmem_V
        have hL_grp : algebraMap R (Localization.Away (w j)) r ∈ (DL j).grp (m₀ + K) :=
          (TateCompletion.toCompletion_mem_grp_iff (DL j) (m₀ + K) _).mp hφCr
        rcases hL_grp with ⟨y, hyR₀, hy_eq⟩
        have hmem_DL : algebraMap R (Localization.Away (w j)) r' ∈ (DL j).R₀ := by
          have heq : algebraMap R (Localization.Away (w j)) r' = y := by
            dsimp [r']
            rw [map_mul, map_pow, hy_eq]
            change algebraMap R (Localization.Away (w j)) ((D.ϖ⁻¹ : Rˣ) : R) ^ (m₀ + K) *
              (algebraMap R (Localization.Away (w j)) (D.ϖ : R) ^ (m₀ + K) * y) = y
            rw [← mul_assoc, ← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow, one_mul]
          rwa [heq]
        have hset : (fun t => algebraMap R (Localization.Away (w j)) t *
              IsLocalization.Away.invSelf (w j)) '' Set.range w =
            Set.range (fun l : Fin n =>
              algebraMap R (Localization.Away (w j)) (w l) *
                IsLocalization.Away.invSelf (w j)) := by
          ext z; simp
        change algebraMap R (Localization.Away (w j)) r' ∈ Subring.closure _ at hmem_DL
        rwa [hset] at hmem_DL
      have hpb : r' ∈ powerBoundedSet R := by
        rw [mem_powerBoundedSet_iff_of_basis D hbasR]
        exact alain_lemma D w a hgen hloc_r'
      have hKr' : (D.ϖ : R) ^ K * r' ∈ D.R₀ := hK r' hpb
      have hr_grp : r ∈ D.grp m₀ := by
        refine ⟨(D.ϖ : R) ^ K * r', hKr', ?_⟩
        dsimp [r']
        calc r = ((D.ϖ : R) * ((D.ϖ⁻¹ : Rˣ) : R)) ^ (m₀ + K) * r := by
              rw [Units.mul_inv, one_pow, one_mul]
          _ = (D.ϖ : R) ^ m₀ * ((D.ϖ : R) ^ K * (((D.ϖ⁻¹ : Rˣ) : R) ^ (m₀ + K) * r)) := by
              rw [mul_pow, pow_add]; ring
      exact hm₀ hr_grp
  refine ⟨hstrict, fun r₁ r₂ heq => ?_⟩
  by_contra hne
  have hsub_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  rcases t2_separation hsub_ne with ⟨U₁, U₂, _, hU₂_open, hsub_mem, h0_mem, hdisj⟩
  rcases hstrict U₂ (hU₂_open.mem_nhds h0_mem) with ⟨V, hV, hV_imp⟩
  have hmem : r₁ - r₂ ∈ U₂ := hV_imp (r₁ - r₂) fun i => by
    rw [map_sub, heq i, sub_self]
    exact mem_of_mem_nhds (hV i)
  exact Set.disjoint_left.mp hdisj hsub_mem hmem

/-- Algebraic sheaf condition (injectivity + gluing) for a finite rational cover of `Spa(R, Rplus)`
across all choices of rational localization models. -/
def SheafCond (R : Type u) [CommRing R] [TopologicalSpace R] (Rplus : Subring R)
    {m : ℕ} (T : Fin m → Set R) (s : Fin m → R) : Prop :=
  ∀ (Bi : Fin m → Type u) [∀ i, CommRing (Bi i)] [∀ i, TopologicalSpace (Bi i)]
    (Biplus : ∀ i, Subring (Bi i)) (φi : ∀ i, R →+* Bi i),
    (∀ i, IsRationalLoc R Rplus (T i) (s i) (Bi i) (Biplus i) (φi i)) →
  ∀ (Bij : Fin m → Fin m → Type u) [∀ i j, CommRing (Bij i j)]
    [∀ i j, TopologicalSpace (Bij i j)]
    (Bijplus : ∀ i j, Subring (Bij i j)) (φij : ∀ i j, R →+* Bij i j),
    (∀ i j, IsRationalLoc R Rplus (setMul (insert (s i) (T i)) (insert (s j) (T j)))
      (s i * s j) (Bij i j) (Bijplus i j) (φij i j)) →
  ∀ (resL : ∀ i j, Bi i →+* Bij i j) (resR : ∀ i j, Bi j →+* Bij i j),
    (∀ i j, Continuous (resL i j) ∧ (∀ b ∈ Biplus i, resL i j b ∈ Bijplus i j) ∧
      (resL i j).comp (φi i) = φij i j) →
    (∀ i j, Continuous (resR i j) ∧ (∀ b ∈ Biplus j, resR i j b ∈ Bijplus i j) ∧
      (resR i j).comp (φi j) = φij i j) →
    (∀ r₁ r₂ : R, (∀ i, φi i r₁ = φi i r₂) → r₁ = r₂) ∧
    (∀ sec : ∀ i, Bi i,
      (∀ i j, resL i j (sec i) = resR i j (sec j)) →
      ∃ r : R, ∀ i, φi i r = sec i)

/-- `SheafCond` is model-independent: verifying it for a single choice of rational localizations
`Ci, Cij` implies `SheafCond` for all models. -/
lemma sheafCond_of_one_model {R : Type u} [CommRing R] [TopologicalSpace R] (Rplus : Subring R)
    {m : ℕ} (T : Fin m → Set R) (s : Fin m → R)
    (Ci : Fin m → Type u) [∀ i, CommRing (Ci i)] [∀ i, TopologicalSpace (Ci i)]
    (Ciplus : ∀ i, Subring (Ci i)) (ψi : ∀ i, R →+* Ci i)
    (hlocCi : ∀ i, IsRationalLoc R Rplus (T i) (s i) (Ci i) (Ciplus i) (ψi i))
    (Cij : Fin m → Fin m → Type u) [∀ i j, CommRing (Cij i j)]
    [∀ i j, TopologicalSpace (Cij i j)]
    (Cijplus : ∀ i j, Subring (Cij i j)) (ψij : ∀ i j, R →+* Cij i j)
    (hlocCij : ∀ i j, IsRationalLoc R Rplus (setMul (insert (s i) (T i)) (insert (s j) (T j)))
      (s i * s j) (Cij i j) (Cijplus i j) (ψij i j))
    (cL : ∀ i j, Ci i →+* Cij i j) (cR : ∀ i j, Ci j →+* Cij i j)
    (hcL : ∀ i j, Continuous (cL i j) ∧ (∀ b ∈ Ciplus i, cL i j b ∈ Cijplus i j) ∧
      (cL i j).comp (ψi i) = ψij i j)
    (hcR : ∀ i j, Continuous (cR i j) ∧ (∀ b ∈ Ciplus j, cR i j b ∈ Cijplus i j) ∧
      (cR i j).comp (ψi j) = ψij i j)
    (hinj : ∀ r₁ r₂ : R, (∀ i, ψi i r₁ = ψi i r₂) → r₁ = r₂)
    (hglue : ∀ sec : ∀ i, Ci i,
      (∀ i j, cL i j (sec i) = cR i j (sec j)) → ∃ r : R, ∀ i, ψi i r = sec i) :
    SheafCond R Rplus T s := by
  intro Bi _ _ Biplus φi hlocBi Bij _ _ Bijplus φij hlocBij resL resR hresL hresR
  have heq_i : ∀ i, ∃ e : Bi i ≃+* Ci i,
      Continuous e ∧ Continuous e.symm ∧
      (∀ b ∈ Biplus i, e b ∈ Ciplus i) ∧ (∀ c ∈ Ciplus i, e.symm c ∈ Biplus i) ∧
      e.toRingHom.comp (φi i) = ψi i ∧ e.symm.toRingHom.comp (ψi i) = φi i :=
    fun i => isRationalLoc_equiv (hlocBi i) (hlocCi i)
  choose ei hei_cont hei_scont hei_plus hei_splus hei_comp hei_scomp using heq_i
  have heq_ij : ∀ i j, ∃ e : Bij i j ≃+* Cij i j,
      Continuous e ∧ Continuous e.symm ∧
      (∀ b ∈ Bijplus i j, e b ∈ Cijplus i j) ∧ (∀ c ∈ Cijplus i j, e.symm c ∈ Bijplus i j) ∧
      e.toRingHom.comp (φij i j) = ψij i j ∧ e.symm.toRingHom.comp (ψij i j) = φij i j :=
    fun i j => isRationalLoc_equiv (hlocBij i j) (hlocCij i j)
  choose eij heij_cont heij_scont heij_plus heij_splus heij_comp heij_scomp using heq_ij
  have hcommL : ∀ i j, (eij i j).toRingHom.comp (resL i j) = (cL i j).comp (ei i).toRingHom := by
    intro i j
    rcases (hlocCi i).2.2.2.2.1 with ⟨u, hu_eq, hu_T⟩
    let v : (Cij i j)ˣ := Units.map (cL i j).toMonoidHom u
    have hv_eq : (v : Cij i j) = ψij i j (s i) := by
      change cL i j (u : Ci i) = ψij i j (s i)
      rw [hu_eq]
      exact RingHom.congr_fun (hcL i j).2.2 (s i)
    have hv_T : ∀ t ∈ T i, ψij i j t * ((v⁻¹ : (Cij i j)ˣ) : Cij i j) ∈ Cijplus i j := by
      intro t ht
      have heq : ψij i j t * ((v⁻¹ : (Cij i j)ˣ) : Cij i j) =
          cL i j (ψi i t * ((u⁻¹ : (Ci i)ˣ) : Ci i)) := by
        rw [map_mul]
        have h1 : cL i j (ψi i t) = ψij i j t := RingHom.congr_fun (hcL i j).2.2 t
        rw [h1]; rfl
      rw [heq]
      exact (hcL i j).2.1 _ (hu_T t ht)
    rcases (hlocBi i).2.2.2.2.2 (Cij i j) (Cijplus i j) (ψij i j)
      (hlocCij i j).1 (hlocCij i j).2.1 (hlocCij i j).2.2.1 (hlocCij i j).2.2.2.1
      ⟨v, hv_eq, hv_T⟩ with ⟨χ, _, huniq⟩
    have h1 : (eij i j).toRingHom.comp (resL i j) = χ := huniq _
      ⟨(heij_cont i j).comp (hresL i j).1,
       fun b hb => heij_plus i j _ ((hresL i j).2.1 b hb),
       by rw [RingHom.comp_assoc, (hresL i j).2.2, heij_comp i j]⟩
    have h2 : (cL i j).comp (ei i).toRingHom = χ := huniq _
      ⟨(hcL i j).1.comp (hei_cont i),
       fun b hb => (hcL i j).2.1 _ (hei_plus i b hb),
       by rw [RingHom.comp_assoc, hei_comp i, (hcL i j).2.2]⟩
    exact h1.trans h2.symm
  have hcommR : ∀ i j, (eij i j).toRingHom.comp (resR i j) = (cR i j).comp (ei j).toRingHom := by
    intro i j
    rcases (hlocCi j).2.2.2.2.1 with ⟨u, hu_eq, hu_T⟩
    let v : (Cij i j)ˣ := Units.map (cR i j).toMonoidHom u
    have hv_eq : (v : Cij i j) = ψij i j (s j) := by
      change cR i j (u : Ci j) = ψij i j (s j)
      rw [hu_eq]
      exact RingHom.congr_fun (hcR i j).2.2 (s j)
    have hv_T : ∀ t ∈ T j, ψij i j t * ((v⁻¹ : (Cij i j)ˣ) : Cij i j) ∈ Cijplus i j := by
      intro t ht
      have heq : ψij i j t * ((v⁻¹ : (Cij i j)ˣ) : Cij i j) =
          cR i j (ψi j t * ((u⁻¹ : (Ci j)ˣ) : Ci j)) := by
        rw [map_mul]
        have h1 : cR i j (ψi j t) = ψij i j t := RingHom.congr_fun (hcR i j).2.2 t
        rw [h1]; rfl
      rw [heq]
      exact (hcR i j).2.1 _ (hu_T t ht)
    rcases (hlocBi j).2.2.2.2.2 (Cij i j) (Cijplus i j) (ψij i j)
      (hlocCij i j).1 (hlocCij i j).2.1 (hlocCij i j).2.2.1 (hlocCij i j).2.2.2.1
      ⟨v, hv_eq, hv_T⟩ with ⟨χ, _, huniq⟩
    have h1 : (eij i j).toRingHom.comp (resR i j) = χ := huniq _
      ⟨(heij_cont i j).comp (hresR i j).1,
       fun b hb => heij_plus i j _ ((hresR i j).2.1 b hb),
       by rw [RingHom.comp_assoc, (hresR i j).2.2, heij_comp i j]⟩
    have h2 : (cR i j).comp (ei j).toRingHom = χ := huniq _
      ⟨(hcR i j).1.comp (hei_cont j),
       fun b hb => (hcR i j).2.1 _ (hei_plus j b hb),
       by rw [RingHom.comp_assoc, hei_comp j, (hcR i j).2.2]⟩
    exact h1.trans h2.symm
  constructor
  · intro r₁ r₂ h
    refine hinj r₁ r₂ fun i => ?_
    have h1 : ψi i r₁ = ei i (φi i r₁) := (RingHom.congr_fun (hei_comp i) r₁).symm
    have h2 : ψi i r₂ = ei i (φi i r₂) := (RingHom.congr_fun (hei_comp i) r₂).symm
    rw [h1, h2, h i]
  · intro sec hsec
    have hsec' : ∀ i j, cL i j (ei i (sec i)) = cR i j (ei j (sec j)) := by
      intro i j
      have hL : cL i j (ei i (sec i)) = eij i j (resL i j (sec i)) :=
        (RingHom.congr_fun (hcommL i j) (sec i)).symm
      have hR : cR i j (ei j (sec j)) = eij i j (resR i j (sec j)) :=
        (RingHom.congr_fun (hcommR i j) (sec j)).symm
      rw [hL, hR, hsec i j]
    rcases hglue (fun i => ei i (sec i)) hsec' with ⟨r, hr⟩
    refine ⟨r, fun i => ?_⟩
    have h1 : φi i r = (ei i).symm (ψi i r) := (RingHom.congr_fun (hei_scomp i) r).symm
    rw [h1, hr i, (ei i).symm_apply_apply]

/-- Helper: `U(T₁·T₂ / s₁·s₂) ⊆ U(T₁ / s₁)` whenever `s₂ ∈ T₂`. -/
lemma inRational_setMul_left {R : Type u} [CommRing R] [TopologicalSpace R] {Rplus : Subring R}
    {T₁ T₂ : Set R} {s₁ s₂ : R} (hs₂ : s₂ ∈ T₂) (x : SpaPoint R Rplus)
    (h : InRational (setMul T₁ T₂) (s₁ * s₂) x) : InRational T₁ s₁ x := by
  let _ := x.inst
  rcases h with ⟨hne, hle⟩
  rw [map_mul] at hne
  have hs₁_ne : x.val s₁ ≠ 0 := left_ne_zero_of_mul hne
  have hs₂_ne : x.val s₂ ≠ 0 := right_ne_zero_of_mul hne
  have hs₂_pos : 0 < x.val s₂ := lt_of_le_of_ne zero_le hs₂_ne.symm
  refine ⟨hs₁_ne, fun t ht => ?_⟩
  have h1 := hle (t * s₂) ⟨t, ht, s₂, hs₂, rfl⟩
  rw [map_mul, map_mul] at h1
  by_contra hnot
  push Not at hnot
  exact not_lt_of_ge h1 (mul_lt_mul_of_pos_right hnot hs₂_pos)

/-- Helper: `U(T₁·T₂ / s₁·s₂) ⊆ U(T₂ / s₂)` whenever `s₁ ∈ T₁`. -/
lemma inRational_setMul_right {R : Type u} [CommRing R] [TopologicalSpace R] {Rplus : Subring R}
    {T₁ T₂ : Set R} {s₁ s₂ : R} (hs₁ : s₁ ∈ T₁) (x : SpaPoint R Rplus)
    (h : InRational (setMul T₁ T₂) (s₁ * s₂) x) : InRational T₂ s₂ x := by
  let _ := x.inst
  rcases h with ⟨hne, hle⟩
  rw [map_mul] at hne
  have hs₁_ne : x.val s₁ ≠ 0 := left_ne_zero_of_mul hne
  have hs₂_ne : x.val s₂ ≠ 0 := right_ne_zero_of_mul hne
  have hs₁_pos : 0 < x.val s₁ := lt_of_le_of_ne zero_le hs₁_ne.symm
  refine ⟨hs₂_ne, fun t ht => ?_⟩
  have h1 := hle (s₁ * t) ⟨s₁, hs₁, t, ht, rfl⟩
  rw [map_mul, map_mul] at h1
  by_contra hnot
  push Not at hnot
  exact not_lt_of_ge h1 (mul_lt_mul_of_pos_left hnot hs₁_pos)

/-- Buzzard-Verberkmoes Lemmas 4–5 (simple Laurent cover): for any uniform complete Tate Huber
pair `(R, Rplus)` and any `f ∈ R`, the 2-element Laurent cover `{U({1, f}/1), U({1, f}/f)}`
satisfies `SheafCond`. -/
lemma simple_laurent_sheaf {R : Type u} [CommRing R] [TopologicalSpace R]
    (hR : IsCompleteTateRing R) (Rplus : Subring R) (hRplus : IsRingOfIntegralElements R Rplus)
    (hunif : IsUniform R) (f : R) :
    SheafCond R Rplus (![({1, f} : Set R), {1, f}]) (![(1 : R), f]) := by
  classical
  have _ : IsTopologicalRing R := hR.1.1
  have _ : T2Space R := hR.2.1
  let T : Fin 2 → Set R := ![({1, f} : Set R), {1, f}]
  let s : Fin 2 → R := ![(1 : R), f]
  have hsT : ∀ i : Fin 2, s i ∈ T i := by
    intro i; fin_cases i <;> simp [T, s]
  have hT_prop : ∀ i : Fin 2, (T i).Finite ∧ Ideal.span (T i) = ⊤ := by
    intro i
    have hfin : (T i).Finite := by fin_cases i <;> simp [T]
    have h1 : (1 : R) ∈ T i := by fin_cases i <;> simp [T]
    refine ⟨hfin, eq_top_iff.mpr fun r _ => ?_⟩
    simpa using Ideal.mul_mem_left _ r (Ideal.subset_span h1)
  have hTij_prop : ∀ i j : Fin 2, (setMul (T i) (T j)).Finite ∧
      Ideal.span (setMul (T i) (T j)) = ⊤ := by
    intro i j
    have hfin : (setMul (T i) (T j)).Finite := by
      have heq : setMul (T i) (T j) = Set.image2 (· * ·) (T i) (T j) := by
        ext x
        simp only [setMul, Set.mem_image2, Set.mem_ofPred_eq]
        exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩,
          fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩⟩
      rw [heq]
      exact (hT_prop i).1.image2 (· * ·) (hT_prop j).1
    refine ⟨hfin, eq_top_iff.mpr fun r _ => ?_⟩
    have h1i : (1 : R) ∈ T i := by fin_cases i <;> simp [T]
    have h1j : (1 : R) ∈ T j := by fin_cases j <;> simp [T]
    have h1 : (1 : R) ∈ setMul (T i) (T j) := ⟨1, h1i, 1, h1j, (mul_one 1).symm⟩
    simpa using Ideal.mul_mem_left _ r (Ideal.subset_span h1)
  have hcov : ∀ x : SpaPoint R Rplus, ∃ i : Fin 2, InRational (T i) (s i) x := by
    intro x
    let _ := x.inst
    by_cases hle : x.val f ≤ 1
    · refine ⟨0, ?_, ?_⟩
      · simp [s]
      · rintro t (rfl | rfl) <;> simp [s, hle]
    · push Not at hle
      refine ⟨1, ?_, ?_⟩
      · intro h0; dsimp [s] at h0; rw [h0] at hle; exact not_lt_of_ge zero_le hle
      · rintro t (rfl | rfl)
        · exact le_of_lt (by simpa [s] using hle)
        · exact le_rfl
  rcases exists_tateData_le_Aplus hR.1 Rplus hRplus with ⟨D, hDR₀_le, hbasR⟩
  rcases (isBounded_iff_of_basis D hbasR (powerBoundedSet R)).mp hunif with ⟨K, hK⟩
  -- Build canonical models Ci and Cij
  let DLi : ∀ i : Fin 2, TateData (Localization.Away (s i)) :=
    fun i => ratLocPreData D (T i) (s i) (hT_prop i).2
  let Ci : Fin 2 → Type u := fun i => TateCompletion.Completion (DLi i)
  let DCi : ∀ i, TateData (Ci i) := fun i => TateCompletion.completionData (DLi i)
  let _ : ∀ i, TopologicalSpace (Ci i) := fun i => (DCi i).topology
  let ψi : ∀ i, R →+* Ci i := fun i =>
    (TateCompletion.toCompletion (DLi i)).comp (algebraMap R (Localization.Away (s i)))
  have hlocCi : ∀ i, IsRationalLoc R Rplus (T i) (s i) (Ci i) _ (ψi i) :=
    fun i => canonical_isRationalLoc hR.1 Rplus hRplus D hDR₀_le hbasR (T i) (s i)
      (hT_prop i).1 (hT_prop i).2
  let DLij : ∀ i j : Fin 2, TateData (Localization.Away (s i * s j)) :=
    fun i j => ratLocPreData D (setMul (T i) (T j)) (s i * s j) (hTij_prop i j).2
  let Cij : Fin 2 → Fin 2 → Type u := fun i j => TateCompletion.Completion (DLij i j)
  let DCij : ∀ i j, TateData (Cij i j) := fun i j => TateCompletion.completionData (DLij i j)
  let _ : ∀ i j, TopologicalSpace (Cij i j) := fun i j => (DCij i j).topology
  let ψij : ∀ i j, R →+* Cij i j := fun i j =>
    (TateCompletion.toCompletion (DLij i j)).comp (algebraMap R (Localization.Away (s i * s j)))
  have hlocCij : ∀ i j, IsRationalLoc R Rplus (setMul (T i) (T j)) (s i * s j)
      (Cij i j) _ (ψij i j) :=
    fun i j => canonical_isRationalLoc hR.1 Rplus hRplus D hDR₀_le hbasR
      (setMul (T i) (T j)) (s i * s j) (hTij_prop i j).1 (hTij_prop i j).2
  have hcL_ex : ∀ i j, ∃ c : Ci i →+* Cij i j,
      Continuous c ∧ (∀ b ∈ _, c b ∈ _) ∧ c.comp (ψi i) = ψij i j :=
    fun i j => by
      rcases exists_unique_restriction_of_subset
        (inRational_setMul_left (hsT j)) (hlocCi i) (hlocCij i j) with ⟨c, hc, _⟩
      exact ⟨c, hc⟩
  choose cL hcL using hcL_ex
  have hcR_ex : ∀ i j, ∃ c : Ci j →+* Cij i j,
      Continuous c ∧ (∀ b ∈ _, c b ∈ _) ∧ c.comp (ψi j) = ψij i j :=
    fun i j => by
      rcases exists_unique_restriction_of_subset
        (inRational_setMul_right (hsT i)) (hlocCi j) (hlocCij i j) with ⟨c, hc, _⟩
      exact ⟨c, hc⟩
  choose cR hcR using hcR_ex
  have hinj : ∀ r₁ r₂ : R, (∀ i, ψi i r₁ = ψi i r₂) → r₁ = r₂ :=
    (universal_strict_and_injective hR Rplus hRplus hunif T s hT_prop hcov Ci _ ψi hlocCi).2
  have hlocCij' : ∀ i j, IsRationalLoc R Rplus (setMul (insert (s i) (T i)) (insert (s j) (T j)))
      (s i * s j) (Cij i j)
      (integralClosureSubring ((DCij i j).R₀ ⊔ Subring.map (TateCompletion.toCompletion (DLij i j))
        (Subring.closure (algebraMap R (Localization.Away (s i * s j)) '' (Rplus : Set R) ∪
          (fun t => algebraMap R (Localization.Away (s i * s j)) t *
            IsLocalization.Away.invSelf (s i * s j)) '' setMul (T i) (T j)))))
      (ψij i j) := by
    intro i j
    rw [Set.insert_eq_of_mem (hsT i), Set.insert_eq_of_mem (hsT j)]
    exact hlocCij i j
  refine sheafCond_of_one_model Rplus T s Ci _ ψi hlocCi Cij _ ψij hlocCij' cL cR hcL hcR hinj ?_
  -- Gluing on (0, 1): L₀ = Away 1, L₁ = Away f, L₀₁ = Away (1 * f)
  intro sec hsec
  let L₀ := Localization.Away (s 0)
  let L₁ := Localization.Away (s 1)
  let L₀₁ := Localization.Away (s 0 * s 1)
  let loc₀ : R →+* L₀ := algebraMap R L₀
  let loc₁ : R →+* L₁ := algebraMap R L₁
  let loc₀₁ : R →+* L₀₁ := algebraMap R L₀₁
  let ι₀ : L₀ →+* Ci 0 := TateCompletion.toCompletion (DLi 0)
  let ι₁ : L₁ →+* Ci 1 := TateCompletion.toCompletion (DLi 1)
  let ι₀₁ : L₀₁ →+* Cij 0 1 := TateCompletion.toCompletion (DLij 0 1)
  have hu0_01 : IsUnit (loc₀₁ (s 0)) := by change IsUnit (loc₀₁ 1); rw [map_one]; exact isUnit_one
  have hu1_01 : IsUnit (loc₀₁ (s 1)) := by
    have hu : IsUnit (loc₀₁ (s 0 * s 1)) := IsLocalization.Away.algebraMap_isUnit (s 0 * s 1)
    have heq : loc₀₁ (s 0 * s 1) = loc₀₁ (s 1) := by
      change loc₀₁ (1 * f) = loc₀₁ f; rw [one_mul]
    rwa [heq] at hu
  have hu01_1 : IsUnit (loc₁ (s 0 * s 1)) := by
    have hu : IsUnit (loc₁ (s 1)) := IsLocalization.Away.algebraMap_isUnit (s 1)
    have heq : loc₁ (s 0 * s 1) = loc₁ (s 1) := by
      change loc₁ (1 * f) = loc₁ f; rw [one_mul]
    rwa [heq]
  let α₀ : L₀ →+* L₀₁ := IsLocalization.Away.lift (s 0) hu0_01
  let α₁ : L₁ →+* L₀₁ := IsLocalization.Away.lift (s 1) hu1_01
  let β₁ : L₀₁ →+* L₁ := IsLocalization.Away.lift (s 0 * s 1) hu01_1
  have hβα₁ : β₁.comp α₁ = RingHom.id L₁ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (s 1)) ?_
    ext r
    change β₁ (α₁ (loc₁ r)) = loc₁ r
    rw [IsLocalization.Away.lift_eq (s 1) hu1_01 r,
      IsLocalization.Away.lift_eq (s 0 * s 1) hu01_1 r]
  have hα₁_inj : Function.Injective α₁ := fun x y h => by
    have := congrArg β₁ h
    have hx : β₁ (α₁ x) = x := RingHom.congr_fun hβα₁ x
    have hy : β₁ (α₁ y) = y := RingHom.congr_fun hβα₁ y
    rwa [hx, hy] at this
  have hα₀_inv : α₀ (IsLocalization.Away.invSelf (s 0)) = 1 := by
    have h1 : α₀ (loc₀ (s 0) * IsLocalization.Away.invSelf (s 0)) = 1 := by
      rw [IsLocalization.Away.mul_invSelf, map_one]
    rw [map_mul, IsLocalization.Away.lift_eq (s 0) hu0_01 (s 0)] at h1
    change loc₀₁ 1 * α₀ (IsLocalization.Away.invSelf (s 0)) = 1 at h1
    rwa [map_one, one_mul] at h1
  have hα₁_inv :
      α₁ (IsLocalization.Away.invSelf (s 1)) = IsLocalization.Away.invSelf (s 0 * s 1) := by
    have h1 : α₁ (loc₁ (s 1) * IsLocalization.Away.invSelf (s 1)) = 1 := by
      rw [IsLocalization.Away.mul_invSelf, map_one]
    rw [map_mul, IsLocalization.Away.lift_eq (s 1) hu1_01 (s 1)] at h1
    have h1' : loc₀₁ (s 0 * s 1) * α₁ (IsLocalization.Away.invSelf (s 1)) = 1 := by
      have heq : loc₀₁ (s 0 * s 1) = loc₀₁ (s 1) := by
        change loc₀₁ (1 * f) = loc₀₁ f; rw [one_mul]
      rwa [heq]
    calc α₁ (IsLocalization.Away.invSelf (s 1))
        = IsLocalization.Away.invSelf (s 0 * s 1) *
            (loc₀₁ (s 0 * s 1) * α₁ (IsLocalization.Away.invSelf (s 1))) := by
          rw [← mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
            IsLocalization.Away.mul_invSelf, one_mul]
      _ = IsLocalization.Away.invSelf (s 0 * s 1) := by rw [h1', mul_one]
  -- α₀ and α₁ send DLi.R₀ into (DLij 0 1).R₀, hence cL 0 1 and cR 0 1 preserve .grp m
  have hα₀_R₀ : ∀ y ∈ (DLi 0).R₀, α₀ y ∈ (DLij 0 1).R₀ := by
    have hle : (DLi 0).R₀ ≤ (DLij 0 1).R₀.comap α₀ := by
      change Subring.closure _ ≤ _
      rw [Subring.closure_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
      · change α₀ (loc₀ a) ∈ (DLij 0 1).R₀
        rw [IsLocalization.Away.lift_eq (s 0) hu0_01 a]
        exact Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)
      · change α₀ (loc₀ t * IsLocalization.Away.invSelf (s 0)) ∈ (DLij 0 1).R₀
        rw [map_mul, IsLocalization.Away.lift_eq (s 0) hu0_01 t, hα₀_inv, mul_one]
        have hmem : loc₀₁ (t * f) * IsLocalization.Away.invSelf (s 0 * s 1) ∈ (DLij 0 1).R₀ :=
          Subring.subset_closure (Or.inr ⟨t * f, ⟨t, ht, f, hsT 1, rfl⟩, rfl⟩)
        have heq : loc₀₁ (t * f) * IsLocalization.Away.invSelf (s 0 * s 1) = loc₀₁ t := by
          have hs_eq : s 0 * s 1 = f := one_mul f
          rw [map_mul, mul_assoc, ← hs_eq, IsLocalization.Away.mul_invSelf, mul_one]
        rwa [heq] at hmem
    exact hle
  have hα₁_R₀ : ∀ y ∈ (DLi 1).R₀, α₁ y ∈ (DLij 0 1).R₀ := by
    have hle : (DLi 1).R₀ ≤ (DLij 0 1).R₀.comap α₁ := by
      change Subring.closure _ ≤ _
      rw [Subring.closure_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
      · change α₁ (loc₁ a) ∈ (DLij 0 1).R₀
        rw [IsLocalization.Away.lift_eq (s 1) hu1_01 a]
        exact Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)
      · change α₁ (loc₁ t * IsLocalization.Away.invSelf (s 1)) ∈ (DLij 0 1).R₀
        rw [map_mul, IsLocalization.Away.lift_eq (s 1) hu1_01 t, hα₁_inv]
        have hmem : loc₀₁ (1 * t) * IsLocalization.Away.invSelf (s 0 * s 1) ∈ (DLij 0 1).R₀ :=
          Subring.subset_closure (Or.inr ⟨1 * t, ⟨1, hsT 0, t, ht, rfl⟩, rfl⟩)
        rwa [one_mul] at hmem
    exact hle
  have hcL_eq : (cL 0 1).comp ι₀ = ι₀₁.comp α₀ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (s 0)) ?_
    ext r
    change ((cL 0 1).comp (ψi 0)) r = ι₀₁ (α₀ (loc₀ r))
    rw [RingHom.congr_fun (hcL 0 1).2.2 r, IsLocalization.Away.lift_eq (s 0) hu0_01 r]
    rfl
  have hcR_eq : (cR 0 1).comp ι₁ = ι₀₁.comp α₁ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (s 1)) ?_
    ext r
    change ((cR 0 1).comp (ψi 1)) r = ι₀₁ (α₁ (loc₁ r))
    rw [RingHom.congr_fun (hcR 0 1).2.2 r, IsLocalization.Away.lift_eq (s 1) hu1_01 r]
    rfl
  have hcL_grp : ∀ (m : ℕ) (b : Ci 0), b ∈ (DCi 0).grp m → cL 0 1 b ∈ (DCij 0 1).grp m := by
    intro m b hb
    rcases TateCompletion.mkCompletion_surjective (DLi 0) b with ⟨u, rfl⟩
    rcases (TateCompletion.mk_mem_completionGrp_iff (DLi 0) m u).mp hb with ⟨N, hN⟩
    have htend : Tendsto (fun k => ι₀ (u.1 k)) atTop
        (nhds (TateCompletion.mkCompletion (DLi 0) u)) := by
      rw [(DCi 0).tendsto_iff]
      intro p
      rcases u.2 p with ⟨M, hM⟩
      refine ⟨M, fun k hk => ?_⟩
      change TateCompletion.mkCompletionHom (DLi 0) _ - TateCompletion.mkCompletionHom (DLi 0) u ∈ _
      rw [← map_sub]
      exact (TateCompletion.mk_mem_completionGrp_iff (DLi 0) p _).mpr ⟨M, fun j hj => hM k hk j hj⟩
    have hlim : Tendsto (fun k => cL 0 1 (ι₀ (u.1 k))) atTop
        (nhds (cL 0 1 (TateCompletion.mkCompletion (DLi 0) u))) :=
      ((hcL 0 1).1.tendsto _).comp htend
    have hclosed : IsClosed ((DCij 0 1).grp m : Set (Cij 0 1)) := by
      have _ : IsTopologicalRing (Cij 0 1) := (DCij 0 1).isTopologicalRing
      exact AddSubgroup.isClosed_of_isOpen ((DCij 0 1).grp m) ((DCij 0 1).isOpen_grp m)
    refine hclosed.mem_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
    have hck : cL 0 1 (ι₀ (u.1 k)) = ι₀₁ (α₀ (u.1 k)) := RingHom.congr_fun hcL_eq (u.1 k)
    rw [hck]
    refine (TateCompletion.toCompletion_mem_grp_iff (DLij 0 1) m _).mpr ?_
    rcases hN k hk with ⟨y, hy, hy_eq⟩
    refine ⟨α₀ y, hα₀_R₀ y hy, ?_⟩
    rw [hy_eq, map_mul, map_pow]
    have hϖ : α₀ ((DLi 0).ϖ : L₀) = ((DLij 0 1).ϖ : L₀₁) :=
      IsLocalization.Away.lift_eq (s 0) hu0_01 (D.ϖ : R)
    rw [hϖ]
  have hcR_grp : ∀ (m : ℕ) (b : Ci 1), b ∈ (DCi 1).grp m → cR 0 1 b ∈ (DCij 0 1).grp m := by
    intro m b hb
    rcases TateCompletion.mkCompletion_surjective (DLi 1) b with ⟨u, rfl⟩
    rcases (TateCompletion.mk_mem_completionGrp_iff (DLi 1) m u).mp hb with ⟨N, hN⟩
    have htend : Tendsto (fun k => ι₁ (u.1 k)) atTop
        (nhds (TateCompletion.mkCompletion (DLi 1) u)) := by
      rw [(DCi 1).tendsto_iff]
      intro p
      rcases u.2 p with ⟨M, hM⟩
      refine ⟨M, fun k hk => ?_⟩
      change TateCompletion.mkCompletionHom (DLi 1) _ - TateCompletion.mkCompletionHom (DLi 1) u ∈ _
      rw [← map_sub]
      exact (TateCompletion.mk_mem_completionGrp_iff (DLi 1) p _).mpr ⟨M, fun j hj => hM k hk j hj⟩
    have hlim : Tendsto (fun k => cR 0 1 (ι₁ (u.1 k))) atTop
        (nhds (cR 0 1 (TateCompletion.mkCompletion (DLi 1) u))) :=
      ((hcR 0 1).1.tendsto _).comp htend
    have hclosed : IsClosed ((DCij 0 1).grp m : Set (Cij 0 1)) := by
      have _ : IsTopologicalRing (Cij 0 1) := (DCij 0 1).isTopologicalRing
      exact AddSubgroup.isClosed_of_isOpen ((DCij 0 1).grp m) ((DCij 0 1).isOpen_grp m)
    refine hclosed.mem_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
    have hck : cR 0 1 (ι₁ (u.1 k)) = ι₀₁ (α₁ (u.1 k)) := RingHom.congr_fun hcR_eq (u.1 k)
    rw [hck]
    refine (TateCompletion.toCompletion_mem_grp_iff (DLij 0 1) m _).mpr ?_
    rcases hN k hk with ⟨y, hy, hy_eq⟩
    refine ⟨α₁ y, hα₁_R₀ y hy, ?_⟩
    rw [hy_eq, map_mul, map_pow]
    have hϖ : α₁ ((DLi 1).ϖ : L₁) = ((DLij 0 1).ϖ : L₀₁) :=
      IsLocalization.Away.lift_eq (s 1) hu1_01 (D.ϖ : R)
    rw [hϖ]
  -- BV Lemma 4: every z ∈ (DLij 0 1).R₀ splits as loc₀₁ u - α₁ v with loc₀ u ∈ R₀, v ∈ R₁
  have hsplit : ∀ z ∈ (DLij 0 1).R₀,
      ∃ (u : R) (v : L₁), loc₀ u ∈ (DLi 0).R₀ ∧ v ∈ (DLi 1).R₀ ∧ z = loc₀₁ u - α₁ v := by
    have hmul_f : loc₀₁ f * IsLocalization.Away.invSelf (s 0 * s 1) = 1 := by
      have hs_eq : s 0 * s 1 = f := one_mul f
      rw [← hs_eq]
      exact IsLocalization.Away.mul_invSelf (s 0 * s 1)
    let uf : L₀₁ˣ := ⟨loc₀₁ f, IsLocalization.Away.invSelf (s 0 * s 1), hmul_f,
      by rw [mul_comm]; exact hmul_f⟩
    let M : Subring L₀₁ :=
      { carrier := {z : L₀₁ | ∃ (p : ℕ) (a : Fin p → R) (e : Fin p → ℤ),
          (∀ l, a l ∈ D.R₀) ∧ z = ∑ l : Fin p, loc₀₁ (a l) * ((uf ^ (e l) : L₀₁ˣ) : L₀₁)}
        zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, by simp⟩
        one_mem' := ⟨1, fun _ => 1, fun _ => 0, fun _ => D.R₀.one_mem, by simp⟩
        neg_mem' := by
          rintro _ ⟨p, a, e, ha, rfl⟩
          refine ⟨p, fun l => -a l, e, fun l => D.R₀.neg_mem (ha l), ?_⟩
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => by rw [map_neg]; ring
        add_mem' := by
          rintro _ _ ⟨p₁, a₁, e₁, ha₁, rfl⟩ ⟨p₂, a₂, e₂, ha₂, rfl⟩
          refine ⟨p₁ + p₂, Fin.append a₁ a₂, Fin.append e₁ e₂,
            fun l => Fin.addCases (fun i => by simpa using ha₁ i) (fun i => by simpa using ha₂ i) l,
            ?_⟩
          rw [Fin.sum_univ_add]
          simp [Fin.append_left, Fin.append_right]
        mul_mem' := by
          rintro _ _ ⟨p₁, a₁, e₁, ha₁, rfl⟩ ⟨p₂, a₂, e₂, ha₂, rfl⟩
          let eqv := finProdFinEquiv (m := p₁) (n := p₂)
          refine ⟨p₁ * p₂, fun l => a₁ (eqv.symm l).1 * a₂ (eqv.symm l).2,
            fun l => e₁ (eqv.symm l).1 + e₂ (eqv.symm l).2,
            fun l => D.R₀.mul_mem (ha₁ _) (ha₂ _), ?_⟩
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine (Equiv.sum_comp eqv.symm _).symm.trans ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, zpow_add, Units.val_mul]
          ring }
    have hleM : (DLij 0 1).R₀ ≤ M := by
      change Subring.closure _ ≤ M
      rw [Subring.closure_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨t, ⟨t₁, ht₁, t₂, ht₂, rfl⟩, rfl⟩)
      · refine ⟨1, fun _ => a, fun _ => 0, fun _ => ha, ?_⟩
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zpow_zero,
          Units.val_one, mul_one]; rfl
      · rcases ht₁ with ht₁ | ht₁ <;> rcases ht₂ with ht₂ | ht₂
        · rw [ht₁, ht₂]
          refine ⟨1, fun _ => 1, fun _ => -1, fun _ => D.R₀.one_mem, ?_⟩
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_one,
            zpow_neg, zpow_one, one_mul, mul_one]
          rfl
        · rw [ht₁, ht₂]
          refine ⟨1, fun _ => 1, fun _ => 0, fun _ => D.R₀.one_mem, ?_⟩
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_one,
            zpow_zero, Units.val_one, one_mul]
          exact hmul_f
        · rw [ht₁, ht₂]
          refine ⟨1, fun _ => 1, fun _ => 0, fun _ => D.R₀.one_mem, ?_⟩
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_one,
            zpow_zero, Units.val_one, mul_one]
          exact hmul_f
        · rw [ht₁, ht₂]
          refine ⟨1, fun _ => 1, fun _ => 1, fun _ => D.R₀.one_mem, ?_⟩
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_one,
            zpow_one, one_mul]
          change loc₀₁ (f * f) * IsLocalization.Away.invSelf (s 0 * s 1) = loc₀₁ f
          rw [map_mul, mul_assoc, hmul_f, mul_one]
    intro z hz
    rcases hleM hz with ⟨p, a, e, ha, rfl⟩
    let uR : R := ∑ l ∈ Finset.univ.filter (fun l : Fin p => 0 ≤ e l), a l * f ^ (e l).toNat
    let vL : L₁ := ∑ l ∈ Finset.univ.filter (fun l : Fin p => e l < 0),
      loc₁ (a l) * (IsLocalization.Away.invSelf (s 1)) ^ (-e l).toNat
    have huR : loc₀ uR ∈ (DLi 0).R₀ := by
      rw [map_sum]
      refine (DLi 0).R₀.sum_mem fun l _ => ?_
      rw [map_mul, map_pow]
      have ha_mem : loc₀ (a l) ∈ (DLi 0).R₀ := Subring.subset_closure (Or.inl ⟨a l, ha l, rfl⟩)
      have hf_mem : loc₀ f ∈ (DLi 0).R₀ := by
        have h1 : loc₀ f * IsLocalization.Away.invSelf (s 0) ∈ (DLi 0).R₀ :=
          Subring.subset_closure (Or.inr ⟨f, Or.inr rfl, rfl⟩)
        have hinv1 : (IsLocalization.Away.invSelf (s 0) : L₀) = 1 := by
          have hm : loc₀ (s 0) * IsLocalization.Away.invSelf (s 0) = 1 :=
            IsLocalization.Away.mul_invSelf (s 0)
          change loc₀ 1 * IsLocalization.Away.invSelf (s 0) = 1 at hm
          rwa [map_one, one_mul] at hm
        rwa [hinv1, mul_one] at h1
      exact (DLi 0).R₀.mul_mem ha_mem ((DLi 0).R₀.pow_mem hf_mem _)
    have hvL : vL ∈ (DLi 1).R₀ := by
      refine (DLi 1).R₀.sum_mem fun l _ => ?_
      have ha_mem : loc₁ (a l) ∈ (DLi 1).R₀ := Subring.subset_closure (Or.inl ⟨a l, ha l, rfl⟩)
      have hinv_mem : IsLocalization.Away.invSelf (s 1) ∈ (DLi 1).R₀ := by
        have h1 : loc₁ 1 * IsLocalization.Away.invSelf (s 1) ∈ (DLi 1).R₀ :=
          Subring.subset_closure (Or.inr ⟨1, Or.inl rfl, rfl⟩)
        rwa [map_one, one_mul] at h1
      exact (DLi 1).R₀.mul_mem ha_mem ((DLi 1).R₀.pow_mem hinv_mem _)
    refine ⟨uR, -vL, huR, (DLi 1).R₀.neg_mem hvL, ?_⟩
    rw [map_neg, sub_neg_eq_add]
    have hsplit_sum : (∑ l : Fin p, loc₀₁ (a l) * ((uf ^ (e l) : L₀₁ˣ) : L₀₁)) =
        (∑ l ∈ Finset.univ.filter (fun l : Fin p => 0 ≤ e l),
          loc₀₁ (a l) * ((uf ^ (e l) : L₀₁ˣ) : L₀₁)) +
        (∑ l ∈ Finset.univ.filter (fun l : Fin p => ¬ (0 ≤ e l)),
          loc₀₁ (a l) * ((uf ^ (e l) : L₀₁ˣ) : L₀₁)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin p => 0 ≤ e l) _).symm
    rw [hsplit_sum]
    congr 1
    · rw [map_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hge : 0 ≤ e l := (Finset.mem_filter.mp hl).2
      rw [map_mul, map_pow]
      congr 1
      have hzn : (e l).toNat = e l := Int.toNat_of_nonneg hge
      calc ((uf ^ (e l) : L₀₁ˣ) : L₀₁) = ((uf ^ ((e l).toNat : ℤ) : L₀₁ˣ) : L₀₁) := by rw [hzn]
        _ = ((uf ^ (e l).toNat : L₀₁ˣ) : L₀₁) := by rw [zpow_natCast]
        _ = loc₀₁ f ^ (e l).toNat := by simp [uf]
    · have hfilt : Finset.univ.filter (fun l : Fin p => ¬ (0 ≤ e l)) =
          Finset.univ.filter (fun l : Fin p => e l < 0) := by
        ext l; simp [not_le]
      rw [hfilt, map_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlt : e l < 0 := (Finset.mem_filter.mp hl).2
      rw [map_mul, map_pow, IsLocalization.Away.lift_eq (s 1) hu1_01 (a l), hα₁_inv]
      congr 1
      have hzn : -(((-e l).toNat : ℤ)) = e l := by
        have hpos : 0 ≤ -e l := le_of_lt (neg_pos.mpr hlt)
        rw [Int.toNat_of_nonneg hpos, neg_neg]
      calc ((uf ^ (e l) : L₀₁ˣ) : L₀₁) = ((uf ^ (-((-e l).toNat : ℤ)) : L₀₁ˣ) : L₀₁) := by rw [hzn]
        _ = (((uf⁻¹) ^ (-e l).toNat : L₀₁ˣ) : L₀₁) := by rw [zpow_neg, zpow_natCast, inv_pow]
        _ = IsLocalization.Away.invSelf (s 0 * s 1) ^ (-e l).toNat := by simp [uf]
  -- BV Lemma 5 (kernel): loc₀ r ∈ (DLi 0).grp (m + K) ∧ loc₁ r ∈ (DLi 1).grp (m + K) → r ∈ D.grp m
  have hkern : ∀ (m : ℕ) (r : R),
      loc₀ r ∈ (DLi 0).grp (m + K) → loc₁ r ∈ (DLi 1).grp (m + K) → r ∈ D.grp m := by
    intro m r hr0 hr1
    let r' : R := ((D.ϖ⁻¹ : Rˣ) : R) ^ (m + K) * r
    have hloc_r' : ∀ i : Fin 2,
        algebraMap R (Localization.Away (s i)) r' ∈
          Subring.closure (algebraMap R (Localization.Away (s i)) '' (D.R₀ : Set R) ∪
            Set.range (fun j : Fin 2 =>
              algebraMap R (Localization.Away (s i)) (s j) *
                IsLocalization.Away.invSelf (s i))) := by
      intro i
      have hmem_grp : algebraMap R (Localization.Away (s i)) r ∈ (DLi i).grp (m + K) := by
        fin_cases i; exact hr0; exact hr1
      rcases hmem_grp with ⟨y, hy, hy_eq⟩
      have hmem_R₀ : algebraMap R (Localization.Away (s i)) r' ∈ (DLi i).R₀ := by
        have heq : algebraMap R (Localization.Away (s i)) r' = y := by
          dsimp [r']
          rw [map_mul, map_pow, hy_eq]
          change algebraMap R (Localization.Away (s i)) ((D.ϖ⁻¹ : Rˣ) : R) ^ (m + K) *
            (algebraMap R (Localization.Away (s i)) (D.ϖ : R) ^ (m + K) * y) = y
          rw [← mul_assoc, ← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow, one_mul]
        rwa [heq]
      have hset : (fun t => algebraMap R (Localization.Away (s i)) t *
            IsLocalization.Away.invSelf (s i)) '' (T i) =
          Set.range (fun j : Fin 2 =>
            algebraMap R (Localization.Away (s i)) (s j) *
              IsLocalization.Away.invSelf (s i)) := by
        ext z
        constructor
        · rintro ⟨t, ht, rfl⟩
          have ht' : t = 1 ∨ t = f := by fin_cases i <;> exact ht
          rcases ht' with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · rintro ⟨j, rfl⟩
          refine ⟨s j, ?_, rfl⟩
          fin_cases i <;> fin_cases j <;> simp [T, s]
      change algebraMap R (Localization.Away (s i)) r' ∈ Subring.closure _ at hmem_R₀
      rwa [hset] at hmem_R₀
    have hgen : ∑ i : Fin 2, (![(1 : R), 0] i) * s i = 1 := by simp [s]
    have hpb : r' ∈ powerBoundedSet R := by
      rw [mem_powerBoundedSet_iff_of_basis D hbasR]
      exact alain_lemma D s ![1, 0] hgen hloc_r'
    have hKr' : (D.ϖ : R) ^ K * r' ∈ D.R₀ := hK r' hpb
    refine ⟨(D.ϖ : R) ^ K * r', hKr', ?_⟩
    dsimp [r']
    calc r = ((D.ϖ : R) * ((D.ϖ⁻¹ : Rˣ) : R)) ^ (m + K) * r := by
          rw [Units.mul_inv, one_pow, one_mul]
      _ = (D.ϖ : R) ^ m * ((D.ϖ : R) ^ K * (((D.ϖ⁻¹ : Rˣ) : R) ^ (m + K) * r)) := by
          rw [mul_pow, pow_add]; ring
  -- Construct Cauchy sequence rseq : ℕ → R approximating sec 0 and sec 1!
  have hstep : ∀ q : ℕ, ∃ r : R,
      sec 0 - ψi 0 r ∈ (DCi 0).grp (q + K) ∧ sec 1 - ψi 1 r ∈ (DCi 1).grp (q + K) := by
    intro q
    rcases TateCompletion.mkCompletion_surjective (DLi 0) (sec 0) with ⟨u₀, hu₀⟩
    rcases TateCompletion.exists_approx_of_mk (DLi 0) u₀ (q + K) with ⟨y₀, hy₀⟩
    rw [hu₀] at hy₀
    rcases IsLocalization.Away.surj (s 0) y₀ with ⟨d₀, x, hx⟩
    have hy₀_eq : y₀ = loc₀ x := by
      have h1 : (loc₀ (s 0)) ^ d₀ = 1 := by change loc₀ 1 ^ d₀ = 1; rw [map_one, one_pow]
      rwa [h1, mul_one] at hx
    rw [hy₀_eq] at hy₀
    rcases TateCompletion.mkCompletion_surjective (DLi 1) (sec 1) with ⟨u₁, hu₁⟩
    rcases TateCompletion.exists_approx_of_mk (DLi 1) u₁ (q + K) with ⟨y₁, hy₁⟩
    rw [hu₁] at hy₁
    have hdiff_C : ι₀₁ (loc₀₁ x - α₁ y₁) ∈ (DCij 0 1).grp (q + K) := by
      have heq : ι₀₁ (loc₀₁ x - α₁ y₁) =
          cR 0 1 (sec 1 - ι₁ y₁) - cL 0 1 (sec 0 - ι₀ (loc₀ x)) := by
        rw [map_sub, map_sub, map_sub]
        have hL : cL 0 1 (ι₀ (loc₀ x)) = ι₀₁ (loc₀₁ x) := by
          change ((cL 0 1).comp ι₀) (loc₀ x) = _
          rw [hcL_eq]
          change ι₀₁ (α₀ (loc₀ x)) = _
          rw [IsLocalization.Away.lift_eq (s 0) hu0_01 x]
        have hR : cR 0 1 (ι₁ y₁) = ι₀₁ (α₁ y₁) := RingHom.congr_fun hcR_eq y₁
        rw [hL, hR, hsec 0 1]
        ring
      rw [heq]
      exact ((DCij 0 1).grp (q + K)).sub_mem (hcR_grp _ _ hy₁) (hcL_grp _ _ hy₀)
    have hdiff_L : loc₀₁ x - α₁ y₁ ∈ (DLij 0 1).grp (q + K) :=
      (TateCompletion.toCompletion_mem_grp_iff (DLij 0 1) (q + K) _).mp hdiff_C
    rcases hdiff_L with ⟨z, hz, hz_eq⟩
    rcases hsplit z hz with ⟨u, v, hu, hv, rfl⟩
    let r : R := x - (D.ϖ : R) ^ (q + K) * u
    let w : L₁ := y₁ - ((DLi 1).ϖ : L₁) ^ (q + K) * v
    have hloc₁_r : loc₁ r = w := by
      apply hα₁_inj
      have h1 : α₁ (loc₁ r) = loc₀₁ r := IsLocalization.Away.lift_eq (s 1) hu1_01 r
      rw [h1]
      dsimp [r, w]
      rw [map_sub, map_mul, map_pow, map_sub, map_mul, map_pow]
      have hϖ1 : α₁ ((DLi 1).ϖ : L₁) = loc₀₁ (D.ϖ : R) :=
        IsLocalization.Away.lift_eq (s 1) hu1_01 (D.ϖ : R)
      rw [hϖ1]
      change loc₀₁ x - loc₀₁ (D.ϖ : R) ^ (q + K) * loc₀₁ u =
        α₁ y₁ - loc₀₁ (D.ϖ : R) ^ (q + K) * α₁ v
      have hz_eq' : loc₀₁ x - α₁ y₁ = loc₀₁ (D.ϖ : R) ^ (q + K) * (loc₀₁ u - α₁ v) := hz_eq
      linear_combination hz_eq'
    refine ⟨r, ?_, ?_⟩
    · have heq : sec 0 - ψi 0 r =
          (sec 0 - ι₀ (loc₀ x)) + ι₀ (((DLi 0).ϖ : L₀) ^ (q + K) * loc₀ u) := by
        change sec 0 - ι₀ (loc₀ (x - (D.ϖ : R) ^ (q + K) * u)) = _
        rw [map_sub, map_mul, map_pow, map_sub]
        change sec 0 - (ι₀ (loc₀ x) - ι₀ (((DLi 0).ϖ : L₀) ^ (q + K) * loc₀ u)) = _
        ring
      rw [heq]
      refine ((DCi 0).grp (q + K)).add_mem hy₀ ?_
      exact (TateCompletion.toCompletion_mem_grp_iff (DLi 0) (q + K) _).mpr ⟨loc₀ u, hu, rfl⟩
    · have heq : sec 1 - ψi 1 r = (sec 1 - ι₁ y₁) + ι₁ (((DLi 1).ϖ : L₁) ^ (q + K) * v) := by
        change sec 1 - ι₁ (loc₁ r) = _
        rw [hloc₁_r]
        dsimp [w]
        rw [map_sub]
        ring
      rw [heq]
      refine ((DCi 1).grp (q + K)).add_mem hy₁ ?_
      exact (TateCompletion.toCompletion_mem_grp_iff (DLi 1) (q + K) _).mpr ⟨v, hv, rfl⟩
  choose rseq hr0 hr1 using hstep
  have hcauchy : ∀ U ∈ nhds (0 : R), ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, rseq p - rseq q ∈ U := by
    intro U hU
    rcases hbasR.mem_iff.mp hU with ⟨N, _, hN⟩
    refine ⟨N, fun p hp q hq => hN ?_⟩
    refine hkern N (rseq p - rseq q) ?_ ?_
    · refine (TateCompletion.toCompletion_mem_grp_iff (DLi 0) (N + K) _).mp ?_
      have heq : ι₀ (loc₀ (rseq p - rseq q)) =
          (sec 0 - ψi 0 (rseq q)) - (sec 0 - ψi 0 (rseq p)) := by
        change ψi 0 (rseq p - rseq q) = _
        rw [map_sub]; ring
      rw [heq]
      exact ((DCi 0).grp (N + K)).sub_mem
        ((DCi 0).grp_antitone (Nat.add_le_add_right hq K) (hr0 q))
        ((DCi 0).grp_antitone (Nat.add_le_add_right hp K) (hr0 p))
    · refine (TateCompletion.toCompletion_mem_grp_iff (DLi 1) (N + K) _).mp ?_
      have heq : ι₁ (loc₁ (rseq p - rseq q)) =
          (sec 1 - ψi 1 (rseq q)) - (sec 1 - ψi 1 (rseq p)) := by
        change ψi 1 (rseq p - rseq q) = _
        rw [map_sub]; ring
      rw [heq]
      exact ((DCi 1).grp (N + K)).sub_mem
        ((DCi 1).grp_antitone (Nat.add_le_add_right hq K) (hr1 q))
        ((DCi 1).grp_antitone (Nat.add_le_add_right hp K) (hr1 p))
  rcases hR.2.2 rseq hcauchy with ⟨rlim, hrlim⟩
  refine ⟨rlim, fun i => ?_⟩
  have h_t2 : T2Space (Ci i) := (hlocCi i).1.2.1
  have hlim1 : Tendsto (fun q => ψi i (rseq q)) atTop (nhds (ψi i rlim)) :=
    ((hlocCi i).2.2.1.tendsto rlim).comp hrlim
  have hlim2 : Tendsto (fun q => ψi i (rseq q)) atTop (nhds (sec i)) := by
    rw [(DCi i).tendsto_iff]
    intro m
    refine ⟨m, fun q hq => ?_⟩
    have hmem : sec i - ψi i (rseq q) ∈ (DCi i).grp (q + K) := by
      fin_cases i; exact hr0 q; exact hr1 q
    have hneg : ψi i (rseq q) - sec i ∈ (DCi i).grp m := by
      have h1 := ((DCi i).grp (q + K)).neg_mem hmem
      have heq : -(sec i - ψi i (rseq q)) = ψi i (rseq q) - sec i := by ring
      rw [heq] at h1
      exact (DCi i).grp_antitone (le_trans hq (Nat.le_add_right q K)) h1
    exact hneg
  exact tendsto_nhds_unique hlim1 hlim2

end MO344770Proof


namespace MO344770Proof

open OMA.S_mo_344770 Filter Topology

/-! ### Section 5b (Part 2): Presheaf Reductions and `stably_uniform_implies_sheafy` -/

/-- Finite sets are closed under `setMul`. -/
lemma setMul_finite {R : Type u} [Mul R] {S T : Set R} (hS : S.Finite) (hT : T.Finite) :
    (setMul S T).Finite := by
  have heq : setMul S T = Set.image2 (· * ·) S T := by
    ext x
    simp only [setMul, Set.mem_image2, Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩,
      fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩⟩
  rw [heq]
  exact hS.image2 (· * ·) hT

/-- Pullback of `InRational` along `SpaPoint.comap`. -/
lemma inRational_comap_iff {A B : Type u} [CommRing A] [TopologicalSpace A]
    [CommRing B] [TopologicalSpace B] {Aplus : Subring A} {Bplus : Subring B}
    (φ : A →+* B) (hφ_cont : Continuous φ) (hφ_plus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (T : Set A) (s : A) (y : SpaPoint B Bplus) :
    InRational (φ '' T) (φ s) y ↔ InRational T s (SpaPoint.comap φ hφ_cont hφ_plus y) := by
  let _ := y.inst
  constructor
  · rintro ⟨hne, hle⟩
    exact ⟨hne, fun t ht => hle (φ t) ⟨t, ht, rfl⟩⟩
  · rintro ⟨hne, hle⟩
    exact ⟨hne, by rintro _ ⟨t, ht, rfl⟩; exact hle t ht⟩

/-- If `Ideal.span S = ⊤` and `Ideal.span T = ⊤`, then `Ideal.span (setMul S T) = ⊤`. -/
lemma span_setMul_eq_top {R : Type u} [CommRing R] {S T : Set R}
    (hS : Ideal.span S = ⊤) (hT : Ideal.span T = ⊤) :
    Ideal.span (setMul S T) = ⊤ := by
  have h1S : (1 : R) ∈ Ideal.span S := by rw [hS]; trivial
  have h1T : (1 : R) ∈ Ideal.span T := by rw [hT]; trivial
  rcases Submodule.mem_span_set.mp h1S with ⟨c, hc_supp, hc_sum⟩
  rcases Submodule.mem_span_set.mp h1T with ⟨d, hd_supp, hd_sum⟩
  have hsumS : ∑ a ∈ c.support, c a * a = 1 := by simpa [Finsupp.sum, smul_eq_mul] using hc_sum
  have hsumT : ∑ b ∈ d.support, d b * b = 1 := by simpa [Finsupp.sum, smul_eq_mul] using hd_sum
  have h1 : (1 : R) ∈ Ideal.span (setMul S T) := by
    have heq : (1 : R) = ∑ a ∈ c.support, ∑ b ∈ d.support, (c a * d b) * (a * b) := by
      calc (1 : R) = 1 * 1 := (one_mul 1).symm
        _ = (∑ a ∈ c.support, c a * a) * (∑ b ∈ d.support, d b * b) := by rw [hsumS, hsumT]
        _ = ∑ a ∈ c.support, ∑ b ∈ d.support, (c a * d b) * (a * b) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    rw [heq]
    refine Ideal.sum_mem _ fun a ha => Ideal.sum_mem _ fun b hb => ?_
    exact Ideal.mul_mem_left _ (c a * d b) (Ideal.subset_span ⟨a, hc_supp ha, b, hd_supp hb, rfl⟩)
  rw [eq_top_iff]
  intro r _
  simpa using Ideal.mul_mem_left _ r h1

/-- Exact intersection characterization for rational subsets using `insert`. -/
lemma inRational_setMul_insert_iff {R : Type u} [CommRing R] [TopologicalSpace R]
    {Rplus : Subring R} (T₁ T₂ : Set R) (s₁ s₂ : R) (x : SpaPoint R Rplus) :
    InRational (setMul (insert s₁ T₁) (insert s₂ T₂)) (s₁ * s₂) x ↔
      InRational T₁ s₁ x ∧ InRational T₂ s₂ x := by
  let _ := x.inst
  constructor
  · intro h
    exact ⟨(inRational_insert_self T₁ s₁ x).mp
        (inRational_setMul_left (Set.mem_insert s₂ T₂) x h),
      (inRational_insert_self T₂ s₂ x).mp
        (inRational_setMul_right (Set.mem_insert s₁ T₁) x h)⟩
  · intro ⟨h₁, h₂⟩
    have h₁' := (inRational_insert_self T₁ s₁ x).mpr h₁
    have h₂' := (inRational_insert_self T₂ s₂ x).mpr h₂
    refine ⟨by rw [map_mul]; exact mul_ne_zero h₁'.1 h₂'.1, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [map_mul, map_mul]
    have ha_le := h₁'.2 a ha
    have hb_le := h₂'.2 b hb
    gcongr

/-- If `U(T₁/s₁) ⊆ U(T₀/s₀)` in `Spa(A, Aplus)` and `(C, Cplus, χ)` is a rational localization
of `(T₁, s₁)` with restriction `μ : B →+* C` from a rational localization `(B, Bplus, φ)` of
`(T₀, s₀)`, then `(C, Cplus, μ)` is a rational localization of `(B, Bplus)` at
`(φ '' T₁, φ s₁)`. -/
lemma isRationalLoc_restrict_of_subset
    {A : Type u} [CommRing A] [TopologicalSpace A] {Aplus : Subring A}
    {T₀ T₁ : Set A} {s₀ s₁ : A}
    {B : Type u} [CommRing B] [TopologicalSpace B] {Bplus : Subring B} {φ : A →+* B}
    (hlocB : IsRationalLoc A Aplus T₀ s₀ B Bplus φ)
    {C : Type u} [CommRing C] [TopologicalSpace C] {Cplus : Subring C} {χ : A →+* C}
    (hlocC : IsRationalLoc A Aplus T₁ s₁ C Cplus χ)
    {μ : B →+* C} (hμ_cont : Continuous μ) (hμ_plus : ∀ b ∈ Bplus, μ b ∈ Cplus)
    (hμ_comp : μ.comp φ = χ) :
    IsRationalLoc B Bplus (φ '' T₁) (φ s₁) C Cplus μ := by
  rcases hlocC.2.2.2.2.1 with ⟨u, hu_eq, hu_T⟩
  have hunit : ∃ u' : Cˣ, (u' : C) = μ (φ s₁) ∧
      ∀ t ∈ φ '' T₁, μ t * ((u'⁻¹ : Cˣ) : C) ∈ Cplus := by
    refine ⟨u, ?_, ?_⟩
    · rw [hu_eq]; exact (RingHom.congr_fun hμ_comp s₁).symm
    · rintro _ ⟨t, ht, rfl⟩
      have heq : μ (φ t) = χ t := RingHom.congr_fun hμ_comp t
      rw [heq]
      exact hu_T t ht
  refine ⟨hlocC.1, hlocC.2.1, hμ_cont, hμ_plus, hunit, ?_⟩
  intro E _ _ Eplus ψ hE hEplus hψ_cont hψ_plus ⟨v, hv_eq, hv_T⟩
  have hv_T' : ∀ t ∈ T₁, (ψ.comp φ) t * ((v⁻¹ : Eˣ) : E) ∈ Eplus :=
    fun t ht => hv_T (φ t) ⟨t, ht, rfl⟩
  rcases hlocC.2.2.2.2.2 E Eplus (ψ.comp φ) hE hEplus (hψ_cont.comp hlocB.2.2.1)
    (fun a ha => hψ_plus _ (hlocB.2.2.2.1 a ha)) ⟨v, hv_eq, hv_T'⟩ with
    ⟨γ, ⟨hγ_cont, hγ_plus, hγ_comp⟩, hγ_uniq⟩
  have hγ_μ : γ.comp μ = ψ := by
    rcases hlocB.2.2.2.2.1 with ⟨u₀, hu₀_eq, hu₀_T⟩
    let v₀ : Eˣ := Units.map ψ.toMonoidHom u₀
    have hv₀_eq : (v₀ : E) = (ψ.comp φ) s₀ := by
      change ψ (u₀ : B) = ψ (φ s₀); rw [hu₀_eq]
    have hv₀_T : ∀ t ∈ T₀, (ψ.comp φ) t * ((v₀⁻¹ : Eˣ) : E) ∈ Eplus := by
      intro t ht
      have heq : (ψ.comp φ) t * ((v₀⁻¹ : Eˣ) : E) = ψ (φ t * ((u₀⁻¹ : Bˣ) : B)) := by
        rw [map_mul]; rfl
      rw [heq]; exact hψ_plus _ (hu₀_T t ht)
    rcases hlocB.2.2.2.2.2 E Eplus (ψ.comp φ) hE hEplus (hψ_cont.comp hlocB.2.2.1)
      (fun a ha => hψ_plus _ (hlocB.2.2.2.1 a ha)) ⟨v₀, hv₀_eq, hv₀_T⟩ with ⟨_, _, huniqB⟩
    have h1 := huniqB (γ.comp μ) ⟨hγ_cont.comp hμ_cont,
      fun b hb => hγ_plus _ (hμ_plus b hb),
      by rw [RingHom.comp_assoc, hμ_comp, hγ_comp]⟩
    have h2 := huniqB ψ ⟨hψ_cont, hψ_plus, rfl⟩
    exact h1.trans h2.symm
  refine ⟨γ, ⟨hγ_cont, hγ_plus, hγ_μ⟩, fun γ' ⟨hγ'_cont, hγ'_plus, hγ'_μ⟩ => ?_⟩
  exact hγ_uniq γ' ⟨hγ'_cont, hγ'_plus, by rw [← hμ_comp, ← RingHom.comp_assoc, hγ'_μ]⟩

/-- On a trivial (`Subsingleton`) ring, `SheafCond` holds automatically for every cover. -/
lemma sheafCond_subsingleton {R : Type u} [CommRing R] [TopologicalSpace R] (Rplus : Subring R)
    (hsub : Subsingleton R) {m : ℕ} (T : Fin m → Set R) (s : Fin m → R) :
    SheafCond R Rplus T s := by
  intro Bi _ _ _ φi _ _ _ _ _ _ _ _ _ _ _
  have h01 : (0 : R) = 1 := Subsingleton.elim 0 1
  refine ⟨fun r₁ r₂ _ => Subsingleton.elim r₁ r₂, fun sec _ => ⟨0, fun i => ?_⟩⟩
  have h01_i : (0 : Bi i) = 1 := by
    have := congrArg (φi i) h01
    simpa only [map_zero, map_one] using this
  have hzero : ∀ b : Bi i, b = 0 := fun b => by rw [← one_mul b, ← h01_i, zero_mul]
  rw [map_zero, hzero (sec i)]

/-- Refinement lemma for `SheafCond` on a stably uniform complete Tate Huber pair: if cover `V`
refines cover `U` and `SheafCond` holds for `V`, then `SheafCond` holds for `U`. -/
lemma sheafCond_refinement {R : Type u} [CommRing R] [TopologicalSpace R]
    (hR : IsCompleteTateRing R) (Rplus : Subring R) (hRplus : IsRingOfIntegralElements R Rplus)
    (hsu : IsStablyUniformPair R Rplus)
    {m : ℕ} (T : Fin m → Set R) (s : Fin m → R)
    (hT : ∀ i, (T i).Finite ∧ Ideal.span (T i) = ⊤)
    (hcovU : ∀ x : SpaPoint R Rplus, ∃ i, InRational (T i) (s i) x)
    {n : ℕ} (T' : Fin n → Set R) (s' : Fin n → R)
    (hT' : ∀ j, (T' j).Finite ∧ Ideal.span (T' j) = ⊤)
    (hcovV : ∀ x : SpaPoint R Rplus, ∃ j, InRational (T' j) (s' j) x)
    (k : Fin n → Fin m)
    (hrefine : ∀ (j : Fin n) (x : SpaPoint R Rplus),
      InRational (T' j) (s' j) x → InRational (T (k j)) (s (k j)) x)
    (hV : SheafCond R Rplus T' s') :
    SheafCond R Rplus T s := by
  classical
  have hunifR : IsUniform R := hsu {1} 1 (Set.finite_singleton 1)
    (Ideal.span_singleton_one) R Rplus (RingHom.id R) (isRationalLoc_self hR Rplus hRplus)
  intro Bi _ _ Biplus φi hlocBi Bij _ _ Bijplus φij hlocBij resL resR hresL hresR
  refine
    ⟨(universal_strict_and_injective hR Rplus hRplus hunifR T s hT hcovU Bi Biplus φi hlocBi).2,
    fun sec hsec => ?_⟩
  -- Build models Cj and Cjj' for the refining cover V
  have hCj_ex : ∀ j : Fin n, ∃ (C : Type u) (_ : CommRing C) (_ : TopologicalSpace C)
      (Cplus : Subring C) (ψ : R →+* C), IsRationalLoc R Rplus (T' j) (s' j) C Cplus ψ :=
    fun j => exists_isRationalLoc hR.1 Rplus hRplus (T' j) (s' j) (hT' j).1 (hT' j).2
  choose Cj _ _ Cjplus ψj hlocCj using hCj_ex
  have hCjj_ex : ∀ j₁ j₂ : Fin n, ∃ (C : Type u) (_ : CommRing C) (_ : TopologicalSpace C)
      (Cplus : Subring C) (ψ : R →+* C),
      IsRationalLoc R Rplus (setMul (insert (s' j₁) (T' j₁)) (insert (s' j₂) (T' j₂)))
        (s' j₁ * s' j₂) C Cplus ψ := fun j₁ j₂ =>
    exists_isRationalLoc hR.1 Rplus hRplus _ _
      (setMul_finite ((hT' j₁).1.insert _) ((hT' j₂).1.insert _))
      (span_setMul_eq_top
        (top_unique ((hT' j₁).2 ▸ Ideal.span_mono (Set.subset_insert _ _)))
        (top_unique ((hT' j₂).2 ▸ Ideal.span_mono (Set.subset_insert _ _))))
  choose Cjj _ _ Cjjplus ψjj hlocCjj using hCjj_ex
  have hcL_ex : ∀ j₁ j₂, ∃ c : Cj j₁ →+* Cjj j₁ j₂,
      Continuous c ∧ (∀ b ∈ Cjplus j₁, c b ∈ Cjjplus j₁ j₂) ∧ c.comp (ψj j₁) = ψjj j₁ j₂ :=
    fun j₁ j₂ => by
      rcases exists_unique_restriction_of_subset
        (fun x hx => ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).1)
        (hlocCj j₁) (hlocCjj j₁ j₂) with ⟨c, hc, _⟩
      exact ⟨c, hc⟩
  choose cL hcL using hcL_ex
  have hcR_ex : ∀ j₁ j₂, ∃ c : Cj j₂ →+* Cjj j₁ j₂,
      Continuous c ∧ (∀ b ∈ Cjplus j₂, c b ∈ Cjjplus j₁ j₂) ∧ c.comp (ψj j₂) = ψjj j₁ j₂ :=
    fun j₁ j₂ => by
      rcases exists_unique_restriction_of_subset
        (fun x hx => ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).2)
        (hlocCj j₂) (hlocCjj j₁ j₂) with ⟨c, hc, _⟩
      exact ⟨c, hc⟩
  choose cR hcR using hcR_ex
  have hρ_ex : ∀ j : Fin n, ∃ ρ : Bi (k j) →+* Cj j,
      Continuous ρ ∧ (∀ b ∈ Biplus (k j), ρ b ∈ Cjplus j) ∧ ρ.comp (φi (k j)) = ψj j :=
    fun j => by
      rcases exists_unique_restriction_of_subset (hrefine j) (hlocBi (k j)) (hlocCj j) with
        ⟨ρ, hρ, _⟩
      exact ⟨ρ, hρ⟩
  choose ρ hρ using hρ_ex
  -- Compatible section on V: t j := ρ j (sec (k j))
  have ht_compat : ∀ j₁ j₂, cL j₁ j₂ (ρ j₁ (sec (k j₁))) = cR j₁ j₂ (ρ j₂ (sec (k j₂))) := by
    intro j₁ j₂
    have hsub_ij : ∀ x : SpaPoint R Rplus,
        InRational (setMul (insert (s' j₁) (T' j₁)) (insert (s' j₂) (T' j₂))) (s' j₁ * s' j₂) x →
        InRational (setMul (insert (s (k j₁)) (T (k j₁))) (insert (s (k j₂)) (T (k j₂))))
          (s (k j₁) * s (k j₂)) x := by
      intro x hx
      rw [inRational_setMul_insert_iff] at hx ⊢
      exact ⟨hrefine j₁ x hx.1, hrefine j₂ x hx.2⟩
    rcases exists_unique_restriction_of_subset hsub_ij (hlocBij (k j₁) (k j₂)) (hlocCjj j₁ j₂) with
      ⟨γ, ⟨hγ_cont, hγ_plus, hγ_comp⟩, _⟩
    have hL_eq : (cL j₁ j₂).comp (ρ j₁) = γ.comp (resL (k j₁) (k j₂)) := by
      rcases exists_unique_restriction_of_subset
        (fun x hx => hrefine j₁ x ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).1)
        (hlocBi (k j₁)) (hlocCjj j₁ j₂) with ⟨_, _, huniq⟩
      have h1 := huniq ((cL j₁ j₂).comp (ρ j₁))
        ⟨(hcL j₁ j₂).1.comp (hρ j₁).1,
         fun b hb => (hcL j₁ j₂).2.1 _ ((hρ j₁).2.1 b hb),
         by rw [RingHom.comp_assoc, (hρ j₁).2.2, (hcL j₁ j₂).2.2]⟩
      have h2 := huniq (γ.comp (resL (k j₁) (k j₂)))
        ⟨hγ_cont.comp (hresL (k j₁) (k j₂)).1,
         fun b hb => hγ_plus _ ((hresL (k j₁) (k j₂)).2.1 b hb),
         by rw [RingHom.comp_assoc, (hresL (k j₁) (k j₂)).2.2, hγ_comp]⟩
      exact h1.trans h2.symm
    have hR_eq : (cR j₁ j₂).comp (ρ j₂) = γ.comp (resR (k j₁) (k j₂)) := by
      rcases exists_unique_restriction_of_subset
        (fun x hx => hrefine j₂ x ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).2)
        (hlocBi (k j₂)) (hlocCjj j₁ j₂) with ⟨_, _, huniq⟩
      have h1 := huniq ((cR j₁ j₂).comp (ρ j₂))
        ⟨(hcR j₁ j₂).1.comp (hρ j₂).1,
         fun b hb => (hcR j₁ j₂).2.1 _ ((hρ j₂).2.1 b hb),
         by rw [RingHom.comp_assoc, (hρ j₂).2.2, (hcR j₁ j₂).2.2]⟩
      have h2 := huniq (γ.comp (resR (k j₁) (k j₂)))
        ⟨hγ_cont.comp (hresR (k j₁) (k j₂)).1,
         fun b hb => hγ_plus _ ((hresR (k j₁) (k j₂)).2.1 b hb),
         by rw [RingHom.comp_assoc, (hresR (k j₁) (k j₂)).2.2, hγ_comp]⟩
      exact h1.trans h2.symm
    have h1 := RingHom.congr_fun hL_eq (sec (k j₁))
    have h2 := RingHom.congr_fun hR_eq (sec (k j₂))
    change cL j₁ j₂ (ρ j₁ (sec (k j₁))) = γ (resL (k j₁) (k j₂) (sec (k j₁))) at h1
    change cR j₁ j₂ (ρ j₂ (sec (k j₂))) = γ (resR (k j₁) (k j₂) (sec (k j₂))) at h2
    rw [h1, h2, hsec (k j₁) (k j₂)]
  rcases (hV Cj Cjplus ψj hlocCj Cjj Cjjplus ψjj hlocCjj cL cR hcL hcR).2
    (fun j => ρ j (sec (k j))) ht_compat with ⟨r, hr⟩
  refine ⟨r, fun i => ?_⟩
  -- Prove φi i r = sec i using injectivity on Bi i over the cover {U_i ∩ V_j}_{j : Fin n}
  have hunifBi : IsUniform (Bi i) :=
    hsu (T i) (s i) (hT i).1 (hT i).2 (Bi i) (Biplus i) (φi i) (hlocBi i)
  have hDij_ex : ∀ j : Fin n, ∃ (D : Type u) (_ : CommRing D) (_ : TopologicalSpace D)
      (Dplus : Subring D) (χ : R →+* D),
      IsRationalLoc R Rplus (setMul (insert (s i) (T i)) (insert (s' j) (T' j)))
        (s i * s' j) D Dplus χ := fun j =>
    exists_isRationalLoc hR.1 Rplus hRplus _ _
      (setMul_finite ((hT i).1.insert _) ((hT' j).1.insert _))
      (span_setMul_eq_top
        (top_unique ((hT i).2 ▸ Ideal.span_mono (Set.subset_insert _ _)))
        (top_unique ((hT' j).2 ▸ Ideal.span_mono (Set.subset_insert _ _))))
  choose Dij _ _ Dijplus χij hlocDij using hDij_ex
  have hμ_ex : ∀ j : Fin n, ∃ μ : Bi i →+* Dij j,
      Continuous μ ∧ (∀ b ∈ Biplus i, μ b ∈ Dijplus j) ∧ μ.comp (φi i) = χij j :=
    fun j => by
      rcases exists_unique_restriction_of_subset
        (fun x hx => ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).1)
        (hlocBi i) (hlocDij j) with ⟨μ, hμ, _⟩
      exact ⟨μ, hμ⟩
  choose μ hμ using hμ_ex
  have hlocDij_B : ∀ j : Fin n,
      IsRationalLoc (Bi i) (Biplus i) (φi i '' T' j) (φi i (s' j)) (Dij j) (Dijplus j) (μ j) := by
    intro j
    have hloc1 := isRationalLoc_restrict_of_subset (hlocBi i) (hlocDij j)
      (hμ j).1 (hμ j).2.1 (hμ j).2.2
    refine isRationalLoc_of_same_subset (fun y => ?_) hloc1
    let x := SpaPoint.comap (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1 y
    have hx_i : InRational (T i) (s i) x := by
      rcases (hlocBi i).2.2.2.2.1 with ⟨u, hu_eq, hu_T⟩
      let _ := y.inst
      have hne : y.val (φi i (s i)) ≠ 0 := by
        intro h0
        have hm : y.val (φi i (s i)) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i) = 1 := by
          rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
        rw [h0, zero_mul] at hm; exact zero_ne_one hm
      refine ⟨hne, fun t ht => ?_⟩
      have hle1 : y.val (φi i t * ((u⁻¹ : (Bi i)ˣ) : Bi i)) ≤ 1 := y.bounded _ (hu_T t ht)
      rw [map_mul] at hle1
      have hm : y.val (φi i (s i)) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i) = 1 := by
        rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
      calc y.val (φi i t)
          = y.val (φi i t) * (y.val (φi i (s i)) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i)) := by
            rw [hm, mul_one]
        _ = (y.val (φi i t) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i)) * y.val (φi i (s i)) := by
            rw [mul_comm (y.val (φi i (s i))), ← mul_assoc]
        _ ≤ 1 * y.val (φi i (s i)) := by gcongr
        _ = y.val (φi i (s i)) := one_mul _
    have hiff1 := inRational_comap_iff (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1
      (setMul (insert (s i) (T i)) (insert (s' j) (T' j))) (s i * s' j) y
    have hiff2 := inRational_comap_iff (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1 (T' j) (s' j) y
    rw [hiff1, hiff2, inRational_setMul_insert_iff]
    exact ⟨fun h => h.2, fun h => ⟨hx_i, h⟩⟩
  have hT'_B : ∀ j : Fin n, (φi i '' T' j).Finite ∧ Ideal.span (φi i '' T' j) = ⊤ := by
    intro j
    refine ⟨(hT' j).1.image _, ?_⟩
    rw [← Ideal.map_span, (hT' j).2, Ideal.map_top]
  have hcov_B : ∀ y : SpaPoint (Bi i) (Biplus i),
      ∃ j : Fin n, InRational (φi i '' T' j) (φi i (s' j)) y := by
    intro y
    rcases hcovV (SpaPoint.comap (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1 y) with ⟨j, hj⟩
    exact ⟨j, (inRational_comap_iff (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1 _ _ y).mpr hj⟩
  refine (universal_strict_and_injective (hlocBi i).1 (Biplus i) (hlocBi i).2.1 hunifBi
    (fun j => φi i '' T' j) (fun j => φi i (s' j)) hT'_B hcov_B Dij Dijplus μ hlocDij_B).2
    (φi i r) (sec i) fun j => ?_
  rcases exists_unique_restriction_of_subset
    (fun x hx => ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).2)
    (hlocCj j) (hlocDij j) with ⟨ν, ⟨hν_cont, hν_plus, hν_comp⟩, _⟩
  have hsub_ij : ∀ x : SpaPoint R Rplus,
      InRational (setMul (insert (s i) (T i)) (insert (s' j) (T' j))) (s i * s' j) x →
      InRational (setMul (insert (s i) (T i)) (insert (s (k j)) (T (k j)))) (s i * s (k j)) x := by
    intro x hx
    rw [inRational_setMul_insert_iff] at hx ⊢
    exact ⟨hx.1, hrefine j x hx.2⟩
  rcases exists_unique_restriction_of_subset hsub_ij (hlocBij i (k j)) (hlocDij j) with
    ⟨δ, ⟨hδ_cont, hδ_plus, hδ_comp⟩, _⟩
  have hμ_eq : μ j = δ.comp (resL i (k j)) := by
    rcases exists_unique_restriction_of_subset
      (fun x hx => ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).1)
      (hlocBi i) (hlocDij j) with ⟨_, _, huniq⟩
    have h1 := huniq (μ j) (hμ j)
    have h2 := huniq (δ.comp (resL i (k j)))
      ⟨hδ_cont.comp (hresL i (k j)).1,
       fun b hb => hδ_plus _ ((hresL i (k j)).2.1 b hb),
       by rw [RingHom.comp_assoc, (hresL i (k j)).2.2, hδ_comp]⟩
    exact h1.trans h2.symm
  have hνρ_eq : ν.comp (ρ j) = δ.comp (resR i (k j)) := by
    rcases exists_unique_restriction_of_subset
      (fun x hx => hrefine j x ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).2)
      (hlocBi (k j)) (hlocDij j) with ⟨_, _, huniq⟩
    have h1 := huniq (ν.comp (ρ j))
      ⟨hν_cont.comp (hρ j).1,
       fun b hb => hν_plus _ ((hρ j).2.1 b hb),
       by rw [RingHom.comp_assoc, (hρ j).2.2, hν_comp]⟩
    have h2 := huniq (δ.comp (resR i (k j)))
      ⟨hδ_cont.comp (hresR i (k j)).1,
       fun b hb => hδ_plus _ ((hresR i (k j)).2.1 b hb),
       by rw [RingHom.comp_assoc, (hresR i (k j)).2.2, hδ_comp]⟩
    exact h1.trans h2.symm
  have h1 : μ j (φi i r) = χij j r := RingHom.congr_fun (hμ j).2.2 r
  have h2 : ν (ψj j r) = χij j r := RingHom.congr_fun hν_comp r
  have h3 := RingHom.congr_fun hνρ_eq (sec (k j))
  have h4 := RingHom.congr_fun hμ_eq (sec i)
  change ν (ρ j (sec (k j))) = δ (resR i (k j) (sec (k j))) at h3
  change μ j (sec i) = δ (resL i (k j) (sec i)) at h4
  rw [h1, ← h2, hr j, h3, ← hsec i (k j), ← h4]

/-- Product-cover lemma for `SheafCond`: if cover `U` satisfies `SheafCond` on `(R, Rplus)` and
cover `V` satisfies `SheafCond` after restriction to every piece `U_i`, then the product cover
`{U_i ∩ V_j}` (indexed via `finProdFinEquiv`) satisfies `SheafCond` on `(R, Rplus)`. -/
lemma sheafCond_product {R : Type u} [CommRing R] [TopologicalSpace R]
    (hR : IsCompleteTateRing R) (Rplus : Subring R) (hRplus : IsRingOfIntegralElements R Rplus)
    (hsu : IsStablyUniformPair R Rplus)
    {m : ℕ} (T : Fin m → Set R) (s : Fin m → R)
    (hT : ∀ i, (T i).Finite ∧ Ideal.span (T i) = ⊤)
    (hcovU : ∀ x : SpaPoint R Rplus, ∃ i, InRational (T i) (s i) x)
    (hU : SheafCond R Rplus T s)
    {n : ℕ} (T' : Fin n → Set R) (s' : Fin n → R)
    (hT' : ∀ j, (T' j).Finite ∧ Ideal.span (T' j) = ⊤)
    (hcovV : ∀ x : SpaPoint R Rplus, ∃ j, InRational (T' j) (s' j) x)
    (hV_on_U : ∀ (i : Fin m) (B : Type u) [CommRing B] [TopologicalSpace B]
      (Bplus : Subring B) (φ : R →+* B),
      IsRationalLoc R Rplus (T i) (s i) B Bplus φ →
      SheafCond B Bplus (fun j => φ '' T' j) (fun j => φ (s' j))) :
    let eqv := finProdFinEquiv (m := m) (n := n)
    SheafCond R Rplus
      (fun p => setMul (insert (s (eqv.symm p).1) (T (eqv.symm p).1))
                       (insert (s' (eqv.symm p).2) (T' (eqv.symm p).2)))
      (fun p => s (eqv.symm p).1 * s' (eqv.symm p).2) := by
  classical
  let eqv := finProdFinEquiv (m := m) (n := n)
  let Tp : Fin (m * n) → Set R := fun p =>
    setMul (insert (s (eqv.symm p).1) (T (eqv.symm p).1))
           (insert (s' (eqv.symm p).2) (T' (eqv.symm p).2))
  let sp : Fin (m * n) → R := fun p => s (eqv.symm p).1 * s' (eqv.symm p).2
  have hTp : ∀ p, (Tp p).Finite ∧ Ideal.span (Tp p) = ⊤ := fun p =>
    ⟨setMul_finite ((hT _).1.insert _) ((hT' _).1.insert _),
     span_setMul_eq_top
       (top_unique ((hT _).2 ▸ Ideal.span_mono (Set.subset_insert _ _)))
       (top_unique ((hT' _).2 ▸ Ideal.span_mono (Set.subset_insert _ _)))⟩
  have hcovP : ∀ x : SpaPoint R Rplus, ∃ p, InRational (Tp p) (sp p) x := by
    intro x
    rcases hcovU x with ⟨i, hi⟩
    rcases hcovV x with ⟨j, hj⟩
    refine ⟨eqv (i, j), ?_⟩
    dsimp [Tp, sp]
    rw [Equiv.symm_apply_apply, inRational_setMul_insert_iff]
    exact ⟨hi, hj⟩
  have hunifR : IsUniform R := hsu {1} 1 (Set.finite_singleton 1)
    Ideal.span_singleton_one R Rplus (RingHom.id R) (isRationalLoc_self hR Rplus hRplus)
  dsimp only
  intro Cp _ _ Cpplus ψp hlocCp Cpp _ _ Cppplus ψpp hlocCpp resL resR hresL hresR
  refine
    ⟨(universal_strict_and_injective hR Rplus hRplus hunifR Tp sp hTp hcovP Cp Cpplus ψp hlocCp).2,
    fun sec hsec => ?_⟩
  -- Build models Bi and Bij for U
  have hBi_ex : ∀ i : Fin m, ∃ (B : Type u) (_ : CommRing B) (_ : TopologicalSpace B)
      (Bplus : Subring B) (φ : R →+* B), IsRationalLoc R Rplus (T i) (s i) B Bplus φ :=
    fun i => exists_isRationalLoc hR.1 Rplus hRplus (T i) (s i) (hT i).1 (hT i).2
  choose Bi _ _ Biplus φi hlocBi using hBi_ex
  have hBij_ex : ∀ i₁ i₂ : Fin m, ∃ (B : Type u) (_ : CommRing B) (_ : TopologicalSpace B)
      (Bplus : Subring B) (φ : R →+* B),
      IsRationalLoc R Rplus (setMul (insert (s i₁) (T i₁)) (insert (s i₂) (T i₂)))
        (s i₁ * s i₂) B Bplus φ := fun i₁ i₂ =>
    exists_isRationalLoc hR.1 Rplus hRplus _ _
      (setMul_finite ((hT i₁).1.insert _) ((hT i₂).1.insert _))
      (span_setMul_eq_top
        (top_unique ((hT i₁).2 ▸ Ideal.span_mono (Set.subset_insert _ _)))
        (top_unique ((hT i₂).2 ▸ Ideal.span_mono (Set.subset_insert _ _))))
  choose Bij _ _ Bijplus φij hlocBij using hBij_ex
  have hbL_ex : ∀ i₁ i₂, ∃ c : Bi i₁ →+* Bij i₁ i₂,
      Continuous c ∧ (∀ b ∈ Biplus i₁, c b ∈ Bijplus i₁ i₂) ∧ c.comp (φi i₁) = φij i₁ i₂ :=
    fun i₁ i₂ => by
      rcases exists_unique_restriction_of_subset
        (fun x hx => ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).1)
        (hlocBi i₁) (hlocBij i₁ i₂) with ⟨c, hc, _⟩
      exact ⟨c, hc⟩
  choose bL hbL using hbL_ex
  have hbR_ex : ∀ i₁ i₂, ∃ c : Bi i₂ →+* Bij i₁ i₂,
      Continuous c ∧ (∀ b ∈ Biplus i₂, c b ∈ Bijplus i₁ i₂) ∧ c.comp (φi i₂) = φij i₁ i₂ :=
    fun i₁ i₂ => by
      rcases exists_unique_restriction_of_subset
        (fun x hx => ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).2)
        (hlocBi i₂) (hlocBij i₁ i₂) with ⟨c, hc, _⟩
      exact ⟨c, hc⟩
  choose bR hbR using hbR_ex
  -- Restriction maps μ i j : Bi i →+* Cp (eqv (i, j))
  have hμ_ex : ∀ (i : Fin m) (j : Fin n), ∃ μ : Bi i →+* Cp (eqv (i, j)),
      Continuous μ ∧ (∀ b ∈ Biplus i, μ b ∈ Cpplus (eqv (i, j))) ∧
        μ.comp (φi i) = ψp (eqv (i, j)) := fun i j => by
    have hsub : ∀ x : SpaPoint R Rplus,
        InRational (Tp (eqv (i, j))) (sp (eqv (i, j))) x → InRational (T i) (s i) x := by
      intro x hx
      dsimp [Tp, sp] at hx
      rw [Equiv.symm_apply_apply, inRational_setMul_insert_iff] at hx
      exact hx.1
    rcases exists_unique_restriction_of_subset hsub (hlocBi i) (hlocCp (eqv (i, j))) with
      ⟨μ, hμ, _⟩
    exact ⟨μ, hμ⟩
  choose μ hμ using hμ_ex
  -- For each i : Fin m, glue sec (eqv (i, j)) over j : Fin n to obtain s_i ∈ Bi i!
  have hglue_i : ∀ i : Fin m, ∃ si : Bi i, ∀ j : Fin n, μ i j si = sec (eqv (i, j)) := by
    intro i
    have hloc_ij : ∀ j : Fin n,
        IsRationalLoc (Bi i) (Biplus i) (φi i '' T' j) (φi i (s' j))
          (Cp (eqv (i, j))) (Cpplus (eqv (i, j))) (μ i j) := by
      intro j
      have hloc1 := isRationalLoc_restrict_of_subset (hlocBi i) (hlocCp (eqv (i, j)))
        (hμ i j).1 (hμ i j).2.1 (hμ i j).2.2
      refine isRationalLoc_of_same_subset (fun y => ?_) hloc1
      let x := SpaPoint.comap (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1 y
      have hx_i : InRational (T i) (s i) x := by
        rcases (hlocBi i).2.2.2.2.1 with ⟨u, hu_eq, hu_T⟩
        let _ := y.inst
        have hne : y.val (φi i (s i)) ≠ 0 := by
          intro h0
          have hm : y.val (φi i (s i)) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i) = 1 := by
            rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
          rw [h0, zero_mul] at hm; exact zero_ne_one hm
        refine ⟨hne, fun t ht => ?_⟩
        have hle1 : y.val (φi i t * ((u⁻¹ : (Bi i)ˣ) : Bi i)) ≤ 1 := y.bounded _ (hu_T t ht)
        rw [map_mul] at hle1
        have hm : y.val (φi i (s i)) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i) = 1 := by
          rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
        calc y.val (φi i t)
            = y.val (φi i t) * (y.val (φi i (s i)) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i)) := by
              rw [hm, mul_one]
          _ = (y.val (φi i t) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i)) * y.val (φi i (s i)) := by
              rw [mul_comm (y.val (φi i (s i))), ← mul_assoc]
          _ ≤ 1 * y.val (φi i (s i)) := by gcongr
          _ = y.val (φi i (s i)) := one_mul _
      have h1 := inRational_comap_iff (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1
        (Tp (eqv (i, j))) (sp (eqv (i, j))) y
      have h2 := inRational_comap_iff (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1 (T' j) (s' j) y
      rw [h1, h2]
      dsimp [Tp, sp]
      rw [Equiv.symm_apply_apply, inRational_setMul_insert_iff]
      exact ⟨fun h => h.2, fun h => ⟨hx_i, h⟩⟩
    have hloc_ijj : ∀ j₁ j₂ : Fin n,
        IsRationalLoc (Bi i) (Biplus i)
          (setMul (insert (φi i (s' j₁)) (φi i '' T' j₁))
                  (insert (φi i (s' j₂)) (φi i '' T' j₂)))
          (φi i (s' j₁) * φi i (s' j₂))
          (Cpp (eqv (i, j₁)) (eqv (i, j₂))) (Cppplus (eqv (i, j₁)) (eqv (i, j₂)))
          ((resL (eqv (i, j₁)) (eqv (i, j₂))).comp (μ i j₁)) := by
      intro j₁ j₂
      have hloc1 := isRationalLoc_restrict_of_subset (hlocBi i)
        (hlocCpp (eqv (i, j₁)) (eqv (i, j₂)))
        ((hresL _ _).1.comp (hμ i j₁).1)
        (fun b hb => (hresL _ _).2.1 _ ((hμ i j₁).2.1 b hb))
        (by rw [RingHom.comp_assoc, (hμ i j₁).2.2, (hresL _ _).2.2])
      refine isRationalLoc_of_same_subset (fun y => ?_) hloc1
      let x := SpaPoint.comap (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1 y
      have hx_i : InRational (T i) (s i) x := by
        rcases (hlocBi i).2.2.2.2.1 with ⟨u, hu_eq, hu_T⟩
        let _ := y.inst
        have hne : y.val (φi i (s i)) ≠ 0 := by
          intro h0
          have hm : y.val (φi i (s i)) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i) = 1 := by
            rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
          rw [h0, zero_mul] at hm; exact zero_ne_one hm
        refine ⟨hne, fun t ht => ?_⟩
        have hle1 : y.val (φi i t * ((u⁻¹ : (Bi i)ˣ) : Bi i)) ≤ 1 := y.bounded _ (hu_T t ht)
        rw [map_mul] at hle1
        have hm : y.val (φi i (s i)) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i) = 1 := by
          rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
        calc y.val (φi i t)
            = y.val (φi i t) * (y.val (φi i (s i)) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i)) := by
              rw [hm, mul_one]
          _ = (y.val (φi i t) * y.val ((u⁻¹ : (Bi i)ˣ) : Bi i)) * y.val (φi i (s i)) := by
              rw [mul_comm (y.val (φi i (s i))), ← mul_assoc]
          _ ≤ 1 * y.val (φi i (s i)) := by gcongr
          _ = y.val (φi i (s i)) := one_mul _
      rw [inRational_setMul_insert_iff]
      have h1 : InRational (φi i '' setMul (insert (sp (eqv (i, j₁))) (Tp (eqv (i, j₁))))
            (insert (sp (eqv (i, j₂))) (Tp (eqv (i, j₂)))))
          (φi i (sp (eqv (i, j₁)) * sp (eqv (i, j₂)))) y ↔
          InRational (Tp (eqv (i, j₁))) (sp (eqv (i, j₁))) x ∧
            InRational (Tp (eqv (i, j₂))) (sp (eqv (i, j₂))) x := by
        rw [inRational_comap_iff (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1,
          inRational_setMul_insert_iff]
      have h2a := inRational_comap_iff (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1
        (T' j₁) (s' j₁) y
      have h2b := inRational_comap_iff (φi i) (hlocBi i).2.2.1 (hlocBi i).2.2.2.1
        (T' j₂) (s' j₂) y
      rw [h1, h2a, h2b]
      dsimp [Tp, sp]
      simp only [Equiv.symm_apply_apply, inRational_setMul_insert_iff]
      exact ⟨fun ⟨hL, hR⟩ => ⟨hL.2, hR.2⟩, fun ⟨h1, h2⟩ => ⟨⟨hx_i, h1⟩, ⟨hx_i, h2⟩⟩⟩
    have hcomm_R : ∀ j₁ j₂,
        (resR (eqv (i, j₁)) (eqv (i, j₂))).comp (μ i j₂) =
          (resL (eqv (i, j₁)) (eqv (i, j₂))).comp (μ i j₁) := by
      intro j₁ j₂
      have hsub : ∀ x : SpaPoint R Rplus,
          InRational (setMul (insert (sp (eqv (i, j₁))) (Tp (eqv (i, j₁))))
            (insert (sp (eqv (i, j₂))) (Tp (eqv (i, j₂)))))
            (sp (eqv (i, j₁)) * sp (eqv (i, j₂))) x → InRational (T i) (s i) x := by
        intro x hx
        have h1 := ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).1
        dsimp [Tp, sp] at h1
        rw [Equiv.symm_apply_apply, inRational_setMul_insert_iff] at h1
        exact h1.1
      rcases exists_unique_restriction_of_subset hsub (hlocBi i)
        (hlocCpp (eqv (i, j₁)) (eqv (i, j₂))) with ⟨_, _, huniq⟩
      have ha := huniq ((resR (eqv (i, j₁)) (eqv (i, j₂))).comp (μ i j₂))
        ⟨(hresR _ _).1.comp (hμ i j₂).1,
         fun b hb => (hresR _ _).2.1 _ ((hμ i j₂).2.1 b hb),
         by rw [RingHom.comp_assoc, (hμ i j₂).2.2, (hresR _ _).2.2]⟩
      have hb := huniq ((resL (eqv (i, j₁)) (eqv (i, j₂))).comp (μ i j₁))
        ⟨(hresL _ _).1.comp (hμ i j₁).1,
         fun b hb => (hresL _ _).2.1 _ ((hμ i j₁).2.1 b hb),
         by rw [RingHom.comp_assoc, (hμ i j₁).2.2, (hresL _ _).2.2]⟩
      exact ha.trans hb.symm
    exact (hV_on_U i (Bi i) (Biplus i) (φi i) (hlocBi i)
      (fun j => Cp (eqv (i, j))) (fun j => Cpplus (eqv (i, j))) (fun j => μ i j) hloc_ij
      (fun j₁ j₂ => Cpp (eqv (i, j₁)) (eqv (i, j₂)))
      (fun j₁ j₂ => Cppplus (eqv (i, j₁)) (eqv (i, j₂)))
      (fun j₁ j₂ => (resL (eqv (i, j₁)) (eqv (i, j₂))).comp (μ i j₁)) hloc_ijj
      (fun j₁ j₂ => resL (eqv (i, j₁)) (eqv (i, j₂)))
      (fun j₁ j₂ => resR (eqv (i, j₁)) (eqv (i, j₂)))
      (fun j₁ j₂ => ⟨(hresL _ _).1, (hresL _ _).2.1, rfl⟩)
      (fun j₁ j₂ => ⟨(hresR _ _).1, (hresR _ _).2.1, hcomm_R j₁ j₂⟩)).2
      (fun j => sec (eqv (i, j))) (fun j₁ j₂ => hsec (eqv (i, j₁)) (eqv (i, j₂)))
  choose si hsi using hglue_i
  -- Check bL i₁ i₂ (si i₁) = bR i₁ i₂ (si i₂) using injectivity on Bij i₁ i₂ over V!
  have hsi_compat : ∀ i₁ i₂ : Fin m, bL i₁ i₂ (si i₁) = bR i₁ i₂ (si i₂) := by
    intro i₁ i₂
    have hunifBij : IsUniform (Bij i₁ i₂) :=
      hsu _ _ (setMul_finite ((hT i₁).1.insert _) ((hT i₂).1.insert _))
        (span_setMul_eq_top
          (top_unique ((hT i₁).2 ▸ Ideal.span_mono (Set.subset_insert _ _)))
          (top_unique ((hT i₂).2 ▸ Ideal.span_mono (Set.subset_insert _ _))))
        (Bij i₁ i₂) (Bijplus i₁ i₂) (φij i₁ i₂) (hlocBij i₁ i₂)
    have hη_ex : ∀ j : Fin n, ∃ η : Bij i₁ i₂ →+* Cpp (eqv (i₁, j)) (eqv (i₂, j)),
        Continuous η ∧ (∀ b ∈ Bijplus i₁ i₂, η b ∈ Cppplus (eqv (i₁, j)) (eqv (i₂, j))) ∧
          η.comp (φij i₁ i₂) = ψpp (eqv (i₁, j)) (eqv (i₂, j)) := fun j => by
      have hsub : ∀ x : SpaPoint R Rplus,
          InRational (setMul (insert (sp (eqv (i₁, j))) (Tp (eqv (i₁, j))))
            (insert (sp (eqv (i₂, j))) (Tp (eqv (i₂, j)))))
            (sp (eqv (i₁, j)) * sp (eqv (i₂, j))) x →
          InRational (setMul (insert (s i₁) (T i₁)) (insert (s i₂) (T i₂))) (s i₁ * s i₂) x := by
        intro x hx
        rw [inRational_setMul_insert_iff] at hx ⊢
        dsimp [Tp, sp] at hx
        simp only [Equiv.symm_apply_apply, inRational_setMul_insert_iff] at hx
        exact ⟨hx.1.1, hx.2.1⟩
      rcases exists_unique_restriction_of_subset hsub (hlocBij i₁ i₂)
        (hlocCpp (eqv (i₁, j)) (eqv (i₂, j))) with ⟨η, hη, _⟩
      exact ⟨η, hη⟩
    choose η hη using hη_ex
    have hloc_η : ∀ j : Fin n,
        IsRationalLoc (Bij i₁ i₂) (Bijplus i₁ i₂) (φij i₁ i₂ '' T' j) (φij i₁ i₂ (s' j))
          (Cpp (eqv (i₁, j)) (eqv (i₂, j))) (Cppplus (eqv (i₁, j)) (eqv (i₂, j))) (η j) := by
      intro j
      have hloc1 := isRationalLoc_restrict_of_subset (hlocBij i₁ i₂)
        (hlocCpp (eqv (i₁, j)) (eqv (i₂, j))) (hη j).1 (hη j).2.1 (hη j).2.2
      refine isRationalLoc_of_same_subset (fun y => ?_) hloc1
      let x := SpaPoint.comap (φij i₁ i₂) (hlocBij i₁ i₂).2.2.1 (hlocBij i₁ i₂).2.2.2.1 y
      have hx_ij : InRational (T i₁) (s i₁) x ∧ InRational (T i₂) (s i₂) x := by
        rw [← inRational_setMul_insert_iff]
        rcases (hlocBij i₁ i₂).2.2.2.2.1 with ⟨u, hu_eq, hu_T⟩
        let _ := y.inst
        have hne : y.val (φij i₁ i₂ (s i₁ * s i₂)) ≠ 0 := by
          intro h0
          have hm :
              y.val (φij i₁ i₂ (s i₁ * s i₂)) * y.val ((u⁻¹ : (Bij i₁ i₂)ˣ) : Bij i₁ i₂) = 1 := by
            rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
          rw [h0, zero_mul] at hm; exact zero_ne_one hm
        refine ⟨hne, fun t ht => ?_⟩
        have hle1 : y.val (φij i₁ i₂ t * ((u⁻¹ : (Bij i₁ i₂)ˣ) : Bij i₁ i₂)) ≤ 1 :=
          y.bounded _ (hu_T t ht)
        rw [map_mul] at hle1
        have hm :
            y.val (φij i₁ i₂ (s i₁ * s i₂)) * y.val ((u⁻¹ : (Bij i₁ i₂)ˣ) : Bij i₁ i₂) = 1 := by
          rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
        calc y.val (φij i₁ i₂ t)
            = y.val (φij i₁ i₂ t) *
                (y.val (φij i₁ i₂ (s i₁ * s i₂)) * y.val ((u⁻¹ : (Bij i₁ i₂)ˣ) : Bij i₁ i₂)) := by
              rw [hm, mul_one]
          _ = (y.val (φij i₁ i₂ t) * y.val ((u⁻¹ : (Bij i₁ i₂)ˣ) : Bij i₁ i₂)) *
                y.val (φij i₁ i₂ (s i₁ * s i₂)) := by
              rw [mul_comm (y.val (φij i₁ i₂ (s i₁ * s i₂))), ← mul_assoc]
          _ ≤ 1 * y.val (φij i₁ i₂ (s i₁ * s i₂)) := by gcongr
          _ = y.val (φij i₁ i₂ (s i₁ * s i₂)) := one_mul _
      have h1 := inRational_comap_iff (φij i₁ i₂) (hlocBij i₁ i₂).2.2.1 (hlocBij i₁ i₂).2.2.2.1
        (setMul (insert (sp (eqv (i₁, j))) (Tp (eqv (i₁, j))))
          (insert (sp (eqv (i₂, j))) (Tp (eqv (i₂, j)))))
        (sp (eqv (i₁, j)) * sp (eqv (i₂, j))) y
      have h2 := inRational_comap_iff (φij i₁ i₂) (hlocBij i₁ i₂).2.2.1 (hlocBij i₁ i₂).2.2.2.1
        (T' j) (s' j) y
      rw [h1, h2, inRational_setMul_insert_iff]
      dsimp [Tp, sp]
      simp only [Equiv.symm_apply_apply, inRational_setMul_insert_iff]
      exact ⟨fun h => h.1.2, fun h => ⟨⟨hx_ij.1, h⟩, ⟨hx_ij.2, h⟩⟩⟩
    have hT'_Bij : ∀ j : Fin n,
        (φij i₁ i₂ '' T' j).Finite ∧ Ideal.span (φij i₁ i₂ '' T' j) = ⊤ := fun j =>
      ⟨(hT' j).1.image _, by rw [← Ideal.map_span, (hT' j).2, Ideal.map_top]⟩
    have hcov_Bij : ∀ y : SpaPoint (Bij i₁ i₂) (Bijplus i₁ i₂),
        ∃ j : Fin n, InRational (φij i₁ i₂ '' T' j) (φij i₁ i₂ (s' j)) y := by
      intro y
      rcases hcovV (SpaPoint.comap (φij i₁ i₂) (hlocBij i₁ i₂).2.2.1 (hlocBij i₁ i₂).2.2.2.1 y) with
        ⟨j, hj⟩
      exact ⟨j, (inRational_comap_iff (φij i₁ i₂) (hlocBij i₁ i₂).2.2.1 (hlocBij i₁ i₂).2.2.2.1
        _ _ y).mpr hj⟩
    refine (universal_strict_and_injective (hlocBij i₁ i₂).1 (Bijplus i₁ i₂) (hlocBij i₁ i₂).2.1
      hunifBij (fun j => φij i₁ i₂ '' T' j) (fun j => φij i₁ i₂ (s' j)) hT'_Bij hcov_Bij
      (fun j => Cpp (eqv (i₁, j)) (eqv (i₂, j))) (fun j => Cppplus (eqv (i₁, j)) (eqv (i₂, j)))
      η hloc_η).2 (bL i₁ i₂ (si i₁)) (bR i₁ i₂ (si i₂)) fun j => ?_
    have hL_eq : (η j).comp (bL i₁ i₂) = (resL (eqv (i₁, j)) (eqv (i₂, j))).comp (μ i₁ j) := by
      have hsub : ∀ x : SpaPoint R Rplus,
          InRational (setMul (insert (sp (eqv (i₁, j))) (Tp (eqv (i₁, j))))
            (insert (sp (eqv (i₂, j))) (Tp (eqv (i₂, j)))))
            (sp (eqv (i₁, j)) * sp (eqv (i₂, j))) x → InRational (T i₁) (s i₁) x := by
        intro x hx
        have h1 := ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).1
        dsimp [Tp, sp] at h1
        rw [Equiv.symm_apply_apply, inRational_setMul_insert_iff] at h1
        exact h1.1
      rcases exists_unique_restriction_of_subset hsub (hlocBi i₁)
        (hlocCpp (eqv (i₁, j)) (eqv (i₂, j))) with ⟨_, _, huniq⟩
      have ha := huniq ((η j).comp (bL i₁ i₂))
        ⟨(hη j).1.comp (hbL i₁ i₂).1,
         fun b hb => (hη j).2.1 _ ((hbL i₁ i₂).2.1 b hb),
         by rw [RingHom.comp_assoc, (hbL i₁ i₂).2.2, (hη j).2.2]⟩
      have hb := huniq ((resL (eqv (i₁, j)) (eqv (i₂, j))).comp (μ i₁ j))
        ⟨(hresL _ _).1.comp (hμ i₁ j).1,
         fun b hb => (hresL _ _).2.1 _ ((hμ i₁ j).2.1 b hb),
         by rw [RingHom.comp_assoc, (hμ i₁ j).2.2, (hresL _ _).2.2]⟩
      exact ha.trans hb.symm
    have hR_eq : (η j).comp (bR i₁ i₂) = (resR (eqv (i₁, j)) (eqv (i₂, j))).comp (μ i₂ j) := by
      have hsub : ∀ x : SpaPoint R Rplus,
          InRational (setMul (insert (sp (eqv (i₁, j))) (Tp (eqv (i₁, j))))
            (insert (sp (eqv (i₂, j))) (Tp (eqv (i₂, j)))))
            (sp (eqv (i₁, j)) * sp (eqv (i₂, j))) x → InRational (T i₂) (s i₂) x := by
        intro x hx
        have h1 := ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).2
        dsimp [Tp, sp] at h1
        rw [Equiv.symm_apply_apply, inRational_setMul_insert_iff] at h1
        exact h1.1
      rcases exists_unique_restriction_of_subset hsub (hlocBi i₂)
        (hlocCpp (eqv (i₁, j)) (eqv (i₂, j))) with ⟨_, _, huniq⟩
      have ha := huniq ((η j).comp (bR i₁ i₂))
        ⟨(hη j).1.comp (hbR i₁ i₂).1,
         fun b hb => (hη j).2.1 _ ((hbR i₁ i₂).2.1 b hb),
         by rw [RingHom.comp_assoc, (hbR i₁ i₂).2.2, (hη j).2.2]⟩
      have hb := huniq ((resR (eqv (i₁, j)) (eqv (i₂, j))).comp (μ i₂ j))
        ⟨(hresR _ _).1.comp (hμ i₂ j).1,
         fun b hb => (hresR _ _).2.1 _ ((hμ i₂ j).2.1 b hb),
         by rw [RingHom.comp_assoc, (hμ i₂ j).2.2, (hresR _ _).2.2]⟩
      exact ha.trans hb.symm
    have h1 := RingHom.congr_fun hL_eq (si i₁)
    have h2 := RingHom.congr_fun hR_eq (si i₂)
    change η j (bL i₁ i₂ (si i₁)) = resL (eqv (i₁, j)) (eqv (i₂, j)) (μ i₁ j (si i₁)) at h1
    change η j (bR i₁ i₂ (si i₂)) = resR (eqv (i₁, j)) (eqv (i₂, j)) (μ i₂ j (si i₂)) at h2
    rw [h1, h2, hsi i₁ j, hsi i₂ j, hsec (eqv (i₁, j)) (eqv (i₂, j))]
  rcases (hU Bi Biplus φi hlocBi Bij Bijplus φij hlocBij bL bR hbL hbR).2 si hsi_compat with
    ⟨r, hr⟩
  refine ⟨r, fun p => ?_⟩
  rcases eqv.surjective p with ⟨⟨i, j⟩, rfl⟩
  have h1 : ψp (eqv (i, j)) r = μ i j (φi i r) := (RingHom.congr_fun (hμ i j).2.2 r).symm
  rw [h1, hr i, hsi i j]

/-- Recursive construction of the `2^k`-piece Laurent cover generated by `f : Fin k → R`. -/
def laurentCover {R : Type u} [CommRing R] :
    (k : ℕ) → (Fin k → R) → (Fin (2 ^ k) → Set R) × (Fin (2 ^ k) → R)
  | 0, _ => (fun _ => {1}, fun _ => 1)
  | k + 1, f =>
    let prev := laurentCover k (fun i => f i.castSucc)
    let eqv := finProdFinEquiv (m := 2 ^ k) (n := 2)
    let T2 : Fin 2 → Set R := ![({1, f (Fin.last k)} : Set R), {1, f (Fin.last k)}]
    let s2 : Fin 2 → R := ![(1 : R), f (Fin.last k)]
    (fun p => setMul (insert (prev.2 (eqv.symm p).1) (prev.1 (eqv.symm p).1))
                     (insert (s2 (eqv.symm p).2) (T2 (eqv.symm p).2)),
     fun p => prev.2 (eqv.symm p).1 * s2 (eqv.symm p).2)

/-- Sign bit vector indexing the pieces of `laurentCover k f`. -/
def laurentBits : (k : ℕ) → Fin (2 ^ k) → Fin k → Bool
  | 0, _ => Fin.elim0
  | k + 1, p =>
    let eqv := finProdFinEquiv (m := 2 ^ k) (n := 2)
    Fin.snoc (laurentBits k (eqv.symm p).1) ((eqv.symm p).2 == 1)

lemma laurentCover_prop {R : Type u} [CommRing R] (k : ℕ) (f : Fin k → R) :
    ∀ p : Fin (2 ^ k), ((laurentCover k f).1 p).Finite ∧
      Ideal.span ((laurentCover k f).1 p) = ⊤ := by
  induction k with
  | zero =>
    intro p
    exact ⟨Set.finite_singleton 1, Ideal.span_singleton_one⟩
  | succ k ih =>
    intro p
    let prev := laurentCover k (fun i => f i.castSucc)
    let eqv := finProdFinEquiv (m := 2 ^ k) (n := 2)
    let T2 : Fin 2 → Set R := ![({1, f (Fin.last k)} : Set R), {1, f (Fin.last k)}]
    let s2 : Fin 2 → R := ![(1 : R), f (Fin.last k)]
    have hprev := ih (fun i => f i.castSucc) (eqv.symm p).1
    have hT2 : ∀ i : Fin 2, (T2 i).Finite ∧ Ideal.span (T2 i) = ⊤ := fun i => by
      refine ⟨by fin_cases i <;> simp [T2], eq_top_iff.mpr fun r _ => ?_⟩
      have h1 : (1 : R) ∈ T2 i := by fin_cases i <;> simp [T2]
      simpa using Ideal.mul_mem_left _ r (Ideal.subset_span h1)
    exact ⟨setMul_finite (hprev.1.insert _) ((hT2 _).1.insert _),
      span_setMul_eq_top
        (top_unique (hprev.2 ▸ Ideal.span_mono (Set.subset_insert _ _)))
        (top_unique ((hT2 _).2 ▸ Ideal.span_mono (Set.subset_insert _ _)))⟩

lemma inRational_laurentCover_iff {R : Type u} [CommRing R] [TopologicalSpace R]
    {Rplus : Subring R} (k : ℕ) (f : Fin k → R) (p : Fin (2 ^ k)) (x : SpaPoint R Rplus) :
    InRational ((laurentCover k f).1 p) ((laurentCover k f).2 p) x ↔
      ∀ i : Fin k, let _ := x.inst
        if laurentBits k p i then 1 ≤ x.val (f i) else x.val (f i) ≤ 1 := by
  induction k with
  | zero =>
    let _ := x.inst
    constructor
    · intro _ i; exact i.elim0
    · intro _
      refine ⟨by simp [laurentCover], ?_⟩
      rintro t rfl
      exact le_rfl
  | succ k ih =>
    let _ := x.inst
    let eqv := finProdFinEquiv (m := 2 ^ k) (n := 2)
    have hstep : InRational ((laurentCover (k + 1) f).1 p) ((laurentCover (k + 1) f).2 p) x ↔
        InRational ((laurentCover k (fun i => f i.castSucc)).1 (eqv.symm p).1)
          ((laurentCover k (fun i => f i.castSucc)).2 (eqv.symm p).1) x ∧
        InRational (![({1, f (Fin.last k)} : Set R), {1, f (Fin.last k)}] (eqv.symm p).2)
          (![(1 : R), f (Fin.last k)] (eqv.symm p).2) x := by
      exact inRational_setMul_insert_iff _ _ _ _ x
    rw [hstep, ih (fun i => f i.castSucc) (eqv.symm p).1]
    have hlast : InRational (![({1, f (Fin.last k)} : Set R), {1, f (Fin.last k)}] (eqv.symm p).2)
        (![(1 : R), f (Fin.last k)] (eqv.symm p).2) x ↔
        if ((eqv.symm p).2 == 1) then 1 ≤ x.val (f (Fin.last k))
        else x.val (f (Fin.last k)) ≤ 1 := by
      have h01 : (eqv.symm p).2 = 0 ∨ (eqv.symm p).2 = 1 := by
        generalize (eqv.symm p).2 = j
        fin_cases j <;> simp
      rcases h01 with h0 | h1
      · rw [h0]
        simp only [Matrix.cons_val_zero, beq_iff_eq, zero_ne_one, ↓reduceIte, InRational,
          map_one, ne_eq, one_ne_zero, not_false_eq_true, true_and]
        constructor
        · intro h; exact h (f (Fin.last k)) (Or.inr rfl)
        · rintro h t (rfl | rfl)
          · rw [map_one]
          · exact h
      · rw [h1]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, beq_self_eq_true, ↓reduceIte,
          InRational]
        constructor
        · intro ⟨_, h⟩
          have := h 1 (Or.inl rfl); rwa [map_one] at this
        · intro h
          refine ⟨fun h0 => by
            rw [h0] at h
            exact not_le_of_gt (lt_of_le_of_ne zero_le zero_ne_one) h, ?_⟩
          rintro t (rfl | rfl)
          · rwa [map_one]
          · exact le_rfl
    rw [hlast]
    constructor
    · intro ⟨hprev, hl⟩ i
      refine Fin.lastCases ?_ ?_ i
      · simpa [laurentBits, eqv] using hl
      · intro j; simp [laurentBits, eqv, hprev j]
    · intro hall
      refine ⟨fun j => ?_, ?_⟩
      · have := hall j.castSucc; simpa [laurentBits, eqv] using this
      · have := hall (Fin.last k); simpa [laurentBits, eqv] using this

lemma laurentCover_covers {R : Type u} [CommRing R] [TopologicalSpace R] {Rplus : Subring R}
    (k : ℕ) (f : Fin k → R) (x : SpaPoint R Rplus) :
    ∃ p : Fin (2 ^ k), InRational ((laurentCover k f).1 p) ((laurentCover k f).2 p) x := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [inRational_laurentCover_iff]
    intro i; exact i.elim0
  | succ k ih =>
    let _ := x.inst
    rcases ih (fun i => f i.castSucc) with ⟨p₀, hp₀⟩
    let eqv := finProdFinEquiv (m := 2 ^ k) (n := 2)
    by_cases hle : x.val (f (Fin.last k)) ≤ 1
    · let p : Fin (2 ^ (k + 1)) := eqv (p₀, 0)
      refine ⟨p, (inRational_laurentCover_iff (k + 1) f p x).mpr fun i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · simp [laurentBits, eqv, p, hle]
      · intro j
        have := (inRational_laurentCover_iff k (fun i => f i.castSucc) p₀ x).mp hp₀ j
        simpa [laurentBits, eqv, p] using this
    · push Not at hle
      let p : Fin (2 ^ (k + 1)) := eqv (p₀, 1)
      refine ⟨p, (inRational_laurentCover_iff (k + 1) f p x).mpr fun i => ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · simp [laurentBits, eqv, p, le_of_lt hle]
      · intro j
        have := (inRational_laurentCover_iff k (fun i => f i.castSucc) p₀ x).mp hp₀ j
        simpa [laurentBits, eqv, p] using this

/-- Every finite Laurent cover of a stably uniform complete Tate Huber pair satisfies
`SheafCond`. -/
lemma laurent_cover_sheaf {R : Type u} [CommRing R] [TopologicalSpace R]
    (hR : IsCompleteTateRing R) (Rplus : Subring R) (hRplus : IsRingOfIntegralElements R Rplus)
    (hsu : IsStablyUniformPair R Rplus) (k : ℕ) (f : Fin k → R) :
    SheafCond R Rplus (laurentCover k f).1 (laurentCover k f).2 := by
  induction k generalizing R with
  | zero =>
    intro Bi _ _ Biplus φi hlocBi _ _ _ _ _ _ _ _ _ _
    have hloc0 := isRationalLoc_self hR Rplus hRplus
    rcases isRationalLoc_equiv hloc0 (hlocBi 0) with ⟨e, _, _, _, _, he_comp, _⟩
    have hφ0 : φi 0 = e.toRingHom := by
      rw [← he_comp, RingHom.comp_id]
    refine ⟨fun r₁ r₂ h => e.injective (by simpa [hφ0] using h 0),
      fun sec _ => ⟨e.symm (sec 0), fun i => ?_⟩⟩
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
    subst hi
    rw [hφ0]; exact e.apply_symm_apply (sec 0)
  | succ k ih =>
    let f₀ : Fin k → R := fun i => f i.castSucc
    let g : R := f (Fin.last k)
    let T2 : Fin 2 → Set R := ![({1, g} : Set R), {1, g}]
    let s2 : Fin 2 → R := ![(1 : R), g]
    have hT2 : ∀ i : Fin 2, (T2 i).Finite ∧ Ideal.span (T2 i) = ⊤ := fun i => by
      refine ⟨by fin_cases i <;> simp [T2], eq_top_iff.mpr fun r _ => ?_⟩
      have h1 : (1 : R) ∈ T2 i := by fin_cases i <;> simp [T2]
      simpa using Ideal.mul_mem_left _ r (Ideal.subset_span h1)
    have hcov2 : ∀ x : SpaPoint R Rplus, ∃ i : Fin 2, InRational (T2 i) (s2 i) x := by
      intro x
      let _ := x.inst
      by_cases hle : x.val g ≤ 1
      · exact ⟨0, by simp [s2], by rintro t (rfl | rfl) <;> simp [s2, hle]⟩
      · push Not at hle
        refine ⟨1, fun h0 => ?_, ?_⟩
        · dsimp [s2] at h0; rw [h0] at hle; exact not_lt_of_ge zero_le hle
        · rintro t (rfl | rfl)
          · exact le_of_lt (by simpa [s2] using hle)
          · exact le_rfl
    have hprod := sheafCond_product hR Rplus hRplus hsu
      (laurentCover k f₀).1 (laurentCover k f₀).2
      (laurentCover_prop k f₀) (laurentCover_covers k f₀) (ih hR Rplus hRplus hsu f₀)
      T2 s2 hT2 hcov2 ?_
    · exact hprod
    · intro p B _ _ Bplus φ hlocB
      have hunifB : IsUniform B :=
        hsu _ _ (laurentCover_prop k f₀ p).1 (laurentCover_prop k f₀ p).2 B Bplus φ hlocB
      have hT_eq : (fun j : Fin 2 => φ '' T2 j) = ![({1, φ g} : Set B), {1, φ g}] := by
        ext j b; fin_cases j <;> simp [T2, eq_comm]
      have hs_eq : (fun j : Fin 2 => φ (s2 j)) = ![(1 : B), φ g] := by
        ext j; fin_cases j <;> simp [s2]
      rw [hT_eq, hs_eq]
      exact simple_laurent_sheaf hlocB.1 Bplus hlocB.2.1 hunifB (φ g)

/-- Every finite nonempty total relation has an element reachable from all others in its
reflexive-transitive closure (used to refine unit-generated standard rational covers by a
Laurent cover). -/
lemma total_rel_has_sink {α : Type*} [DecidableEq α] (rel : α → α → Prop)
    (htot : ∀ a b, rel a b ∨ rel b a) (S : Finset α) (hne : S.Nonempty) :
    ∃ a₀ ∈ S, ∀ b ∈ S, Relation.ReflTransGen rel b a₀ := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ N ih =>
    rcases hne with ⟨a, ha⟩
    by_cases hall : ∀ b ∈ S, Relation.ReflTransGen rel b a
    · exact ⟨a, ha, hall⟩
    · push Not at hall
      let S' : Finset α := S.filter (fun b => ¬ Relation.ReflTransGen rel b a)
      have hS'_ne : S'.Nonempty := by
        rcases hall with ⟨b, hbS, hnb⟩
        exact ⟨b, Finset.mem_filter.mpr ⟨hbS, hnb⟩⟩
      have hS'_sub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ S, fun heq => ?_⟩
        have ha' : a ∈ S' := heq ▸ ha
        exact (Finset.mem_filter.mp ha').2 Relation.ReflTransGen.refl
      have hlt : S'.card < N := hcard ▸ Finset.card_lt_card hS'_sub
      rcases ih S'.card hlt S' hS'_ne rfl with ⟨a₀, ha₀', ha₀_sink⟩
      have ha₀S : a₀ ∈ S := (Finset.mem_filter.mp ha₀').1
      have ha_to_a₀ : rel a a₀ := by
        rcases htot a a₀ with h | h
        · exact h
        · exact ((Finset.mem_filter.mp ha₀').2 (Relation.ReflTransGen.single h)).elim
      refine ⟨a₀, ha₀S, fun b hbS => ?_⟩
      by_cases hba : Relation.ReflTransGen rel b a
      · exact hba.tail ha_to_a₀
      · exact ha₀_sink b (Finset.mem_filter.mpr ⟨hbS, hba⟩)

/-- Every standard rational cover generated by units satisfies `SheafCond`. -/
lemma unit_standard_cover_sheaf {R : Type u} [CommRing R] [TopologicalSpace R]
    (hR : IsCompleteTateRing R) (Rplus : Subring R) (hRplus : IsRingOfIntegralElements R Rplus)
    (hsu : IsStablyUniformPair R Rplus)
    {n : ℕ} (t : Fin n → R) (hunit : ∀ i : Fin n, IsUnit (t i))
    (hspan : Ideal.span (Set.range t) = ⊤) :
    SheafCond R Rplus (fun _ : Fin n => Set.range t) t := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have hrange : Set.range t = ∅ := Set.range_eq_empty_iff.mpr inferInstance
    rw [hrange, Ideal.span_empty] at hspan
    have h10 : (1 : R) = 0 := Ideal.mem_bot.mp (by rw [hspan]; trivial)
    have hsub : Subsingleton R := ⟨fun a b => by
      rw [← one_mul a, ← one_mul b, h10, zero_mul, zero_mul]⟩
    exact sheafCond_subsingleton Rplus hsub _ _
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hu_ex : ∀ i : Fin n, ∃ u : Rˣ, (u : R) = t i := fun i => hunit i
  choose u hu using hu_ex
  let eqv := finProdFinEquiv (m := n) (n := n)
  let f : Fin (n * n) → R := fun p =>
    let pair := eqv.symm p
    if pair.1 < pair.2 then t pair.1 * ((u pair.2)⁻¹ : Rˣ) else 1
  have hL := laurent_cover_sheaf hR Rplus hRplus hsu (n * n) f
  -- For every piece q of laurentCover (n * n) f, pick a sink k q : Fin n via total_rel_has_sink!
  have hsink_ex : ∀ q : Fin (2 ^ (n * n)), ∃ i₀ : Fin n,
      ∀ x : SpaPoint R Rplus,
        InRational ((laurentCover (n * n) f).1 q) ((laurentCover (n * n) f).2 q) x →
        InRational (Set.range t) (t i₀) x := by
    intro q
    let rel : Fin n → Fin n → Prop := fun i j =>
      if i < j then laurentBits (n * n) q (eqv (i, j)) = false
      else if j < i then laurentBits (n * n) q (eqv (j, i)) = true
      else True
    have htot : ∀ i j : Fin n, rel i j ∨ rel j i := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hnji : ¬ (j < i) := not_lt_of_gt hij
        dsimp [rel]
        rw [if_pos hij, if_neg hnji, if_pos hij]
        cases laurentBits (n * n) q (eqv (i, j)) <;> simp
      · left; simp [rel]
      · have hnij : ¬ (i < j) := not_lt_of_gt hji
        dsimp [rel]
        rw [if_neg hnij, if_pos hji, if_pos hji]
        cases laurentBits (n * n) q (eqv (j, i)) <;> simp
    rcases total_rel_has_sink rel htot Finset.univ ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩ with
      ⟨i₀, _, hi₀⟩
    refine ⟨i₀, fun x hx => ?_⟩
    let _ := x.inst
    have hbits := (inRational_laurentCover_iff (n * n) f q x).mp hx
    have hrel_le : ∀ a b : Fin n, rel a b → x.val (t a) ≤ x.val (t b) := by
      intro a b hab
      have hmul_u : ∀ c : Fin n, x.val (t c) * x.val (((u c)⁻¹ : Rˣ) : R) = 1 := by
        intro c; rw [← map_mul, ← hu c, Units.mul_inv, map_one]
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · dsimp [rel] at hab
        rw [if_pos hlt] at hab
        have hb := hbits (eqv (a, b))
        rw [hab] at hb
        simp only [Bool.false_eq_true, ↓reduceIte, f, Equiv.symm_apply_apply, hlt, map_mul] at hb
        calc x.val (t a) = x.val (t a) * (x.val (((u b)⁻¹ : Rˣ) : R) * x.val (t b)) := by
              rw [mul_comm (x.val (((u b)⁻¹ : Rˣ) : R)), hmul_u b, mul_one]
          _ = (x.val (t a) * x.val (((u b)⁻¹ : Rˣ) : R)) * x.val (t b) := by rw [← mul_assoc]
          _ ≤ 1 * x.val (t b) := by gcongr
          _ = x.val (t b) := one_mul _
      · exact le_rfl
      · dsimp [rel] at hab
        rw [if_neg (not_lt_of_gt hgt), if_pos hgt] at hab
        have hb := hbits (eqv (b, a))
        rw [hab] at hb
        simp only [↓reduceIte, f, Equiv.symm_apply_apply, hgt, map_mul] at hb
        calc x.val (t a) = 1 * x.val (t a) := (one_mul _).symm
          _ ≤ (x.val (t b) * x.val (((u a)⁻¹ : Rˣ) : R)) * x.val (t a) := by gcongr
          _ = x.val (t b) * (x.val (t a) * x.val (((u a)⁻¹ : Rˣ) : R)) := by
              rw [mul_assoc, mul_comm (x.val (((u a)⁻¹ : Rˣ) : R))]
          _ = x.val (t b) := by rw [hmul_u a, mul_one]
    have hreach_le : ∀ a b : Fin n, Relation.ReflTransGen rel a b → x.val (t a) ≤ x.val (t b) := by
      intro a b hr
      induction hr with
      | refl => exact le_rfl
      | tail _ hstep ih => exact ih.trans (hrel_le _ _ hstep)
    have hne : x.val (t i₀) ≠ 0 := by
      intro h0
      have hm : x.val (t i₀) * x.val (((u i₀)⁻¹ : Rˣ) : R) = 1 := by
        rw [← map_mul, ← hu i₀, Units.mul_inv, map_one]
      rw [h0, zero_mul] at hm; exact zero_ne_one hm
    refine ⟨hne, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hreach_le j i₀ (hi₀ j (Finset.mem_univ j))
  choose k hk using hsink_ex
  have hcov_t : ∀ x : SpaPoint R Rplus, ∃ i : Fin n, InRational (Set.range t) (t i) x := by
    intro x
    rcases laurentCover_covers (n * n) f x with ⟨q, hq⟩
    exact ⟨k q, hk q x hq⟩
  exact sheafCond_refinement hR Rplus hRplus hsu
    (fun _ => Set.range t) t (fun _ => ⟨Set.finite_range t, hspan⟩) hcov_t
    (laurentCover (n * n) f).1 (laurentCover (n * n) f).2
    (laurentCover_prop (n * n) f) (laurentCover_covers (n * n) f)
    k hk hL

/-- Every standard rational cover of a stably uniform complete Tate Huber pair satisfies
`SheafCond`. -/
lemma standard_cover_sheaf {R : Type u} [CommRing R] [TopologicalSpace R]
    (hR : IsCompleteTateRing R) (Rplus : Subring R) (hRplus : IsRingOfIntegralElements R Rplus)
    (hsu : IsStablyUniformPair R Rplus)
    {n : ℕ} (t a : Fin n → R) (hgen : ∑ i : Fin n, a i * t i = 1) :
    SheafCond R Rplus (fun _ : Fin n => Set.range t) t := by
  classical
  have hspan : Ideal.span (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have h1 : (1 : R) ∈ Ideal.span (Set.range t) := by
      rw [← hgen]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ (a i) (Ideal.subset_span ⟨i, rfl⟩)
    simpa using Ideal.mul_mem_left _ r h1
  rcases exists_tateData_le_Aplus hR.1 Rplus hRplus with ⟨D, hDR₀_le, hbasR⟩
  have hMa : ∀ i : Fin n, ∃ m : ℕ, (D.ϖ : R) ^ m * a i ∈ D.R₀ := fun i => D.inv_gen (a i)
  choose mf hmf using hMa
  let M : ℕ := Finset.univ.sup mf
  have ha_mem : ∀ i : Fin n, (D.ϖ : R) ^ M * a i ∈ D.R₀ := by
    intro i
    have hle : mf i ≤ M := Finset.le_sup (Finset.mem_univ i)
    have heq : (D.ϖ : R) ^ M * a i = (D.ϖ : R) ^ (M - mf i) * ((D.ϖ : R) ^ mf i * a i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [heq]
    exact D.R₀.mul_mem (D.R₀.pow_mem D.ϖ_mem _) (hmf i)
  have hmax_val : ∀ x : SpaPoint R Rplus,
      ∃ i : Fin n, let _ := x.inst; x.val ((D.ϖ : R) ^ M) ≤ x.val (t i) := by
    intro x
    let _ := x.inst
    by_contra hall
    push Not at hall
    have hsum_eq : (D.ϖ : R) ^ M = ∑ i : Fin n, ((D.ϖ : R) ^ M * a i) * t i := by
      calc (D.ϖ : R) ^ M = (D.ϖ : R) ^ M * 1 := (mul_one _).symm
        _ = (D.ϖ : R) ^ M * ∑ i : Fin n, a i * t i := by rw [hgen]
        _ = ∑ i : Fin n, ((D.ϖ : R) ^ M * a i) * t i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    have hlt_all : ∀ i : Fin n, x.val (((D.ϖ : R) ^ M * a i) * t i) < x.val ((D.ϖ : R) ^ M) := by
      intro i
      rw [map_mul]
      have h1 : x.val ((D.ϖ : R) ^ M * a i) ≤ 1 := x.bounded _ (hDR₀_le (ha_mem i))
      calc x.val ((D.ϖ : R) ^ M * a i) * x.val (t i)
          ≤ 1 * x.val (t i) := by gcongr
        _ = x.val (t i) := one_mul _
        _ < x.val ((D.ϖ : R) ^ M) := lt_of_not_ge (hall i)
    have hval_lt : ∀ (S : Finset (Fin n)),
        (∀ i ∈ S, x.val (((D.ϖ : R) ^ M * a i) * t i) < x.val ((D.ϖ : R) ^ M)) →
        x.val (∑ i ∈ S, ((D.ϖ : R) ^ M * a i) * t i) < x.val ((D.ϖ : R) ^ M) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sum_empty, map_zero]
        have hne : x.val ((D.ϖ : R) ^ M) ≠ 0 := by
          rw [map_pow]; exact pow_ne_zero M (spaPoint_val_varpi D hbasR x).1
        exact lt_of_le_of_ne zero_le hne.symm
      | @insert b S hb ih =>
        intro hS
        rw [Finset.sum_insert hb]
        exact lt_of_le_of_lt (x.val.map_add _ _)
          (max_lt (hS b (Finset.mem_insert_self b S))
            (ih fun i hi => hS i (Finset.mem_insert_of_mem hi)))
    have hcontr := hval_lt Finset.univ (fun i _ => hlt_all i)
    rw [← hsum_eq] at hcontr
    exact lt_irrefl _ hcontr
  have hcov_t : ∀ x : SpaPoint R Rplus, ∃ i : Fin n, InRational (Set.range t) (t i) x := by
    intro x
    let _ := x.inst
    rcases hmax_val x with ⟨i₁, hi₁⟩
    rcases Finset.exists_max_image Finset.univ (fun i : Fin n => x.val (t i))
      ⟨i₁, Finset.mem_univ i₁⟩ with ⟨i₀, _, hi₀_max⟩
    have hne : x.val (t i₀) ≠ 0 := by
      intro h0
      have hϖ0 : x.val ((D.ϖ : R) ^ M) = 0 :=
        le_antisymm (hi₁.trans ((hi₀_max i₁ (Finset.mem_univ i₁)).trans (le_of_eq h0))) zero_le
      rw [map_pow] at hϖ0
      exact pow_ne_zero M (spaPoint_val_varpi D hbasR x).1 hϖ0
    refine ⟨i₀, hne, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hi₀_max j (Finset.mem_univ j)
  let g : Fin n → R := fun i => ((D.ϖ⁻¹ : Rˣ) : R) ^ (M + 1) * t i
  have hL := laurent_cover_sheaf hR Rplus hRplus hsu n g
  -- Show the standard cover restricted to each Laurent piece q satisfies SheafCond!
  have hprod := sheafCond_product hR Rplus hRplus hsu
    (laurentCover n g).1 (laurentCover n g).2 (laurentCover_prop n g) (laurentCover_covers n g) hL
    (fun _ : Fin n => Set.range t) t (fun _ => ⟨Set.finite_range t, hspan⟩) hcov_t ?_
  · let eqv := finProdFinEquiv (m := 2 ^ n) (n := n)
    refine sheafCond_refinement hR Rplus hRplus hsu
      (fun _ => Set.range t) t (fun _ => ⟨Set.finite_range t, hspan⟩) hcov_t
      (fun p => setMul (insert ((laurentCover n g).2 (eqv.symm p).1)
                               ((laurentCover n g).1 (eqv.symm p).1))
                       (insert (t (eqv.symm p).2) (Set.range t)))
      (fun p => (laurentCover n g).2 (eqv.symm p).1 * t (eqv.symm p).2)
      (fun p => ⟨setMul_finite ((laurentCover_prop n g _).1.insert _)
                  ((Set.finite_range t).insert _),
        span_setMul_eq_top
          (top_unique ((laurentCover_prop n g _).2 ▸ Ideal.span_mono (Set.subset_insert _ _)))
          (top_unique (hspan ▸ Ideal.span_mono (Set.subset_insert _ _)))⟩)
      (fun x => by
        rcases laurentCover_covers n g x with ⟨q, hq⟩
        rcases hcov_t x with ⟨i, hi⟩
        refine ⟨eqv (q, i), ?_⟩
        rw [Equiv.symm_apply_apply, inRational_setMul_insert_iff]
        exact ⟨hq, hi⟩)
      (fun p => (eqv.symm p).2)
      (fun p x hx => ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).2)
      hprod
  · intro q B _ _ Bplus φ hlocB
    have hsuB : IsStablyUniformPair B Bplus :=
      isStablyUniformPair_of_isRationalLoc hR.1 Rplus hRplus hsu
        (laurentCover_prop n g q).1 (laurentCover_prop n g q).2 hlocB
    have hpull_q : ∀ y : SpaPoint B Bplus,
        InRational ((laurentCover n g).1 q) ((laurentCover n g).2 q)
          (SpaPoint.comap φ hlocB.2.2.1 hlocB.2.2.2.1 y) := by
      intro y
      rcases hlocB.2.2.2.2.1 with ⟨u, hu_eq, hu_T⟩
      let _ := y.inst
      have hne : y.val (φ ((laurentCover n g).2 q)) ≠ 0 := by
        intro h0
        have hm : y.val (φ ((laurentCover n g).2 q)) * y.val ((u⁻¹ : Bˣ) : B) = 1 := by
          rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
        rw [h0, zero_mul] at hm; exact zero_ne_one hm
      refine ⟨hne, fun r hr => ?_⟩
      have hle1 : y.val (φ r * ((u⁻¹ : Bˣ) : B)) ≤ 1 := y.bounded _ (hu_T r hr)
      rw [map_mul] at hle1
      have hm : y.val (φ ((laurentCover n g).2 q)) * y.val ((u⁻¹ : Bˣ) : B) = 1 := by
        rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
      calc y.val (φ r)
          = y.val (φ r) * (y.val (φ ((laurentCover n g).2 q)) * y.val ((u⁻¹ : Bˣ) : B)) := by
            rw [hm, mul_one]
        _ = (y.val (φ r) * y.val ((u⁻¹ : Bˣ) : B)) * y.val (φ ((laurentCover n g).2 q)) := by
            rw [mul_comm (y.val (φ ((laurentCover n g).2 q))), ← mul_assoc]
        _ ≤ 1 * y.val (φ ((laurentCover n g).2 q)) := by gcongr
        _ = y.val (φ ((laurentCover n g).2 q)) := one_mul _
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => laurentBits n q i = true)
    by_cases hS : S.Nonempty
    · -- S nonempty: φ(t_i) for i ∈ S are units in B and give a unit standard cover refining {U_i}
      let kS : ℕ := S.card
      let eS : Fin kS ≃ S := S.equivFin.symm
      let tS : Fin kS → B := fun j => φ (t (eS j).1)
      have hmul_g : ∀ (y : SpaPoint B Bplus) (i : Fin n),
          let _ := y.inst
          y.val (φ (g i)) * y.val (φ ((D.ϖ : R) ^ (M + 1))) = y.val (φ (t i)) := by
        intro y i
        dsimp only
        let _ := y.inst
        rw [← map_mul, ← map_mul]
        congr 2
        dsimp [g]
        calc ((D.ϖ⁻¹ : Rˣ) : R) ^ (M + 1) * t i * (D.ϖ : R) ^ (M + 1)
            = t i * ((((D.ϖ⁻¹ : Rˣ) : R) * (D.ϖ : R)) ^ (M + 1)) := by rw [mul_pow]; ring
          _ = t i := by rw [Units.inv_mul, one_pow, mul_one]
      have hunit_tS : ∀ j : Fin kS, IsUnit (tS j) := by
        intro j
        by_contra hnot
        have hne : Ideal.span {tS j} ≠ ⊤ := fun htop => hnot (Ideal.span_singleton_eq_top.mp htop)
        rcases (Ideal.span {tS j}).exists_le_maximal hne with ⟨m, hm_max, hle⟩
        rcases exists_spa_of_maximal hlocB.1 Bplus hlocB.2.1 m hm_max with ⟨y, hy⟩
        let _ := y.inst
        have hbits := (inRational_laurentCover_iff n g q _).mp (hpull_q y) (eS j).1
        have htrue : laurentBits n q (eS j).1 = true := (Finset.mem_filter.mp (eS j).2).2
        rw [htrue] at hbits
        simp only [↓reduceIte, SpaPoint.comap] at hbits
        have hbits' : 1 ≤ y.val (φ (g (eS j).1)) := hbits
        have hϖ_ne : y.val (φ ((D.ϖ : R) ^ (M + 1))) ≠ 0 := by
          intro h0
          have hm : y.val (φ ((D.ϖ : R) ^ (M + 1))) *
              y.val (φ (((D.ϖ⁻¹ : Rˣ) : R) ^ (M + 1))) = 1 := by
            rw [← map_mul, ← map_mul, ← mul_pow, Units.mul_inv, one_pow, map_one, map_one]
          rw [h0, zero_mul] at hm; exact zero_ne_one hm
        have ht0 : y.val (tS j) = 0 := hy (tS j) (hle (Ideal.subset_span rfl))
        have hle0 : y.val (φ ((D.ϖ : R) ^ (M + 1))) ≤ 0 := by
          calc y.val (φ ((D.ϖ : R) ^ (M + 1)))
              = 1 * y.val (φ ((D.ϖ : R) ^ (M + 1))) := (one_mul _).symm
            _ ≤ y.val (φ (g (eS j).1)) * y.val (φ ((D.ϖ : R) ^ (M + 1))) := by gcongr
            _ = y.val (tS j) := hmul_g y (eS j).1
            _ = 0 := ht0
        exact hϖ_ne (le_antisymm hle0 zero_le)
      have hspan_tS : Ideal.span (Set.range tS) = ⊤ := by
        have hkpos : 0 < kS := Finset.Nonempty.card_pos hS
        rcases hunit_tS ⟨0, hkpos⟩ with ⟨u₀, hu₀⟩
        rw [eq_top_iff]
        intro b _
        have h1 : (1 : B) ∈ Ideal.span (Set.range tS) := by
          have hm : ((u₀⁻¹ : Bˣ) : B) * tS ⟨0, hkpos⟩ = 1 := by rw [← hu₀, Units.inv_mul]
          rw [← hm]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨0, hkpos⟩, rfl⟩)
        simpa using Ideal.mul_mem_left _ b h1
      have hU_tS := unit_standard_cover_sheaf hlocB.1 Bplus hlocB.2.1 hsuB tS hunit_tS hspan_tS
      have hrefine_S : ∀ (j : Fin kS) (y : SpaPoint B Bplus),
          InRational (Set.range tS) (tS j) y →
          InRational (φ '' Set.range t) (φ (t (eS j).1)) y := by
        intro j y ⟨hne, hmax⟩
        let _ := y.inst
        refine ⟨hne, ?_⟩
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        by_cases hiS : i ∈ S
        · simpa [tS] using hmax (tS (eS.symm ⟨i, hiS⟩)) ⟨eS.symm ⟨i, hiS⟩, rfl⟩
        · have hfalse : laurentBits n q i = false := by
            cases hb : laurentBits n q i
            · rfl
            · exact (hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩)).elim
          have hbi := (inRational_laurentCover_iff n g q _).mp (hpull_q y) i
          rw [hfalse] at hbi
          simp only [Bool.false_eq_true, ↓reduceIte, SpaPoint.comap] at hbi
          have hbi' : y.val (φ (g i)) ≤ 1 := hbi
          have hbj := (inRational_laurentCover_iff n g q _).mp (hpull_q y) (eS j).1
          have htrue : laurentBits n q (eS j).1 = true := (Finset.mem_filter.mp (eS j).2).2
          rw [htrue] at hbj
          simp only [↓reduceIte, SpaPoint.comap] at hbj
          have hbj' : 1 ≤ y.val (φ (g (eS j).1)) := hbj
          calc y.val (φ (t i))
              = y.val (φ (g i)) * y.val (φ ((D.ϖ : R) ^ (M + 1))) := (hmul_g y i).symm
            _ ≤ 1 * y.val (φ ((D.ϖ : R) ^ (M + 1))) := by gcongr
            _ ≤ y.val (φ (g (eS j).1)) * y.val (φ ((D.ϖ : R) ^ (M + 1))) := by gcongr
            _ = y.val (φ (t (eS j).1)) := hmul_g y (eS j).1
      have hcov_tS : ∀ y : SpaPoint B Bplus, ∃ j : Fin kS, InRational (Set.range tS) (tS j) y := by
        intro y
        let _ := y.inst
        have hkpos : 0 < kS := Finset.Nonempty.card_pos hS
        rcases Finset.exists_max_image Finset.univ (fun j : Fin kS => y.val (tS j))
          ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩ with ⟨j₀, _, hj₀_max⟩
        rcases hunit_tS j₀ with ⟨u₀, hu₀⟩
        have hne : y.val (tS j₀) ≠ 0 := by
          intro h0
          have hm : y.val (tS j₀) * y.val ((u₀⁻¹ : Bˣ) : B) = 1 := by
            rw [← map_mul, ← hu₀, Units.mul_inv, map_one]
          rw [h0, zero_mul] at hm; exact zero_ne_one hm
        refine ⟨j₀, hne, ?_⟩
        rintro _ ⟨j, rfl⟩
        exact hj₀_max j (Finset.mem_univ j)
      have hcov_tB : ∀ y : SpaPoint B Bplus, ∃ i : Fin n,
          InRational (φ '' Set.range t) (φ (t i)) y := by
        intro y
        rcases hcov_tS y with ⟨j, hj⟩
        exact ⟨(eS j).1, hrefine_S j y hj⟩
      exact sheafCond_refinement hlocB.1 Bplus hlocB.2.1 hsuB
        (fun _ => φ '' Set.range t) (fun i => φ (t i))
        (fun _ => ⟨(Set.finite_range t).image _, by rw [← Ideal.map_span, hspan, Ideal.map_top]⟩)
        hcov_tB (fun _ => Set.range tS) tS
        (fun _ => ⟨Set.finite_range tS, hspan_tS⟩) hcov_tS
        (fun j => (eS j).1) hrefine_S hU_tS
    · -- S is empty: Spa(B, Bplus) is empty, hence B is a Subsingleton!
      have hsubB : Subsingleton B := by
        have h10 : (1 : B) = 0 := by
          by_contra hne
          have hbot : (⊥ : Ideal B) ≠ ⊤ := by
            intro htop
            have h1 : (1 : B) ∈ (⊥ : Ideal B) := by rw [htop]; trivial
            exact hne (Ideal.mem_bot.mp h1)
          rcases (⊥ : Ideal B).exists_le_maximal hbot with ⟨m, hm_max, _⟩
          rcases exists_spa_of_maximal hlocB.1 Bplus hlocB.2.1 m hm_max with ⟨y, _⟩
          let x := SpaPoint.comap φ hlocB.2.2.1 hlocB.2.2.2.1 y
          let _ := x.inst
          rcases hmax_val x with ⟨i₀, hi₀⟩
          have hfalse : laurentBits n q i₀ = false := by
            cases hb : laurentBits n q i₀
            · rfl
            · exact (hS ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hb⟩⟩).elim
          have hbi := (inRational_laurentCover_iff n g q x).mp (hpull_q y) i₀
          rw [hfalse] at hbi
          simp only [Bool.false_eq_true, ↓reduceIte] at hbi
          have hϖ_ne := (spaPoint_val_varpi D hbasR x).1
          have hϖ_lt := (spaPoint_val_varpi D hbasR x).2
          have hpow_pos : 0 < x.val ((D.ϖ : R) ^ M) :=
            lt_of_le_of_ne zero_le (Ne.symm (by rw [map_pow]; exact pow_ne_zero M hϖ_ne))
          have hlt : x.val (t i₀) < x.val ((D.ϖ : R) ^ M) := by
            have hmul : x.val (g i₀) * x.val ((D.ϖ : R) ^ (M + 1)) = x.val (t i₀) := by
              rw [← map_mul]; congr 1; dsimp [g]
              calc ((D.ϖ⁻¹ : Rˣ) : R) ^ (M + 1) * t i₀ * (D.ϖ : R) ^ (M + 1)
                  = t i₀ * ((((D.ϖ⁻¹ : Rˣ) : R) * (D.ϖ : R)) ^ (M + 1)) := by rw [mul_pow]; ring
                _ = t i₀ := by rw [Units.inv_mul, one_pow, mul_one]
            calc x.val (t i₀) = x.val (g i₀) * x.val ((D.ϖ : R) ^ (M + 1)) := hmul.symm
              _ ≤ 1 * x.val ((D.ϖ : R) ^ (M + 1)) := by gcongr
              _ = x.val ((D.ϖ : R) ^ M) * x.val (D.ϖ : R) := by rw [one_mul, pow_succ, map_mul]
              _ < x.val ((D.ϖ : R) ^ M) * 1 := mul_lt_mul_of_pos_left hϖ_lt hpow_pos
              _ = x.val ((D.ϖ : R) ^ M) := mul_one _
          exact not_lt_of_ge hi₀ hlt
        exact ⟨fun a b => by rw [← one_mul a, ← one_mul b, h10, zero_mul, zero_mul]⟩
      exact sheafCond_subsingleton Bplus hsubB _ _

/-- Buzzard-Verberkmoes Theorem 7: every stably uniform Tate ring is sheafy. -/
lemma stably_uniform_implies_sheafy {A : Type u} [CommRing A] [TopologicalSpace A]
    (hA : IsTateRing A) (hsu : IsStablyUniform A) : IsSheafy A := by
  intro Aplus hAplus
  refine ⟨fun T s hT hspan => exists_isRationalLoc hA Aplus hAplus T s hT hspan, ?_⟩
  intro T₀ s₀ hT₀ hspan₀ m T s hT hcov B _ _ Bplus φ hlocB Bi _ _ Biplus φi hlocBi
    Bij _ _ Bijplus φij hlocBij
  -- Canonical unique restriction maps
  have hres_ex : ∀ i : Fin m, ∃ r : B →+* Bi i,
      Continuous r ∧ (∀ b ∈ Bplus, r b ∈ Biplus i) ∧ r.comp φ = φi i := fun i => by
    rcases exists_unique_restriction_of_subset
      (fun x hx => (hcov x).mpr ⟨i, hx⟩) hlocB (hlocBi i) with ⟨r, hr, _⟩
    exact ⟨r, hr⟩
  choose res hres using hres_ex
  have hresL_ex : ∀ i j : Fin m, ∃ r : Bi i →+* Bij i j,
      Continuous r ∧ (∀ b ∈ Biplus i, r b ∈ Bijplus i j) ∧ r.comp (φi i) = φij i j :=
    fun i j => by
      rcases exists_unique_restriction_of_subset
        (fun x hx => ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).1)
        (hlocBi i) (hlocBij i j) with ⟨r, hr, _⟩
      exact ⟨r, hr⟩
  choose resL hresL using hresL_ex
  have hresR_ex : ∀ i j : Fin m, ∃ r : Bi j →+* Bij i j,
      Continuous r ∧ (∀ b ∈ Biplus j, r b ∈ Bijplus i j) ∧ r.comp (φi j) = φij i j :=
    fun i j => by
      rcases exists_unique_restriction_of_subset
        (fun x hx => ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).2)
        (hlocBi j) (hlocBij i j) with ⟨r, hr, _⟩
      exact ⟨r, hr⟩
  choose resR hresR using hresR_ex
  -- View Bi and Bij as rational localizations of (B, Bplus) at (φ '' T i, φ (s i))!
  have hsuB : IsStablyUniformPair B Bplus :=
    isStablyUniformPair_of_isRationalLoc hA Aplus hAplus (hsu Aplus hAplus) hT₀ hspan₀ hlocB
  have hunifB : IsUniform B := hsu Aplus hAplus T₀ s₀ hT₀ hspan₀ B Bplus φ hlocB
  have hTB : ∀ i : Fin m, (φ '' T i).Finite ∧ Ideal.span (φ '' T i) = ⊤ := fun i =>
    ⟨(hT i).1.image _, by rw [← Ideal.map_span, (hT i).2, Ideal.map_top]⟩
  have hcovB : ∀ y : SpaPoint B Bplus, ∃ i : Fin m, InRational (φ '' T i) (φ (s i)) y := by
    intro y
    let x := SpaPoint.comap φ hlocB.2.2.1 hlocB.2.2.2.1 y
    have hx₀ : InRational T₀ s₀ x := by
      rcases hlocB.2.2.2.2.1 with ⟨u, hu_eq, hu_T⟩
      let _ := y.inst
      have hne : y.val (φ s₀) ≠ 0 := by
        intro h0
        have hm : y.val (φ s₀) * y.val ((u⁻¹ : Bˣ) : B) = 1 := by
          rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
        rw [h0, zero_mul] at hm; exact zero_ne_one hm
      refine ⟨hne, fun t ht => ?_⟩
      have hle1 : y.val (φ t * ((u⁻¹ : Bˣ) : B)) ≤ 1 := y.bounded _ (hu_T t ht)
      rw [map_mul] at hle1
      have hm : y.val (φ s₀) * y.val ((u⁻¹ : Bˣ) : B) = 1 := by
        rw [← map_mul, ← hu_eq, Units.mul_inv, map_one]
      calc y.val (φ t) = y.val (φ t) * (y.val (φ s₀) * y.val ((u⁻¹ : Bˣ) : B)) := by
            rw [hm, mul_one]
        _ = (y.val (φ t) * y.val ((u⁻¹ : Bˣ) : B)) * y.val (φ s₀) := by
            rw [mul_comm (y.val (φ s₀)), ← mul_assoc]
        _ ≤ 1 * y.val (φ s₀) := by gcongr
        _ = y.val (φ s₀) := one_mul _
    rcases (hcov x).mp hx₀ with ⟨i, hi⟩
    exact ⟨i, (inRational_comap_iff φ hlocB.2.2.1 hlocB.2.2.2.1 (T i) (s i) y).mpr hi⟩
  have hlocBi_B : ∀ i : Fin m,
      IsRationalLoc B Bplus (φ '' T i) (φ (s i)) (Bi i) (Biplus i) (res i) :=
    fun i => isRationalLoc_restrict_of_subset hlocB (hlocBi i)
      (hres i).1 (hres i).2.1 (hres i).2.2
  have hlocBij_B : ∀ i j : Fin m,
      IsRationalLoc B Bplus
        (setMul (insert (φ (s i)) (φ '' T i)) (insert (φ (s j)) (φ '' T j)))
        (φ (s i) * φ (s j)) (Bij i j) (Bijplus i j) ((resL i j).comp (res i)) := by
    intro i j
    have hloc1 := isRationalLoc_restrict_of_subset hlocB (hlocBij i j)
      ((hresL i j).1.comp (hres i).1)
      (fun b hb => (hresL i j).2.1 _ ((hres i).2.1 b hb))
      (by rw [RingHom.comp_assoc, (hres i).2.2, (hresL i j).2.2])
    refine isRationalLoc_of_same_subset (fun y => ?_) hloc1
    have h1 := inRational_comap_iff φ hlocB.2.2.1 hlocB.2.2.2.1
      (setMul (insert (s i) (T i)) (insert (s j) (T j))) (s i * s j) y
    have h2i := inRational_comap_iff φ hlocB.2.2.1 hlocB.2.2.2.1 (T i) (s i) y
    have h2j := inRational_comap_iff φ hlocB.2.2.1 hlocB.2.2.2.1 (T j) (s j) y
    rw [h1, inRational_setMul_insert_iff, inRational_setMul_insert_iff, h2i, h2j]
  have hcommR : ∀ i j : Fin m, (resR i j).comp (res j) = (resL i j).comp (res i) := by
    intro i j
    rcases exists_unique_restriction_of_subset
      (fun x hx => (hcov x).mpr ⟨i, ((inRational_setMul_insert_iff _ _ _ _ x).mp hx).1⟩)
      hlocB (hlocBij i j) with ⟨_, _, huniq⟩
    have ha := huniq ((resR i j).comp (res j))
      ⟨(hresR i j).1.comp (hres j).1,
       fun b hb => (hresR i j).2.1 _ ((hres j).2.1 b hb),
       by rw [RingHom.comp_assoc, (hres j).2.2, (hresR i j).2.2]⟩
    have hb := huniq ((resL i j).comp (res i))
      ⟨(hresL i j).1.comp (hres i).1,
       fun b hb => (hresL i j).2.1 _ ((hres i).2.1 b hb),
       by rw [RingHom.comp_assoc, (hres i).2.2, (hresL i j).2.2]⟩
    exact ha.trans hb.symm
  -- Apply Huber Lemma 2.6 + standard_cover_sheaf + sheafCond_refinement on (B, Bplus)!
  rcases huber_lemma_2_6 hlocB.1 Bplus hlocB.2.1 (fun i => φ '' T i) (fun i => φ (s i))
    hTB hcovB with ⟨n, w, a, k, hgen, hcovW, hrefine⟩
  have hspanW : Ideal.span (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    intro b _
    have h1 : (1 : B) ∈ Ideal.span (Set.range w) := by
      rw [← hgen]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ (a j) (Ideal.subset_span ⟨j, rfl⟩)
    simpa using Ideal.mul_mem_left _ b h1
  have hscW := standard_cover_sheaf hlocB.1 Bplus hlocB.2.1 hsuB w a hgen
  have hscB := sheafCond_refinement hlocB.1 Bplus hlocB.2.1 hsuB
    (fun i => φ '' T i) (fun i => φ (s i)) hTB hcovB
    (fun _ => Set.range w) w (fun _ => ⟨Set.finite_range w, hspanW⟩) hcovW k hrefine hscW
  have ⟨hinj, hglue⟩ := hscB Bi Biplus res hlocBi_B Bij Bijplus
    (fun i j => (resL i j).comp (res i)) hlocBij_B resL resR
    (fun i j => ⟨(hresL i j).1, (hresL i j).2.1, rfl⟩)
    (fun i j => ⟨(hresR i j).1, (hresR i j).2.1, hcommR i j⟩)
  have hstrict := (universal_strict_and_injective hlocB.1 Bplus hlocB.2.1 hunifB
    (fun i => φ '' T i) (fun i => φ (s i)) hTB hcovB Bi Biplus res hlocBi_B).1
  exact ⟨res, resL, resR, hres, hresL, hresR, hinj, hglue, hstrict⟩

end MO344770Proof


namespace MO344770Proof

open OMA.S_mo_344770 Filter Topology

/-! ### Section 6: Perfect Characteristic-2 Sheafy Tate Ring Example (`B⁺ ≠ B°`) -/

/-- The perfect characteristic-2 Hahn series field `k = 𝔽₂((t^ℚ))`. -/
abbrev ExK : Type := HahnSeries ℚ (ZMod 2)

/-- Uniformizer `t = t¹ ∈ ExK`. -/
noncomputable def exTK : ExK := HahnSeries.single (1 : ℚ) (1 : ZMod 2)

/-- Inverse uniformizer `t⁻¹ ∈ ExK`. -/
noncomputable def exTKInv : ExK := HahnSeries.single (-1 : ℚ) (1 : ZMod 2)

lemma exK_add_self (x : ExK) : x + x = 0 := by
  ext q
  rw [HahnSeries.coeff_add, HahnSeries.coeff_zero]
  have hz : ∀ c : ZMod 2, c + c = 0 := by decide
  exact hz (x.coeff q)

lemma exK_neg_eq (x : ExK) : -x = x := by
  have h : x + x = 0 := exK_add_self x
  exact neg_eq_iff_add_eq_zero.mpr h

lemma exK_orderTop_pow (x : ExK) (n : ℕ) : (x ^ n).orderTop = n • x.orderTop := by
  induction n with
  | zero => simp [HahnSeries.orderTop_one]
  | succ n ih =>
    rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

lemma exK_le_orderTop_iff (x : ExK) (q : ℚ) :
    (q : WithTop ℚ) ≤ x.orderTop ↔ ∀ r : ℚ, r < q → x.coeff r = 0 := by
  constructor
  · intro h r hr
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hr) h)
  · intro hall
    by_cases hx : x = 0
    · rw [hx, HahnSeries.orderTop_zero]; exact le_top
    · rw [HahnSeries.orderTop_of_ne_zero hx]
      by_contra hlt
      push Not at hlt
      have hmin_lt : x.isWF_support.min (HahnSeries.support_nonempty_iff.mpr hx) < q :=
        WithTop.coe_lt_coe.mp hlt
      have hmin_mem := x.isWF_support.min_mem (HahnSeries.support_nonempty_iff.mpr hx)
      exact hmin_mem (hall _ hmin_lt)

lemma exK_tK_mul_inv : exTK * exTKInv = 1 := by
  dsimp [exTK, exTKInv]
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
  rfl

lemma exK_sq_coeff (y : ExK) (a : ℚ) : (y ^ 2).coeff a = y.coeff (a / 2) := by
  classical
  rw [sq, HahnSeries.coeff_mul]
  let S := Finset.antidiagonal y.isPWO_support' y.isPWO_support' a
  have hS_split : (∑ ij ∈ S, y.coeff ij.1 * y.coeff ij.2) =
      (∑ ij ∈ S.filter (fun p : ℚ × ℚ => p.1 = p.2), y.coeff ij.1 * y.coeff ij.2) +
      (∑ ij ∈ S.filter (fun p : ℚ × ℚ => p.1 ≠ p.2), y.coeff ij.1 * y.coeff ij.2) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p : ℚ × ℚ => p.1 = p.2) _).symm
  have hoff_zero :
      (∑ ij ∈ S.filter (fun p : ℚ × ℚ => p.1 ≠ p.2), y.coeff ij.1 * y.coeff ij.2) = 0 := by
    let Slt := (S.filter (fun p : ℚ × ℚ => p.1 ≠ p.2)).filter (fun p : ℚ × ℚ => p.1 < p.2)
    let Sgt := (S.filter (fun p : ℚ × ℚ => p.1 ≠ p.2)).filter (fun p : ℚ × ℚ => ¬ (p.1 < p.2))
    have hsplit2 : (∑ ij ∈ S.filter (fun p : ℚ × ℚ => p.1 ≠ p.2), y.coeff ij.1 * y.coeff ij.2) =
        (∑ ij ∈ Slt, y.coeff ij.1 * y.coeff ij.2) + (∑ ij ∈ Sgt, y.coeff ij.1 * y.coeff ij.2) :=
      (Finset.sum_filter_add_sum_filter_not _ (fun p : ℚ × ℚ => p.1 < p.2) _).symm
    have hbij : (∑ ij ∈ Slt, y.coeff ij.1 * y.coeff ij.2) =
        (∑ ij ∈ Sgt, y.coeff ij.1 * y.coeff ij.2) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hlt⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hpS, hne⟩
        rcases Finset.mem_antidiagonal.mp hpS with ⟨h1, h2, hsum⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hne.symm⟩, not_lt_of_gt hlt⟩
        exact Finset.mem_antidiagonal.mpr ⟨h2, h1, by linarith⟩
      · intro p₁ _ p₂ _ h
        ext <;> simp_all
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hq1, hnlt⟩
        rcases Finset.mem_filter.mp hq1 with ⟨hqS, hne⟩
        rcases Finset.mem_antidiagonal.mp hqS with ⟨h1, h2, hsum⟩
        have hgt : q.2 < q.1 := lt_of_le_of_ne (le_of_not_gt hnlt) hne.symm
        refine ⟨(q.2, q.1), ?_, by ext <;> rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr ⟨h2, h1, by linarith⟩, hne.symm⟩, hgt⟩
      · intro p _; exact mul_comm _ _
    rw [hsplit2, hbij]
    have hz : ∀ c : ZMod 2, c + c = 0 := by decide
    exact hz _
  change ∑ ij ∈ S, y.coeff ij.1 * y.coeff ij.2 = y.coeff (a / 2)
  rw [hS_split, hoff_zero, add_zero]
  by_cases hy : y.coeff (a / 2) = 0
  · have hemp : S.filter (fun p : ℚ × ℚ => p.1 = p.2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, heq⟩
      rcases Finset.mem_antidiagonal.mp hpS with ⟨h1, _, hsum⟩
      have hp1 : p.1 = a / 2 := by linarith
      rw [hp1] at h1
      exact h1 hy
    rw [hemp, Finset.sum_empty, hy]
  · have hsing : S.filter (fun p : ℚ × ℚ => p.1 = p.2) = {(a / 2, a / 2)} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨hpS, heq⟩
        rcases Finset.mem_antidiagonal.mp hpS with ⟨_, _, hsum⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Finset.mem_antidiagonal.mpr ⟨?_, ?_, by linarith⟩, by linarith⟩
        · change y.coeff p.1 ≠ 0; rwa [h1]
        · change y.coeff p.2 ≠ 0; rwa [h2]
    rw [hsing, Finset.sum_singleton]
    have hsq : ∀ c : ZMod 2, c * c = c := by decide
    exact hsq (y.coeff (a / 2))

/-- Additive order-preserving halving map on `ℚ`. -/
def halfAddHom : ℚ →+ ℚ where
  toFun q := q / 2
  map_zero' := zero_div 2
  map_add' a b := add_div a b 2

lemma halfAddHom_inj : Function.Injective halfAddHom := fun a b h => by
  change a / 2 = b / 2 at h; linarith

lemma halfAddHom_le_iff (a b : ℚ) : halfAddHom a ≤ halfAddHom b ↔ a ≤ b := by
  change a / 2 ≤ b / 2 ↔ a ≤ b
  constructor <;> intro h <;> linarith

/-- Square-root ring automorphism `sqrtK : ExK →+* ExK` sending `∑ c_q t^q ↦ ∑ c_q t^{q/2}`. -/
noncomputable def sqrtK : ExK →+* ExK :=
  HahnSeries.embDomainRingHom halfAddHom halfAddHom_inj halfAddHom_le_iff

lemma sqrtK_coeff (x : ExK) (q : ℚ) : (sqrtK x).coeff q = x.coeff (2 * q) := by
  dsimp [sqrtK]
  rw [HahnSeries.embDomainRingHom_apply halfAddHom halfAddHom_inj halfAddHom_le_iff x]
  let f : ℚ ↪o ℚ :=
    { toFun := halfAddHom
      inj' := halfAddHom_inj
      map_rel_iff' := halfAddHom_le_iff _ _ }
  have hq : q = f (2 * q) := by change q = (2 * q) / 2; ring
  conv_lhs => rw [hq]
  exact HahnSeries.embDomain_coeff (f := f) (a := 2 * q)

lemma sqrtK_sq (x : ExK) : (sqrtK x) ^ 2 = x := by
  ext a
  rw [exK_sq_coeff, sqrtK_coeff]
  congr 1; ring

lemma sq_sqrtK (x : ExK) : sqrtK (x ^ 2) = x := by
  ext a
  rw [sqrtK_coeff, exK_sq_coeff]
  congr 1; ring

/-- The concrete Tate ring `ExA ⊆ ℕ → ExK` of sequences with uniformly bounded negative
valuation. -/
def exASubring : Subring (ℕ → ExK) where
  carrier := { f : ℕ → ExK | ∃ m : ℕ, ∀ n : ℕ, ((-(m : ℚ) : ℚ) : WithTop ℚ) ≤ (f n).orderTop }
  zero_mem' := ⟨0, fun _ => by rw [Pi.zero_apply, HahnSeries.orderTop_zero]; exact le_top⟩
  one_mem' := ⟨0, fun _ => by
    rw [Pi.one_apply, HahnSeries.orderTop_one]
    simp⟩
  neg_mem' := by
    rintro f ⟨m, hm⟩
    refine ⟨m, fun n => ?_⟩
    rw [Pi.neg_apply, exK_neg_eq]
    exact hm n
  add_mem' := by
    rintro f g ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    refine ⟨max m₁ m₂, fun n => ?_⟩
    rw [Pi.add_apply]
    refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
    refine le_min (le_trans ?_ (hm₁ n)) (le_trans ?_ (hm₂ n))
    · exact WithTop.coe_le_coe.mpr (by
        have h : (m₁ : ℚ) ≤ (max m₁ m₂ : ℕ) := by exact_mod_cast le_max_left m₁ m₂
        linarith)
    · exact WithTop.coe_le_coe.mpr (by
        have h : (m₂ : ℚ) ≤ (max m₁ m₂ : ℕ) := by exact_mod_cast le_max_right m₁ m₂
        linarith)
  mul_mem' := by
    rintro f g ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    refine ⟨m₁ + m₂, fun n => ?_⟩
    rw [Pi.mul_apply, HahnSeries.orderTop_mul]
    have heq : ((-((m₁ + m₂ : ℕ) : ℚ) : ℚ) : WithTop ℚ) =
        ((-(m₁ : ℚ) : ℚ) : WithTop ℚ) + ((-(m₂ : ℚ) : ℚ) : WithTop ℚ) := by
      rw [← WithTop.coe_add]
      congr 1
      push_cast; ring
    rw [heq]
    exact add_le_add (hm₁ n) (hm₂ n)

abbrev ExA : Type := exASubring

/-- Open ring of definition `ExA₀ = ∏_n O_k` inside `ExA`. -/
def exA₀ : Subring ExA where
  carrier := { f : ExA | ∀ n : ℕ, (0 : WithTop ℚ) ≤ (f.1 n).orderTop }
  zero_mem' := fun _ => by
    change (0 : WithTop ℚ) ≤ (0 : ExK).orderTop
    rw [HahnSeries.orderTop_zero]; exact le_top
  one_mem' := fun _ => by change (0 : WithTop ℚ) ≤ (1 : ExK).orderTop; rw [HahnSeries.orderTop_one]
  neg_mem' := fun {f} hf n => by
    change (0 : WithTop ℚ) ≤ (-(f.1 n)).orderTop
    rw [exK_neg_eq]; exact hf n
  add_mem' := fun {f g} hf hg n =>
    le_trans (le_min (hf n) (hg n)) HahnSeries.min_orderTop_le_orderTop_add
  mul_mem' := fun {f g} hf hg n => by
    change (0 : WithTop ℚ) ≤ (f.1 n * g.1 n).orderTop
    rw [HahnSeries.orderTop_mul]
    exact add_nonneg (hf n) (hg n)

/-- Pseudo-uniformizer `t ∈ ExAˣ`. -/
noncomputable def exT : ExAˣ where
  val := ⟨fun _ => exTK, ⟨0, fun _ => by
    rw [exTK, HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
    exact WithTop.coe_le_coe.mpr (by norm_num)⟩⟩
  inv := ⟨fun _ => exTKInv, ⟨1, fun _ => by
    rw [exTKInv, HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
    exact WithTop.coe_le_coe.mpr (by norm_num)⟩⟩
  val_inv := Subtype.ext (funext fun _ => exK_tK_mul_inv)
  inv_val := Subtype.ext (funext fun _ => by rw [mul_comm]; exact exK_tK_mul_inv)

lemma exT_pow_val (m : ℕ) (n : ℕ) :
    (((exT : ExA) ^ m).1 n) = HahnSeries.single (m : ℚ) (1 : ZMod 2) := by
  change exTK ^ m = _
  dsimp [exTK]
  rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]

/-- `TateData` for `ExA`. -/
noncomputable def exDA : TateData ExA where
  R₀ := exA₀
  ϖ := exT
  ϖ_mem := fun _ => by
    change (0 : WithTop ℚ) ≤ exTK.orderTop
    rw [exTK, HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
    exact WithTop.coe_le_coe.mpr (by norm_num)
  inv_gen := fun f => by
    rcases f.2 with ⟨m, hm⟩
    refine ⟨m, fun n => ?_⟩
    change (0 : WithTop ℚ) ≤ (((exT : ExA) ^ m).1 n * f.1 n).orderTop
    rw [exT_pow_val, HahnSeries.orderTop_mul,
      HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
    have hadd : ((m : ℚ) : WithTop ℚ) + ((-(m : ℚ) : ℚ) : WithTop ℚ) ≤
        ((m : ℚ) : WithTop ℚ) + (f.1 n).orderTop :=
      add_le_add le_rfl (hm n)
    have h0 : ((m : ℚ) : WithTop ℚ) + ((-(m : ℚ) : ℚ) : WithTop ℚ) = (0 : WithTop ℚ) := by
      rw [← WithTop.coe_add, add_neg_cancel]; rfl
    rwa [h0] at hadd

lemma mem_exDA_grp_iff (m : ℕ) (f : ExA) :
    f ∈ exDA.grp m ↔ ∀ n : ℕ, ((m : ℚ) : WithTop ℚ) ≤ (f.1 n).orderTop := by
  constructor
  · rintro ⟨a, ha, rfl⟩ n
    change ((m : ℚ) : WithTop ℚ) ≤ (((exT : ExA) ^ m).1 n * a.1 n).orderTop
    rw [exT_pow_val, HahnSeries.orderTop_mul,
      HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
    have hadd : ((m : ℚ) : WithTop ℚ) + (0 : WithTop ℚ) ≤
        ((m : ℚ) : WithTop ℚ) + (a.1 n).orderTop :=
      add_le_add le_rfl (ha n)
    rwa [add_zero] at hadd
  · intro hf
    let a : ExA := ((exT⁻¹ : ExAˣ) : ExA) ^ m * f
    have ha : a ∈ exA₀ := by
      intro n
      have h1 : (((exT⁻¹ : ExAˣ) : ExA) ^ m).1 n = HahnSeries.single (-(m : ℚ)) (1 : ZMod 2) := by
        change exTKInv ^ m = _
        dsimp [exTKInv]
        rw [HahnSeries.single_pow, nsmul_eq_mul, mul_neg_one, one_pow]
      change (0 : WithTop ℚ) ≤ ((((exT⁻¹ : ExAˣ) : ExA) ^ m).1 n * f.1 n).orderTop
      rw [h1, HahnSeries.orderTop_mul,
        HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
      have hadd : ((-(m : ℚ) : ℚ) : WithTop ℚ) + ((m : ℚ) : WithTop ℚ) ≤
          ((-(m : ℚ) : ℚ) : WithTop ℚ) + (f.1 n).orderTop :=
        add_le_add le_rfl (hf n)
      have h0 : ((-(m : ℚ) : ℚ) : WithTop ℚ) + ((m : ℚ) : WithTop ℚ) = (0 : WithTop ℚ) := by
        rw [← WithTop.coe_add, neg_add_cancel]; rfl
      rwa [h0] at hadd
    refine ⟨a, ha, ?_⟩
    dsimp [a]
    change f = (exT : ExA) ^ m * (((exT⁻¹ : ExAˣ) : ExA) ^ m * f)
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

lemma exA_charP_two : CharP ExA 2 := by
  refine ⟨fun n => ?_⟩
  have h2 : ((2 : ℕ) : ExA) = 0 := by
    have h11 : ((2 : ℕ) : ExA) = (1 : ExA) + 1 := by norm_num
    rw [h11]
    apply Subtype.ext; funext k
    exact exK_add_self 1
  have h10 : (1 : ExA) ≠ 0 := by
    intro h
    have h0 : (1 : ExK) = 0 := congrFun (congrArg Subtype.val h) 0
    exact one_ne_zero h0
  constructor
  · intro hn
    by_contra hndvd
    have hmod : n % 2 = 1 := by omega
    have hdiv : n = 2 * (n / 2) + 1 := by omega
    rw [hdiv, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one] at hn
    exact h10 hn
  · rintro ⟨k, rfl⟩
    rw [Nat.cast_mul, h2, zero_mul]

lemma exA_perfectRing_two : PerfectRing ExA 2 := by
  let sqr : ExA → ExA := fun f =>
    ⟨fun n => sqrtK (f.1 n), by
      rcases f.2 with ⟨m, hm⟩
      refine ⟨m, fun n => ?_⟩
      change ((-(m : ℚ) : ℚ) : WithTop ℚ) ≤ (sqrtK (f.1 n)).orderTop
      rw [exK_le_orderTop_iff]
      intro r hr
      rw [sqrtK_coeff]
      exact (exK_le_orderTop_iff (f.1 n) (-(m : ℚ))).mp (hm n) (2 * r) (by linarith)⟩
  refine PerfectRing.mk ⟨?_, ?_⟩
  · intro f g hfg
    apply Subtype.ext; funext n
    have h1 : (f.1 n) ^ 2 = (g.1 n) ^ 2 := congrFun (congrArg Subtype.val hfg) n
    have h2 := congrArg sqrtK h1
    rwa [sq_sqrtK, sq_sqrtK] at h2
  · intro f
    refine ⟨sqr f, ?_⟩
    apply Subtype.ext; funext n
    exact sqrtK_sq (f.1 n)

lemma exA_isCompleteTateRing : @IsCompleteTateRing ExA _ exDA.topology := by
  let _ : TopologicalSpace ExA := exDA.topology
  have _ : IsTopologicalRing ExA := exDA.isTopologicalRing
  have ht2 : T2Space ExA := by
    rw [t2_iff_nhds]
    intro f g hne_bot
    by_contra hfg
    have hne : f - g ≠ 0 := sub_ne_zero.mpr hfg
    have hex : ∃ (n : ℕ) (q : ℚ), ((f - g).1 n).coeff q ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      apply Subtype.ext; funext n; ext q
      exact hall n q
    rcases hex with ⟨n, q, hq⟩
    rcases exists_nat_gt q with ⟨m, hm⟩
    have hnot : f - g ∉ exDA.grp m := by
      intro hmem
      have hle := (mem_exDA_grp_iff m (f - g)).mp hmem n
      exact hq ((exK_le_orderTop_iff _ _).mp hle q hm)
    have hmem_f : (fun x => x - f) ⁻¹' (exDA.grp m : Set ExA) ∈ nhds f := by
      have hca : ContinuousAt (fun x : ExA => x - f) f :=
        (continuous_id.sub continuous_const).continuousAt
      rw [ContinuousAt, sub_self] at hca
      exact hca (exDA.hasBasis_nhds_zero.mem_of_mem (i := m) trivial)
    have hmem_g : (fun x => x - g) ⁻¹' (exDA.grp m : Set ExA) ∈ nhds g := by
      have hca : ContinuousAt (fun x : ExA => x - g) g :=
        (continuous_id.sub continuous_const).continuousAt
      rw [ContinuousAt, sub_self] at hca
      exact hca (exDA.hasBasis_nhds_zero.mem_of_mem (i := m) trivial)
    have hinter : ((fun x => x - f) ⁻¹' (exDA.grp m : Set ExA) ∩
        (fun x => x - g) ⁻¹' (exDA.grp m : Set ExA)).Nonempty :=
      Filter.nonempty_of_mem (Filter.inter_mem_inf hmem_f hmem_g)
    rcases hinter with ⟨x, hxf, hxg⟩
    have hsub : f - g = (x - g) - (x - f) := by ring
    rw [hsub] at hnot
    exact hnot ((exDA.grp m).sub_mem hxg hxf)
  refine ⟨exDA.isTateRing, ht2, fun u hu => ?_⟩
  have hN_ex : ∀ k : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, u p - u q ∈ exDA.grp k :=
    fun k => hu (exDA.grp k : Set ExA) (exDA.hasBasis_nhds_zero.mem_of_mem (i := k) trivial)
  choose N hN using hN_ex
  -- Uniform lower bound on orderTop for u p (p ≥ N 0)
  rcases (u (N 0)).2 with ⟨m₀, hm₀⟩
  have hbd_all : ∀ p ≥ N 0, ∀ n : ℕ, ((-(m₀ : ℚ) : ℚ) : WithTop ℚ) ≤ ((u p).1 n).orderTop := by
    intro p hp n
    have hdiff := (mem_exDA_grp_iff 0 (u p - u (N 0))).mp (hN 0 p hp (N 0) le_rfl) n
    have heq : (u p).1 n = (u (N 0)).1 n + ((u p - u (N 0)).1 n) := by
      change (u p).1 n = (u (N 0)).1 n + ((u p).1 n - (u (N 0)).1 n); ring
    rw [heq]
    refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
    refine le_min (hm₀ n) (le_trans ?_ hdiff)
    exact WithTop.coe_le_coe.mpr (by linarith [Nat.cast_nonneg (α := ℚ) m₀])
  -- Stabilization of coefficients: if r < k and p, q ≥ N k, coeff r agrees!
  have hstab : ∀ (k p q : ℕ), p ≥ N k → q ≥ N k → ∀ (n : ℕ) (r : ℚ), r < (k : ℚ) →
      ((u p).1 n).coeff r = ((u q).1 n).coeff r := by
    intro k p q hp hq n r hr
    have hmem := (mem_exDA_grp_iff k (u p - u q)).mp (hN k p hp q hq) n
    have h0 := (exK_le_orderTop_iff _ _).mp hmem r hr
    change ((u p).1 n - (u q).1 n).coeff r = 0 at h0
    rw [HahnSeries.coeff_sub] at h0
    exact sub_eq_zero.mp h0
  let kOf (r : ℚ) : ℕ := Nat.floor (max 0 r) + 1
  have hkOf_gt : ∀ r : ℚ, r < (kOf r : ℚ) := fun r => by
    dsimp [kOf]
    push_cast
    exact lt_of_le_of_lt (le_max_right 0 r) (Nat.lt_floor_add_one (max 0 r))
  let Lcoeff (n : ℕ) (r : ℚ) : ZMod 2 := ((u (N (kOf r))).1 n).coeff r
  have hL_eq : ∀ (k p : ℕ), p ≥ N k → ∀ (n : ℕ) (r : ℚ), r < (k : ℚ) →
      Lcoeff n r = ((u p).1 n).coeff r := by
    intro k p hp n r hr
    let M := max (N k) (N (kOf r))
    have h1 : ((u (N (kOf r))).1 n).coeff r = ((u M).1 n).coeff r :=
      hstab (kOf r) (N (kOf r)) M le_rfl (le_max_right _ _) n r (hkOf_gt r)
    have h2 : ((u M).1 n).coeff r = ((u p).1 n).coeff r :=
      hstab k M p (le_max_left _ _) hp n r hr
    exact h1.trans h2
  have hL_pwo : ∀ n : ℕ, (Function.support (Lcoeff n)).IsPWO := by
    intro n
    refine Set.IsWF.isPWO ?_
    rw [Set.isWF_iff_no_descending_seq]
    intro seq hanti hall
    rcases exists_nat_gt (seq 0) with ⟨k, hk⟩
    have hsub : ∀ i : ℕ, seq i ∈ Function.support ((u (N k)).1 n).coeff := by
      intro i
      have hlt : seq i < (k : ℚ) := lt_of_le_of_lt (hanti.antitone (Nat.zero_le i)) hk
      have heq := hL_eq k (N k) le_rfl n (seq i) hlt
      change ((u (N k)).1 n).coeff (seq i) ≠ 0
      rw [← heq]
      exact hall i
    exact (Set.isWF_iff_no_descending_seq.mp ((u (N k)).1 n).isPWO_support'.isWF) seq hanti hsub
  let Lseq : ℕ → ExK := fun n => ⟨Lcoeff n, hL_pwo n⟩
  have hL_bd : ∀ n : ℕ, ((-(m₀ : ℚ) : ℚ) : WithTop ℚ) ≤ (Lseq n).orderTop := by
    intro n
    rw [exK_le_orderTop_iff]
    intro r hr
    change Lcoeff n r = 0
    have hlt0 : r < (0 : ℚ) := lt_of_lt_of_le hr (by linarith [Nat.cast_nonneg (α := ℚ) m₀])
    have heq := hL_eq 0 (N 0) le_rfl n r (by simpa using hlt0)
    rw [heq]
    exact (exK_le_orderTop_iff _ _).mp (hm₀ n) r hr
  let L : ExA := ⟨Lseq, ⟨m₀, hL_bd⟩⟩
  refine ⟨L, ?_⟩
  rw [exDA.tendsto_iff]
  intro k
  refine ⟨N k, fun p hp => ?_⟩
  rw [mem_exDA_grp_iff]
  intro n
  rw [exK_le_orderTop_iff]
  intro r hr
  change ((u p).1 n - Lseq n).coeff r = 0
  rw [HahnSeries.coeff_sub]
  change ((u p).1 n).coeff r - Lcoeff n r = 0
  rw [hL_eq k p hp n r hr, sub_self]

lemma exA₀_eq_powerBoundedSet :
    (exA₀ : Set ExA) = @powerBoundedSet ExA _ exDA.topology := by
  let _ : TopologicalSpace ExA := exDA.topology
  ext f
  rw [mem_powerBoundedSet_iff_of_basis exDA exDA.hasBasis_nhds_zero]
  constructor
  · intro hf
    exact ⟨0, fun k => by rw [pow_zero, one_mul]; exact exA₀.pow_mem hf k⟩
  · rintro ⟨M, hM⟩ n
    by_contra hlt
    push Not at hlt
    have hne : f.1 n ≠ 0 := by
      intro h0; rw [h0, HahnSeries.orderTop_zero] at hlt; exact not_lt_of_ge le_top hlt
    rcases WithTop.ne_top_iff_exists.mp (mt HahnSeries.orderTop_eq_top.mp hne) with ⟨q, hq⟩
    rw [← hq] at hlt
    have hq_neg : q < 0 := WithTop.coe_lt_coe.mp hlt
    rcases exists_nat_gt ((M : ℚ) / (-q)) with ⟨k, hk⟩
    have hMk : (M : ℚ) + (k : ℚ) * q < 0 := by
      have hpos : 0 < -q := neg_pos.mpr hq_neg
      have h1 : (M : ℚ) < (k : ℚ) * (-q) := (div_lt_iff₀ hpos).mp hk
      linarith
    have hmem := hM k n
    change (0 : WithTop ℚ) ≤ (((exT : ExA) ^ M).1 n * (f.1 n) ^ k).orderTop at hmem
    rw [exT_pow_val, HahnSeries.orderTop_mul,
      HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0),
      exK_orderTop_pow, ← hq] at hmem
    have hnsmul : ∀ j : ℕ, j • (q : WithTop ℚ) = (((j : ℚ) * q : ℚ) : WithTop ℚ) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [succ_nsmul, ih, ← WithTop.coe_add]
        congr 1; push_cast; ring
    rw [hnsmul k, ← WithTop.coe_add] at hmem
    have hge : (0 : ℚ) ≤ (M : ℚ) + (k : ℚ) * q := WithTop.coe_le_coe.mp hmem
    linarith

lemma exA₀_isRingOfIntegralElements :
    @IsRingOfIntegralElements ExA _ exDA.topology exA₀ := by
  let _ : TopologicalSpace ExA := exDA.topology
  have heq : exA₀ = powerBoundedSubring exDA.isTateRing :=
    Subring.ext fun f => by
      change f ∈ (exA₀ : Set ExA) ↔ f ∈ powerBoundedSet ExA
      rw [exA₀_eq_powerBoundedSet]
  rw [heq]
  exact isRingOfIntegralElements_powerBounded exDA.isTateRing

/-- Coordinate evaluation `ExA →+* ExK` at `n : ℕ`. -/
def evalExA (n : ℕ) : ExA →+* ExK where
  toFun f := f.1 n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Coordinate evaluation `Localization.Away s →+* ExK` at any `n` with `s.1 n ≠ 0`. -/
noncomputable def evalLoc {s : ExA} (n : ℕ) (hs : s.1 n ≠ 0) : Localization.Away s →+* ExK :=
  IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hs : IsUnit (evalExA n s))

lemma evalLoc_algebraMap {s : ExA} (n : ℕ) (hs : s.1 n ≠ 0) (a : ExA) :
    evalLoc n hs (algebraMap ExA (Localization.Away s) a) = a.1 n :=
  IsLocalization.Away.lift_eq s _ a

lemma evalLoc_invSelf {s : ExA} (n : ℕ) (hs : s.1 n ≠ 0) :
    evalLoc n hs (IsLocalization.Away.invSelf s) = (s.1 n)⁻¹ := by
  have h1 : evalLoc n hs
      (algebraMap ExA (Localization.Away s) s * IsLocalization.Away.invSelf s) = 1 := by
    rw [IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul, evalLoc_algebraMap] at h1
  calc evalLoc n hs (IsLocalization.Away.invSelf s)
      = (s.1 n)⁻¹ * (s.1 n * evalLoc n hs (IsLocalization.Away.invSelf s)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    _ = (s.1 n)⁻¹ := by rw [h1, mul_one]

lemma evalLoc_injective {s : ExA} (x y : Localization.Away s)
    (h : ∀ (n : ℕ) (hs : s.1 n ≠ 0), evalLoc n hs x = evalLoc n hs y) : x = y := by
  suffices hz : ∀ z : Localization.Away s,
      (∀ (n : ℕ) (hs : s.1 n ≠ 0), evalLoc n hs z = 0) → z = 0 by
    exact sub_eq_zero.mp (hz (x - y) fun n hs => by rw [map_sub, h n hs, sub_self])
  intro z hz
  rcases IsLocalization.Away.surj s z with ⟨d, a, hza⟩
  have ha0 : ∀ (n : ℕ), s.1 n ≠ 0 → a.1 n = 0 := by
    intro n hs
    have h1 := congrArg (evalLoc n hs) hza
    rw [map_mul, map_pow, evalLoc_algebraMap, evalLoc_algebraMap, hz n hs, zero_mul] at h1
    exact h1.symm
  have has : s * a = 0 := by
    apply Subtype.ext; funext n
    by_cases hs : s.1 n = 0
    · change s.1 n * a.1 n = 0; rw [hs, zero_mul]
    · change s.1 n * a.1 n = 0; rw [ha0 n hs, mul_zero]
  have hmap0 : algebraMap ExA (Localization.Away s) a = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers s) (Localization.Away s) a).mpr
      ⟨⟨s, 1, pow_one s⟩, has⟩
  rw [hmap0] at hza
  calc z = z * ((algebraMap ExA (Localization.Away s) s) ^ d *
            (IsLocalization.Away.invSelf s) ^ d) := by
          rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    _ = (z * (algebraMap ExA (Localization.Away s) s) ^ d) *
            (IsLocalization.Away.invSelf s) ^ d := by ring
    _ = 0 := by rw [hza, zero_mul]

/-- Exact coordinatewise valuation characterization of `(ratLocPreData exDA T s hspan).R₀`. -/
lemma exA_mem_DL_R₀_iff (T : Set ExA) (s : ExA) (hT : T.Finite) (hspan : Ideal.span T = ⊤) :
    ∃ (qMin : ℕ → ℚ),
      (∀ n, qMin n ≤ 0) ∧
      (∀ n, s.1 n ≠ 0 → (∀ t ∈ T, (qMin n : WithTop ℚ) ≤ (t.1 n / s.1 n).orderTop) ∧
        ((∀ t ∈ T, (0 : WithTop ℚ) ≤ (t.1 n / s.1 n).orderTop) → qMin n = 0) ∧
        (∀ t ∈ T, (t.1 n / s.1 n).orderTop < 0 →
          ∃ t₀ ∈ T, (t₀.1 n / s.1 n).orderTop = (qMin n : WithTop ℚ))) ∧
      (∀ x : Localization.Away s,
        x ∈ (ratLocPreData exDA T s hspan).R₀ ↔
          ∃ d : ℕ, ∀ (n : ℕ) (hs : s.1 n ≠ 0),
            (((d : ℚ) * qMin n : ℚ) : WithTop ℚ) ≤ (evalLoc n hs x).orderTop) := by
  classical
  let F : Finset ExA := hT.toFinset
  have hF_ne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hTe : T = ∅ := by
      calc T = (F : Set ExA) := hT.coe_toFinset.symm
        _ = ∅ := by rw [hemp, Finset.coe_empty]
    rw [hTe, Ideal.span_empty] at hspan
    have h10 : (1 : ExA) = 0 := Ideal.mem_bot.mp (by rw [hspan]; trivial)
    exact one_ne_zero (congrFun (congrArg Subtype.val h10) 0)
  have hmin_ex : ∀ n : ℕ, ∃ t₀ ∈ F, ∀ t ∈ F, (t₀.1 n / s.1 n).orderTop ≤ (t.1 n / s.1 n).orderTop :=
    fun n => Finset.exists_min_image F (fun t => (t.1 n / s.1 n).orderTop) hF_ne
  choose pickMin hpick_mem hpick_le using hmin_ex
  let qMin : ℕ → ℚ := fun n =>
    if h : s.1 n ≠ 0 ∧ ((pickMin n).1 n / s.1 n).orderTop < (0 : WithTop ℚ) then
      ((pickMin n).1 n / s.1 n).orderTop.untop (ne_of_lt (lt_of_lt_of_le h.2 le_top))
    else 0
  have hqMin_le0 : ∀ n, qMin n ≤ 0 := by
    intro n
    dsimp [qMin]
    split_ifs with h
    · exact WithTop.coe_le_coe.mp (by
        rw [WithTop.coe_untop]; exact le_of_lt h.2)
    · exact le_rfl
  have hqMin_eq_pick : ∀ n, s.1 n ≠ 0 → ((pickMin n).1 n / s.1 n).orderTop < (0 : WithTop ℚ) →
      ((pickMin n).1 n / s.1 n).orderTop = (qMin n : WithTop ℚ) := by
    intro n hs hlt
    dsimp [qMin]
    rw [dif_pos ⟨hs, hlt⟩, WithTop.coe_untop]
  have hqMin_props : ∀ n (hs : s.1 n ≠ 0),
      (∀ t ∈ T, (qMin n : WithTop ℚ) ≤ (t.1 n / s.1 n).orderTop) ∧
      ((∀ t ∈ T, (0 : WithTop ℚ) ≤ (t.1 n / s.1 n).orderTop) → qMin n = 0) ∧
      (∀ t ∈ T, (t.1 n / s.1 n).orderTop < 0 →
        ∃ t₀ ∈ T, (t₀.1 n / s.1 n).orderTop = (qMin n : WithTop ℚ)) := by
    intro n hs
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      by_cases hlt : ((pickMin n).1 n / s.1 n).orderTop < (0 : WithTop ℚ)
      · rw [← hqMin_eq_pick n hs hlt]
        exact hpick_le n t (hT.mem_toFinset.mpr ht)
      · have hge0 : (0 : WithTop ℚ) ≤ ((pickMin n).1 n / s.1 n).orderTop := le_of_not_gt hlt
        have hq0 : qMin n = 0 := by dsimp [qMin]; rw [dif_neg (fun h => hlt h.2)]
        rw [hq0]
        exact hge0.trans (hpick_le n t (hT.mem_toFinset.mpr ht))
    · intro hall
      have hge0 : (0 : WithTop ℚ) ≤ ((pickMin n).1 n / s.1 n).orderTop :=
        hall (pickMin n) (hT.mem_toFinset.mp (hpick_mem n))
      dsimp [qMin]
      rw [dif_neg (fun h => not_lt_of_ge hge0 h.2)]
    · intro t ht hlt
      have hlt_p : ((pickMin n).1 n / s.1 n).orderTop < (0 : WithTop ℚ) :=
        lt_of_le_of_lt (hpick_le n t (hT.mem_toFinset.mpr ht)) hlt
      exact ⟨pickMin n, hT.mem_toFinset.mp (hpick_mem n), hqMin_eq_pick n hs hlt_p⟩
  refine ⟨qMin, hqMin_le0, hqMin_props, fun x => ?_⟩
  let DL := ratLocPreData exDA T s hspan
  let L := Localization.Away s
  let locMap : ExA →+* L := algebraMap ExA L
  constructor
  · -- (→) Subring closure bound
    let Bsub : Subring L :=
      { carrier := {y : L | ∃ d : ℕ, ∀ (n : ℕ) (hs : s.1 n ≠ 0),
          (((d : ℚ) * qMin n : ℚ) : WithTop ℚ) ≤ (evalLoc n hs y).orderTop}
        zero_mem' := ⟨0, fun _ _ => by rw [map_zero, HahnSeries.orderTop_zero]; exact le_top⟩
        one_mem' := ⟨0, fun _ _ => by rw [map_one, HahnSeries.orderTop_one]; simp⟩
        neg_mem' := by
          rintro y ⟨d, hd⟩
          refine ⟨d, fun n hs => ?_⟩
          rw [map_neg, exK_neg_eq]
          exact hd n hs
        add_mem' := by
          rintro y z ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
          refine ⟨max d₁ d₂, fun n hs => ?_⟩
          rw [map_add]
          refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
          refine le_min (le_trans ?_ (hd₁ n hs)) (le_trans ?_ (hd₂ n hs))
          · exact WithTop.coe_le_coe.mpr (mul_le_mul_of_nonpos_right
              (by exact_mod_cast le_max_left d₁ d₂) (hqMin_le0 n))
          · exact WithTop.coe_le_coe.mpr (mul_le_mul_of_nonpos_right
              (by exact_mod_cast le_max_right d₁ d₂) (hqMin_le0 n))
        mul_mem' := by
          rintro y z ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
          refine ⟨d₁ + d₂, fun n hs => ?_⟩
          rw [map_mul, HahnSeries.orderTop_mul]
          have heq : ((((d₁ + d₂ : ℕ) : ℚ) * qMin n : ℚ) : WithTop ℚ) =
              (((d₁ : ℚ) * qMin n : ℚ) : WithTop ℚ) + (((d₂ : ℚ) * qMin n : ℚ) : WithTop ℚ) := by
            rw [← WithTop.coe_add]; congr 1; push_cast; ring
          rw [heq]
          exact add_le_add (hd₁ n hs) (hd₂ n hs) }
    have hle : DL.R₀ ≤ Bsub := by
      change Subring.closure _ ≤ Bsub
      rw [Subring.closure_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨0, fun n hs => ?_⟩
        rw [evalLoc_algebraMap]; simpa using ha n
      · refine ⟨1, fun n hs => ?_⟩
        rw [map_mul, evalLoc_algebraMap, evalLoc_invSelf, ← div_eq_mul_inv]
        simpa using (hqMin_props n hs).1 t ht
    exact fun hx => hle hx
  · -- (←) Coordinate idempotent reconstruction in DL.R₀!
    rintro ⟨d, hd⟩
    have ha₀_ord : ∀ n : ℕ, (0 : WithTop ℚ) ≤
        (if h : s.1 n ≠ 0 ∧ ¬ ((pickMin n).1 n / s.1 n).orderTop < (0 : WithTop ℚ)
          then evalLoc n h.1 x else 0).orderTop := by
      intro n
      split_ifs with h
      · have hq0 : qMin n = 0 := by dsimp [qMin]; rw [dif_neg (fun hh => h.2 hh.2)]
        have h1 := hd n h.1
        rw [hq0, mul_zero] at h1
        exact h1
      · rw [HahnSeries.orderTop_zero]; exact le_top
    let a₀ : ExA :=
      ⟨fun n => if h : s.1 n ≠ 0 ∧ ¬ ((pickMin n).1 n / s.1 n).orderTop < (0 : WithTop ℚ)
        then evalLoc n h.1 x else 0,
       ⟨0, fun n => by simpa using ha₀_ord n⟩⟩
    have ha₀ : a₀ ∈ exA₀ := ha₀_ord
    have hat_ord : ∀ (t : ExA) (n : ℕ), (0 : WithTop ℚ) ≤
        (if h : s.1 n ≠ 0 ∧ ((pickMin n).1 n / s.1 n).orderTop < (0 : WithTop ℚ) ∧
          pickMin n = t then evalLoc n h.1 x * (s.1 n / t.1 n) ^ d else 0).orderTop := by
      intro t n
      split_ifs with h
      · have ht_ne : t.1 n ≠ 0 := by
          intro h0
          have hdiv0 : (pickMin n).1 n / s.1 n = 0 := by rw [h.2.2, h0, zero_div]
          rw [hdiv0, HahnSeries.orderTop_zero] at h
          exact not_lt_of_ge le_top h.2.1
        have hmul_ord :
            ((t.1 n / s.1 n).orderTop + (s.1 n / t.1 n).orderTop) = (0 : WithTop ℚ) := by
          rw [← HahnSeries.orderTop_mul]
          have h1 : t.1 n / s.1 n * (s.1 n / t.1 n) = 1 := by field_simp [h.1, ht_ne]
          rw [h1, HahnSeries.orderTop_one]
        have hord_st : (s.1 n / t.1 n).orderTop = ((-(qMin n) : ℚ) : WithTop ℚ) := by
          have hord_ts : (t.1 n / s.1 n).orderTop = (qMin n : WithTop ℚ) := by
            rw [← h.2.2]; exact hqMin_eq_pick n h.1 h.2.1
          rw [hord_ts] at hmul_ord
          have hne_top : (s.1 n / t.1 n).orderTop ≠ ⊤ := by
            intro htop
            rw [htop, WithTop.add_top] at hmul_ord
            exact WithTop.top_ne_coe hmul_ord
          rcases WithTop.ne_top_iff_exists.mp hne_top with ⟨r, hr⟩
          rw [← hr, ← WithTop.coe_add] at hmul_ord
          have hr' : qMin n + r = 0 := WithTop.coe_eq_coe.mp hmul_ord
          rw [← hr]; exact congrArg ((↑) : ℚ → WithTop ℚ) (by linarith)
        rw [HahnSeries.orderTop_mul, exK_orderTop_pow, hord_st]
        have hnsmul : ∀ j : ℕ, j • ((-(qMin n) : ℚ) : WithTop ℚ) =
            ((-(j : ℚ) * qMin n : ℚ) : WithTop ℚ) := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            rw [succ_nsmul, ih, ← WithTop.coe_add]; congr 1; push_cast; ring
        rw [hnsmul d]
        have hadd : (((d : ℚ) * qMin n : ℚ) : WithTop ℚ) + ((-(d : ℚ) * qMin n : ℚ) : WithTop ℚ) ≤
            (evalLoc n h.1 x).orderTop + ((-(d : ℚ) * qMin n : ℚ) : WithTop ℚ) :=
          add_le_add (hd n h.1) le_rfl
        have h0 : (((d : ℚ) * qMin n : ℚ) : WithTop ℚ) + ((-(d : ℚ) * qMin n : ℚ) : WithTop ℚ) =
            (0 : WithTop ℚ) := by
          rw [← WithTop.coe_add]; congr 1; ring
        rwa [h0] at hadd
      · rw [HahnSeries.orderTop_zero]; exact le_top
    let at_ (t : ExA) : ExA :=
      ⟨fun n => if h : s.1 n ≠ 0 ∧ ((pickMin n).1 n / s.1 n).orderTop < (0 : WithTop ℚ) ∧
          pickMin n = t then evalLoc n h.1 x * (s.1 n / t.1 n) ^ d else 0,
       ⟨0, fun n => by simpa using hat_ord t n⟩⟩
    have hat : ∀ t ∈ F, at_ t ∈ exA₀ := fun t _ => hat_ord t
    have hx_eq : x = locMap a₀ +
        ∑ t ∈ F, locMap (at_ t) * (locMap t * IsLocalization.Away.invSelf s) ^ d := by
      refine evalLoc_injective _ _ fun n hs => ?_
      rw [map_add, evalLoc_algebraMap, map_sum]
      by_cases hlt : ((pickMin n).1 n / s.1 n).orderTop < (0 : WithTop ℚ)
      · have ha₀0 : a₀.1 n = 0 := by dsimp [a₀]; rw [dif_neg (fun h => h.2 hlt)]
        rw [ha₀0, zero_add]
        rw [Finset.sum_eq_single (pickMin n)]
        · rw [map_mul, map_pow, map_mul, evalLoc_algebraMap, evalLoc_algebraMap, evalLoc_invSelf,
            ← div_eq_mul_inv]
          dsimp [at_]
          rw [dif_pos ⟨hs, hlt, rfl⟩]
          have hp_ne : (pickMin n).1 n ≠ 0 := by
            intro h0
            have hdiv0 : (pickMin n).1 n / s.1 n = 0 := by rw [h0, zero_div]
            rw [hdiv0, HahnSeries.orderTop_zero] at hlt
            exact not_lt_of_ge le_top hlt
          rw [mul_assoc, ← mul_pow]
          have h1 : s.1 n / (pickMin n).1 n * ((pickMin n).1 n / s.1 n) = 1 := by
            field_simp [hs, hp_ne]
          rw [h1, one_pow, mul_one]
        · intro t _ hne
          rw [map_mul, evalLoc_algebraMap]
          dsimp [at_]
          rw [dif_neg (fun h => hne h.2.2.symm), zero_mul]
        · intro h; exact (h (hpick_mem n)).elim
      · have ha₀x : a₀.1 n = evalLoc n hs x := by dsimp [a₀]; rw [dif_pos ⟨hs, hlt⟩]
        rw [ha₀x]
        have hsum0 : (∑ t ∈ F, evalLoc n hs
            (locMap (at_ t) * (locMap t * IsLocalization.Away.invSelf s) ^ d)) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [map_mul, evalLoc_algebraMap]
          dsimp [at_]
          rw [dif_neg (fun h => hlt h.2.1), zero_mul]
        rw [hsum0, add_zero]
    rw [hx_eq]
    refine DL.R₀.add_mem (Subring.subset_closure (Or.inl ⟨a₀, ha₀, rfl⟩)) ?_
    refine DL.R₀.sum_mem fun t ht => DL.R₀.mul_mem
      (Subring.subset_closure (Or.inl ⟨at_ t, hat t ht, rfl⟩))
      (DL.R₀.pow_mem (Subring.subset_closure (Or.inr ⟨t, hT.mem_toFinset.mp ht, rfl⟩)) d)

/-- Every canonical rational localization `Completion (ratLocPreData exDA T s hspan)` of `ExA` is
uniform (via `y^2 ∈ DB.R₀ → y ∈ DB.R₀` in characteristic 2). -/
lemma exA_canonical_completion_isUniform (T : Set ExA) (s : ExA) (hT : T.Finite)
    (hspan : Ideal.span T = ⊤) :
    let DL := ratLocPreData exDA T s hspan
    let DB := TateCompletion.completionData DL
    @IsUniform (TateCompletion.Completion DL) _ DB.topology := by
  classical
  let DL := ratLocPreData exDA T s hspan
  let L := Localization.Away s
  let B := TateCompletion.Completion DL
  let DB := TateCompletion.completionData DL
  let _ : TopologicalSpace B := DB.topology
  let ι : L →+* B := TateCompletion.toCompletion DL
  rcases exA_mem_DL_R₀_iff T s hT hspan with ⟨qMin, hqMin_le0, _, hmem_iff⟩
  -- Step 1: x^2 ∈ DL.R₀ → x ∈ DL.R₀
  have hsq_L : ∀ x : L, x ^ 2 ∈ DL.R₀ → x ∈ DL.R₀ := by
    intro x hx2
    rcases (hmem_iff (x ^ 2)).mp hx2 with ⟨d, hd⟩
    refine (hmem_iff x).mpr ⟨d, fun n hs => ?_⟩
    have h1 := hd n hs
    rw [map_pow, exK_orderTop_pow, two_nsmul] at h1
    by_cases hz : evalLoc n hs x = 0
    · rw [hz, HahnSeries.orderTop_zero]; exact le_top
    · rcases WithTop.ne_top_iff_exists.mp (mt HahnSeries.orderTop_eq_top.mp hz) with ⟨r, hr⟩
      rw [← hr, ← WithTop.coe_add] at h1
      have hle : (d : ℚ) * qMin n ≤ r + r := WithTop.coe_le_coe.mp h1
      rw [← hr]
      refine WithTop.coe_le_coe.mpr ?_
      have hnonpos : (d : ℚ) * qMin n ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (hqMin_le0 n)
      linarith
  -- Step 2: Char 2 on B (every y : B satisfies y + y = 0, hence (a - b)^2 = a^2 + b^2)
  have hchar2_B : ∀ y : B, y + y = 0 := by
    have h2A : (2 : ExA) = 0 := by
      have := exA_charP_two.cast_eq_zero_iff 2
      simpa using this.mpr dvd_rfl
    have h2B : (2 : B) = 0 := by
      have := congrArg (ι.comp (algebraMap ExA L)) h2A
      simpa only [map_ofNat, map_zero] using this
    intro y
    calc y + y = (2 : B) * y := by ring
      _ = 0 := by rw [h2B, zero_mul]
  -- Step 3: y^2 ∈ DB.R₀ → y ∈ DB.R₀
  have hsq_B : ∀ y : B, y ^ 2 ∈ DB.R₀ → y ∈ DB.R₀ := by
    intro y hy2
    rcases TateCompletion.mkCompletion_surjective DL y with ⟨seq, hseq⟩
    rcases TateCompletion.exists_approx_of_mk DL seq 0 with ⟨x, hx⟩
    rw [hseq] at hx
    have he : y - ι x ∈ DB.R₀ := (DB.mem_grp_zero_iff _).mp hx
    have hix2 : ι (x ^ 2) ∈ DB.R₀ := by
      have heq : ι (x ^ 2) = y ^ 2 + (y - ι x) ^ 2 := by
        rw [map_pow]
        have hsub : y ^ 2 + (y - ι x) ^ 2 - (ι x) ^ 2 = (y - ι x) * (y + y) := by ring
        rw [hchar2_B y, mul_zero] at hsub
        exact (sub_eq_zero.mp hsub).symm
      rw [heq]
      exact DB.R₀.add_mem hy2 (DB.R₀.pow_mem he 2)
    have hx2 : x ^ 2 ∈ DL.R₀ :=
      (DL.mem_grp_zero_iff _).mp
        ((TateCompletion.toCompletion_mem_grp_iff DL 0 (x ^ 2)).mp
          ((DB.mem_grp_zero_iff _).mpr hix2))
    have hx_R₀ : x ∈ DL.R₀ := hsq_L x hx2
    have hix_R₀ : ι x ∈ DB.R₀ :=
      (DB.mem_grp_zero_iff _).mp
        ((TateCompletion.toCompletion_mem_grp_iff DL 0 x).mpr ((DL.mem_grp_zero_iff _).mpr hx_R₀))
    have hy_eq : y = ι x + (y - ι x) := by ring
    rw [hy_eq]
    exact DB.R₀.add_mem hix_R₀ he
  have hpow2_B : ∀ (j : ℕ) (z : B), z ^ (2 ^ j) ∈ DB.R₀ → z ∈ DB.R₀ := by
    intro j
    induction j with
    | zero => intro z hz; simpa using hz
    | succ j ih =>
      intro z hz
      apply ih z
      apply hsq_B
      rwa [← pow_mul, ← pow_succ]
  -- Step 4: (DB.ϖ : B) * (powerBoundedSet B) ⊆ DB.R₀, hence IsUniform B!
  dsimp only
  change IsBounded (powerBoundedSet B)
  rw [isBounded_iff_of_basis DB DB.hasBasis_nhds_zero]
  refine ⟨1, fun y hy => ?_⟩
  rcases (mem_powerBoundedSet_iff_of_basis DB DB.hasBasis_nhds_zero y).mp hy with ⟨M, hM⟩
  have hM_le : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
  have hpow_mem : ((DB.ϖ : B) * y) ^ (2 ^ M) ∈ DB.R₀ := by
    have heq : ((DB.ϖ : B) * y) ^ (2 ^ M) =
        (DB.ϖ : B) ^ (2 ^ M - M) * ((DB.ϖ : B) ^ M * y ^ (2 ^ M)) := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hM_le]
    rw [heq]
    exact DB.R₀.mul_mem (DB.R₀.pow_mem DB.ϖ_mem _) (hM (2 ^ M))
  simpa using hpow2_B M ((DB.ϖ : B) * y) hpow_mem

/-- `ExA` is stably uniform (for EVERY ring of integral elements `Aplus` and EVERY rational
localization `(B, Bplus, φ)`). -/
lemma exA_isStablyUniform : @IsStablyUniform ExA _ exDA.topology := by
  let _ : TopologicalSpace ExA := exDA.topology
  intro Aplus hAplus T s hT hspan B _ _ Bplus φ hlocB
  rcases exists_tateData_le_Aplus exDA.isTateRing Aplus hAplus with ⟨D, hDR₀_le, hbasD⟩
  -- Compare DL = ratLocPreData D T s hspan with DL_ex = ratLocPreData exDA T s hspan
  let L := Localization.Away s
  let locMap : ExA →+* L := algebraMap ExA L
  let DL := ratLocPreData D T s hspan
  let DL_ex := ratLocPreData exDA T s hspan
  have hD_le_exA₀ : D.R₀ ≤ exA₀ := fun a ha => by
    have hpb : a ∈ powerBoundedSet ExA := hAplus.2.1 (hDR₀_le ha)
    rwa [← exA₀_eq_powerBoundedSet] at hpb
  have hDL_le : DL.R₀ ≤ DL_ex.R₀ := by
    change Subring.closure _ ≤ _
    rw [Subring.closure_le]
    rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact Subring.subset_closure (Or.inl ⟨a, hD_le_exA₀ ha, rfl⟩)
    · exact Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩)
  -- Since D.R₀ is open in ExA, ∃ c₀, exDA.grp c₀ ⊆ D.R₀
  rcases exDA.hasBasis_nhds_zero.mem_iff.mp (hbasD.mem_of_mem (i := 0) trivial) with ⟨c₀, _, hc₀⟩
  have hDL_ex_bd : ∀ y ∈ DL_ex.R₀, locMap ((exT : ExA) ^ c₀) * y ∈ DL.R₀ := by
    let S : Subring L :=
      { carrier := {y : L | ∃ (p : ℕ) (a : Fin p → ExA) (m : Fin p → L),
          (∀ l, a l ∈ exA₀) ∧ (∀ l, m l ∈ DL.R₀) ∧ y = ∑ l : Fin p, locMap (a l) * m l}
        zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0, by simp⟩
        one_mem' := ⟨1, fun _ => 1, fun _ => 1,
          fun _ => exA₀.one_mem, fun _ => DL.R₀.one_mem, by simp⟩
        neg_mem' := by
          rintro _ ⟨p, a, m, ha, hm, rfl⟩
          refine ⟨p, fun l => -a l, m, fun l => exA₀.neg_mem (ha l), hm, ?_⟩
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => by rw [map_neg]; ring
        add_mem' := by
          rintro _ _ ⟨p₁, a₁, m₁, ha₁, hm₁, rfl⟩ ⟨p₂, a₂, m₂, ha₂, hm₂, rfl⟩
          refine ⟨p₁ + p₂, Fin.append a₁ a₂, Fin.append m₁ m₂,
            fun l => Fin.addCases (fun i => by simpa using ha₁ i) (fun i => by simpa using ha₂ i) l,
            fun l => Fin.addCases (fun i => by simpa using hm₁ i) (fun i => by simpa using hm₂ i) l,
            ?_⟩
          rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
        mul_mem' := by
          rintro _ _ ⟨p₁, a₁, m₁, ha₁, hm₁, rfl⟩ ⟨p₂, a₂, m₂, ha₂, hm₂, rfl⟩
          let eqv := finProdFinEquiv (m := p₁) (n := p₂)
          refine ⟨p₁ * p₂, fun l => a₁ (eqv.symm l).1 * a₂ (eqv.symm l).2,
            fun l => m₁ (eqv.symm l).1 * m₂ (eqv.symm l).2,
            fun l => exA₀.mul_mem (ha₁ _) (ha₂ _),
            fun l => DL.R₀.mul_mem (hm₁ _) (hm₂ _), ?_⟩
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine (Equiv.sum_comp eqv.symm _).symm.trans ?_
          refine Finset.sum_congr rfl fun l _ => by rw [map_mul]; ring }
    have hleS : DL_ex.R₀ ≤ S := by
      change Subring.closure _ ≤ S
      rw [Subring.closure_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨1, fun _ => a, fun _ => 1, fun _ => ha, fun _ => DL.R₀.one_mem, ?_⟩
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]; rfl
      · refine ⟨1, fun _ => 1, fun _ => locMap t * IsLocalization.Away.invSelf s,
          fun _ => exA₀.one_mem, fun _ => Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩), ?_⟩
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_one, one_mul]
        rfl
    intro y hy
    rcases hleS hy with ⟨p, a, m, ha, hm, rfl⟩
    rw [Finset.mul_sum]
    refine DL.R₀.sum_mem fun l _ => ?_
    rw [← mul_assoc, ← map_mul]
    have hmemD : (exT : ExA) ^ c₀ * a l ∈ D.R₀ :=
      (D.mem_grp_zero_iff _).mp (hc₀ ⟨a l, ha l, rfl⟩)
    exact DL.R₀.mul_mem (Subring.subset_closure (Or.inl ⟨_, hmemD, rfl⟩)) (hm l)
  -- Compare pseudo-uniformizers D.ϖ and exT
  rcases continuous_hom_tate_bounds D hbasD exDA exDA.hasBasis_nhds_zero
      (RingHom.id ExA) continuous_id
    with ⟨_, hnilp_D⟩
  rcases continuous_hom_tate_bounds exDA exDA.hasBasis_nhds_zero D hbasD
      (RingHom.id ExA) continuous_id
    with ⟨_, hnilp_ex⟩
  -- Continuity helper for ring homs between two TateData topologies
  have hcont_tate : ∀ {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
      (D₁ : TateData R₁) (D₂ : TateData R₂) (g : R₁ →+* R₂),
      (∀ k : ℕ, ∃ m : ℕ, ∀ z ∈ D₁.grp m, g z ∈ D₂.grp k) →
      @Continuous R₁ R₂ D₁.topology D₂.topology g := by
    intro R₁ R₂ _ _ D₁ D₂ g hg
    let _ : TopologicalSpace R₁ := D₁.topology
    let _ : TopologicalSpace R₂ := D₂.topology
    have _ : IsTopologicalRing R₁ := D₁.isTopologicalRing
    have _ : IsTopologicalRing R₂ := D₂.isTopologicalRing
    refine continuous_of_continuousAt_zero g.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, D₂.hasBasis_nhds_zero.tendsto_right_iff]
    intro k _
    rcases hg k with ⟨m, hm⟩
    filter_upwards [D₁.hasBasis_nhds_zero.mem_of_mem (i := m) trivial] with z hz
    exact hm z hz
  -- Continuity of id : L → L between DL.topology and DL_ex.topology in both directions!
  have hid1 : @Continuous L L DL.topology DL_ex.topology (RingHom.id L) := by
    refine hcont_tate DL DL_ex (RingHom.id L) fun k => ?_
    rcases hnilp_D k with ⟨m, hm⟩
    refine ⟨m, fun y hy => ?_⟩
    rcases hy with ⟨z, hz, rfl⟩
    rcases hm with ⟨a, ha, ha_eq⟩
    refine ⟨locMap a * z,
      DL_ex.R₀.mul_mem (Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)) (hDL_le hz), ?_⟩
    change locMap (D.ϖ : ExA) ^ m * z = locMap (exT : ExA) ^ k * (locMap a * z)
    have ha_eq' : (D.ϖ : ExA) ^ m = (exT : ExA) ^ k * a := ha_eq
    rw [← map_pow, ha_eq', map_mul, map_pow, mul_assoc]
  have hid2 : @Continuous L L DL_ex.topology DL.topology (RingHom.id L) := by
    refine hcont_tate DL_ex DL (RingHom.id L) fun k => ?_
    rcases hnilp_ex k with ⟨m, hm⟩
    refine ⟨m + c₀, fun y hy => ?_⟩
    rcases hy with ⟨z, hz, rfl⟩
    rcases hm with ⟨a, ha, ha_eq⟩
    refine ⟨locMap a * (locMap ((exT : ExA) ^ c₀) * z),
      DL.R₀.mul_mem (Subring.subset_closure (Or.inl ⟨a, ha, rfl⟩)) (hDL_ex_bd z hz), ?_⟩
    change locMap (exT : ExA) ^ (m + c₀) * z =
      locMap (D.ϖ : ExA) ^ k * (locMap a * (locMap ((exT : ExA) ^ c₀) * z))
    have ha_eq' : (exT : ExA) ^ m = (D.ϖ : ExA) ^ k * a := ha_eq
    rw [pow_add, ← map_pow, ← map_pow, ha_eq', map_mul, map_pow, mul_assoc, mul_assoc]
  -- Build continuous ring equivalence between Completion DL and Completion DL_ex!
  let B₁ := TateCompletion.Completion DL
  let DB₁ := TateCompletion.completionData DL
  let B₂ := TateCompletion.Completion DL_ex
  let DB₂ := TateCompletion.completionData DL_ex
  let _ : TopologicalSpace B₁ := DB₁.topology
  let _ : TopologicalSpace B₂ := DB₂.topology
  rcases TateCompletion.universal_property DL (TateCompletion.isCompleteTateRing DL_ex)
    (TateCompletion.toCompletion DL_ex)
    (@Continuous.comp L L B₂ DL.topology DL_ex.topology DB₂.topology _ _
      (TateCompletion.toCompletion_continuous DL_ex) hid1) with ⟨f₁₂, ⟨hf₁₂_cont, hf₁₂_comp⟩, _⟩
  rcases TateCompletion.universal_property DL_ex (TateCompletion.isCompleteTateRing DL)
    (TateCompletion.toCompletion DL)
    (@Continuous.comp L L B₁ DL_ex.topology DL.topology DB₁.topology _ _
      (TateCompletion.toCompletion_continuous DL) hid2) with ⟨f₂₁, ⟨hf₂₁_cont, hf₂₁_comp⟩, _⟩
  have h21_12 : f₂₁.comp f₁₂ = RingHom.id B₁ := by
    rcases TateCompletion.universal_property DL (TateCompletion.isCompleteTateRing DL)
        (TateCompletion.toCompletion DL) (TateCompletion.toCompletion_continuous DL) with
      ⟨_, _, huniq⟩
    have h1 := huniq (f₂₁.comp f₁₂) ⟨hf₂₁_cont.comp hf₁₂_cont, by
      rw [RingHom.comp_assoc, hf₁₂_comp, hf₂₁_comp]⟩
    have h2 := huniq (RingHom.id B₁) ⟨continuous_id, RingHom.id_comp _⟩
    exact h1.trans h2.symm
  have h12_21 : f₁₂.comp f₂₁ = RingHom.id B₂ := by
    rcases TateCompletion.universal_property DL_ex (TateCompletion.isCompleteTateRing DL_ex)
        (TateCompletion.toCompletion DL_ex) (TateCompletion.toCompletion_continuous DL_ex) with
      ⟨_, _, huniq⟩
    have h1 := huniq (f₁₂.comp f₂₁) ⟨hf₁₂_cont.comp hf₂₁_cont, by
      rw [RingHom.comp_assoc, hf₂₁_comp, hf₁₂_comp]⟩
    have h2 := huniq (RingHom.id B₂) ⟨continuous_id, RingHom.id_comp _⟩
    exact h1.trans h2.symm
  let e₁₂ : B₂ ≃+* B₁ := RingEquiv.ofRingHom f₂₁ f₁₂ h21_12 h12_21
  have hunifB₁ : IsUniform B₁ :=
    isUniform_of_equiv e₁₂ hf₂₁_cont hf₁₂_cont (exA_canonical_completion_isUniform T s hT hspan)
  -- Transfer from B₁ to B via canonical_isRationalLoc + isRationalLoc_equiv!
  have hlocB₁ := canonical_isRationalLoc exDA.isTateRing Aplus hAplus D hDR₀_le hbasD T s hT hspan
  rcases isRationalLoc_equiv hlocB₁ hlocB with ⟨eB, heB_cont, heB_scont, _, _, _, _⟩
  exact isUniform_of_equiv eB heB_cont heB_scont hunifB₁

/-- `ExA` is sheafy by Buzzard-Verberkmoes Theorem 7. -/
lemma exA_isSheafy : @IsSheafy ExA _ exDA.topology := by
  let _ : TopologicalSpace ExA := exDA.topology
  exact stably_uniform_implies_sheafy exDA.isTateRing exA_isStablyUniform

/-- The concrete witness proving `OMA.S_mo_344770.main`:
`ExA` is complete, sheafy, perfect of characteristic 2, with `A⁺ = A° = exA₀`, and its rational
localization `(B, B⁺)` at `T = {1}`, `s n = t^{1 / 2^(n+1)}` satisfies `B⁺ ≠ B°` via
`z n = t^{-1 / 2^(n/2 + 1)} ∈ B° \ B⁺`. -/
lemma exA_counterexample :
    ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A) (p : ℕ)
      (Aplus : Subring A) (T : Set A) (s : A)
      (B : Type) (_ : CommRing B) (_ : TopologicalSpace B)
      (Bplus : Subring B) (φ : A →+* B),
      IsCompleteTateRing A ∧
      IsSheafy A ∧
      Nat.Prime p ∧ CharP A p ∧ PerfectRing A p ∧
      (Aplus : Set A) = powerBoundedSet A ∧
      IsRingOfIntegralElements A Aplus ∧
      T.Finite ∧ Ideal.span T = ⊤ ∧
      IsRationalLoc A Aplus T s B Bplus φ ∧
      (Bplus : Set B) ≠ powerBoundedSet B := by
  classical
  let _ : TopologicalSpace ExA := exDA.topology
  let s : ExA :=
    ⟨fun n => HahnSeries.single (1 / (2 : ℚ) ^ (n + 1)) (1 : ZMod 2),
     ⟨0, fun n => by
      rw [HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
      exact WithTop.coe_le_coe.mpr (by positivity)⟩⟩
  have hs_ne : ∀ n : ℕ, s.1 n ≠ 0 := fun n h0 => by
    have h1 := congrArg (fun x : ExK => x.coeff (1 / (2 : ℚ) ^ (n + 1))) h0
    simp [s] at h1
  let T : Set ExA := {1}
  have hT_fin : T.Finite := Set.finite_singleton 1
  have hT_span : Ideal.span T = ⊤ := Ideal.span_singleton_one
  let L := Localization.Away s
  let locMap : ExA →+* L := algebraMap ExA L
  let DL : TateData L := ratLocPreData exDA T s hT_span
  let B := TateCompletion.Completion DL
  let DB : TateData B := TateCompletion.completionData DL
  let _ : TopologicalSpace B := DB.topology
  let ι : L →+* B := TateCompletion.toCompletion DL
  let φ : ExA →+* B := ι.comp locMap
  let Rplus : Subring L :=
    Subring.closure (locMap '' (exA₀ : Set ExA) ∪
      (fun t => locMap t * IsLocalization.Away.invSelf s) '' T)
  let Splus : Subring B := DB.R₀ ⊔ Subring.map ι Rplus
  let Bplus : Subring B := integralClosureSubring Splus
  have hlocB : IsRationalLoc ExA exA₀ T s B Bplus φ :=
    canonical_isRationalLoc exDA.isTateRing exA₀ exA₀_isRingOfIntegralElements
      exDA le_rfl exDA.hasBasis_nhds_zero T s hT_fin hT_span
  -- Since Aplus = exA₀ = exDA.R₀, Rplus = DL.R₀ and Splus = DB.R₀!
  have hSplus_eq : Splus = DB.R₀ := by
    refine le_antisymm (sup_le le_rfl ?_) le_sup_left
    rintro _ ⟨y, hy, rfl⟩
    exact (DB.mem_grp_zero_iff _).mp
      ((TateCompletion.toCompletion_mem_grp_iff DL 0 y).mpr ((DL.mem_grp_zero_iff _).mpr hy))
  -- Exact qMin for T = {1}, s n = t^{1 / 2^(n+1)}: qMin n = -1 / 2^(n+1)
  rcases exA_mem_DL_R₀_iff T s hT_fin hT_span with ⟨qMin, _, hqMin_props, hmem_iff⟩
  have hqMin_val : ∀ n : ℕ, qMin n = -(1 / (2 : ℚ) ^ (n + 1)) := by
    intro n
    have hdiv : ((1 : ExA).1 n / s.1 n).orderTop =
        ((-(1 / (2 : ℚ) ^ (n + 1)) : ℚ) : WithTop ℚ) := by
      have h1 : (1 : ExK) / s.1 n = HahnSeries.single (-(1 / (2 : ℚ) ^ (n + 1))) (1 : ZMod 2) := by
        rw [div_eq_iff (hs_ne n)]
        dsimp [s]
        rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
        rfl
      change ((1 : ExK) / s.1 n).orderTop = _
      rw [h1, HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
    have hneg : ((1 : ExA).1 n / s.1 n).orderTop < (0 : WithTop ℚ) := by
      rw [hdiv]
      refine WithTop.coe_lt_coe.mpr ?_
      have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ (n + 1) := by positivity
      linarith
    rcases (hqMin_props n (hs_ne n)).2.2 1 (Set.mem_singleton 1) hneg with ⟨t₀, ht₀, ht₀_eq⟩
    rcases Set.mem_singleton_iff.mp ht₀ with rfl
    rw [hdiv] at ht₀_eq
    exact (WithTop.coe_eq_coe.mp ht₀_eq).symm
  -- Define z n = t^{-1 / 2^(n/2 + 1)} ∈ ExA
  let z : ExA :=
    ⟨fun n => HahnSeries.single (-(1 / (2 : ℚ) ^ (n / 2 + 1))) (1 : ZMod 2),
     ⟨1, fun n => by
      rw [HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
      refine WithTop.coe_le_coe.mpr ?_
      have hge1 : (1 : ℚ) ≤ (2 : ℚ) ^ (n / 2 + 1) := one_le_pow₀ (by norm_num)
      have hle1 : 1 / (2 : ℚ) ^ (n / 2 + 1) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
      linarith⟩⟩
  -- Step A: (DB.ϖ : B) * (φ z) ^ M ∈ DB.R₀ for ALL M : ℕ, hence φ z ∈ powerBoundedSet B!
  have hz_pow_mem : ∀ M : ℕ, (DB.ϖ : B) * (φ z) ^ M ∈ DB.R₀ := by
    intro M
    have hL_mem : (DL.ϖ : L) * (locMap z) ^ M ∈ DL.R₀ := by
      rw [hmem_iff]
      refine ⟨M * 2 ^ (2 * M + 1), fun n hs => ?_⟩
      rw [hqMin_val n]
      change ((((M * 2 ^ (2 * M + 1) : ℕ) : ℚ) * -(1 / (2 : ℚ) ^ (n + 1)) : ℚ) : WithTop ℚ) ≤
        (evalLoc n hs (locMap (exT : ExA) * (locMap z) ^ M)).orderTop
      rw [map_mul, map_pow, evalLoc_algebraMap, evalLoc_algebraMap,
        HahnSeries.orderTop_mul, exK_orderTop_pow]
      change ((((M * 2 ^ (2 * M + 1) : ℕ) : ℚ) * -(1 / (2 : ℚ) ^ (n + 1)) : ℚ) : WithTop ℚ) ≤
        exTK.orderTop + M • (HahnSeries.single (-(1 / (2 : ℚ) ^ (n / 2 + 1))) (1 : ZMod 2)).orderTop
      rw [exTK, HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0),
        HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
      have hnsmul : ∀ j : ℕ, j • ((-(1 / (2 : ℚ) ^ (n / 2 + 1)) : ℚ) : WithTop ℚ) =
          (((j : ℚ) * -(1 / (2 : ℚ) ^ (n / 2 + 1)) : ℚ) : WithTop ℚ) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [succ_nsmul, ih, ← WithTop.coe_add]; congr 1; push_cast; ring
      rw [hnsmul M, ← WithTop.coe_add]
      refine WithTop.coe_le_coe.mpr ?_
      by_cases hn : 2 * M ≤ n
      · have hhalf : M + 1 ≤ n / 2 + 1 := by omega
        have hpow_ge : (2 : ℚ) ^ (M + 1) ≤ (2 : ℚ) ^ (n / 2 + 1) :=
          pow_le_pow_right₀ (by norm_num) hhalf
        have hM_le : (M : ℚ) ≤ (2 : ℚ) ^ (M + 1) := by
          have : M ≤ 2 ^ (M + 1) :=
            le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))
          exact_mod_cast this
        have hle1 : (M : ℚ) / (2 : ℚ) ^ (n / 2 + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (hM_le.trans hpow_ge)
        have hnonpos : ((M * 2 ^ (2 * M + 1) : ℕ) : ℚ) * -(1 / (2 : ℚ) ^ (n + 1)) ≤ 0 := by
          have h1 : (0 : ℚ) ≤ ((M * 2 ^ (2 * M + 1) : ℕ) : ℚ) := Nat.cast_nonneg _
          have h2 : -(1 / (2 : ℚ) ^ (n + 1)) ≤ 0 := by
            have : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (n + 1) := by positivity
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos h1 h2
        have hge0 : (0 : ℚ) ≤ 1 + (M : ℚ) * -(1 / (2 : ℚ) ^ (n / 2 + 1)) := by
          have heq : (M : ℚ) * -(1 / (2 : ℚ) ^ (n / 2 + 1)) =
              -((M : ℚ) / (2 : ℚ) ^ (n / 2 + 1)) := by ring
          linarith
        exact hnonpos.trans hge0
      · have hle_exp : n + 1 ≤ 2 * M + 1 := by omega
        have hpow_le : (2 : ℚ) ^ (n + 1) ≤ (2 : ℚ) ^ (2 * M + 1) :=
          pow_le_pow_right₀ (by norm_num) hle_exp
        have hge1 : (1 : ℚ) ≤ (2 : ℚ) ^ (2 * M + 1) / (2 : ℚ) ^ (n + 1) :=
          (one_le_div (by positivity)).mpr hpow_le
        have hge1' : (1 : ℚ) ≤ (2 : ℚ) ^ (n / 2 + 1) := one_le_pow₀ (by norm_num)
        have hleM : (M : ℚ) / (2 : ℚ) ^ (n / 2 + 1) ≤ (M : ℚ) :=
          div_le_self (Nat.cast_nonneg M) hge1'
        have hM_le_big : (M : ℚ) ≤ (M : ℚ) * ((2 : ℚ) ^ (2 * M + 1) / (2 : ℚ) ^ (n + 1)) := by
          nlinarith [Nat.cast_nonneg (α := ℚ) M]
        have hcast : ((M * 2 ^ (2 * M + 1) : ℕ) : ℚ) * -(1 / (2 : ℚ) ^ (n + 1)) =
            -((M : ℚ) * ((2 : ℚ) ^ (2 * M + 1) / (2 : ℚ) ^ (n + 1))) := by
          push_cast; ring
        have hrhs : (M : ℚ) * -(1 / (2 : ℚ) ^ (n / 2 + 1)) =
            -((M : ℚ) / (2 : ℚ) ^ (n / 2 + 1)) := by ring
        linarith
    have hB_mem : ι ((DL.ϖ : L) * (locMap z) ^ M) ∈ DB.R₀ :=
      (DB.mem_grp_zero_iff _).mp
        ((TateCompletion.toCompletion_mem_grp_iff DL 0 _).mpr ((DL.mem_grp_zero_iff _).mpr hL_mem))
    simpa [DB, TateCompletion.completionData, TateCompletion.ϖHat_val, map_mul, map_pow, φ]
      using hB_mem
  have hz_pb : φ z ∈ powerBoundedSet B := by
    rw [mem_powerBoundedSet_iff_of_basis DB DB.hasBasis_nhds_zero]
    exact ⟨1, fun M => by simpa using hz_pow_mem M⟩
  -- Step B: φ z ∉ Bplus (ultrametric contradiction at coordinate n = 2 * (d + 2))!
  have hz_not_Bplus : φ z ∉ Bplus := by
    intro hmem
    have hmem_ic : φ z ∈ integralClosureSubring DB.R₀ := by
      have : Bplus = integralClosureSubring DB.R₀ := by dsimp [Bplus]; rw [hSplus_eq]
      rwa [← this]
    rcases mem_integralClosureSubring_exists_rel DB.R₀ hmem_ic with
      h10 | ⟨deg, b, hdeg_pos, hb, hrel_B⟩
    · -- Show (1 : B) ≠ 0!
      have h1_grp : (1 : B) ∈ DB.grp 1 := by rw [h10]; exact (DB.grp 1).zero_mem
      have h1_L : (1 : L) ∈ DL.grp 1 :=
        (TateCompletion.toCompletion_mem_grp_iff DL 1 (1 : L)).mp (by simpa using h1_grp)
      rcases h1_L with ⟨w, hw, hw_eq⟩
      rcases (hmem_iff w).mp hw with ⟨dw, hdw⟩
      have hval := congrArg (evalLoc (dw + 1) (hs_ne (dw + 1))) hw_eq
      rw [map_one] at hval
      change (1 : ExK) = evalLoc (dw + 1) (hs_ne (dw + 1)) (locMap (exT : ExA) ^ 1 * w) at hval
      rw [map_mul, pow_one, evalLoc_algebraMap] at hval
      have hord := congrArg HahnSeries.orderTop hval
      rw [HahnSeries.orderTop_one, HahnSeries.orderTop_mul] at hord
      change (0 : WithTop ℚ) =
        exTK.orderTop + (evalLoc (dw + 1) (hs_ne (dw + 1)) w).orderTop at hord
      rw [exTK, HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)] at hord
      have hw_ge := hdw (dw + 1) (hs_ne (dw + 1))
      rw [hqMin_val (dw + 1)] at hw_ge
      have hsum_ge :
          (((1 : ℚ) + (dw : ℚ) * -(1 / (2 : ℚ) ^ (dw + 2)) : ℚ) : WithTop ℚ) ≤ (0 : WithTop ℚ) := by
        rw [hord, WithTop.coe_add]
        exact add_le_add le_rfl hw_ge
      have hle0 : (1 : ℚ) + (dw : ℚ) * -(1 / (2 : ℚ) ^ (dw + 2)) ≤ 0 :=
        WithTop.coe_le_coe.mp hsum_ge
      have hlt : (dw : ℚ) < (2 : ℚ) ^ (dw + 2) := by
        have : dw < 2 ^ (dw + 2) := lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      have hdiv_lt : (dw : ℚ) / (2 : ℚ) ^ (dw + 2) < 1 := (div_lt_one (by positivity)).mpr hlt
      have heq : (dw : ℚ) * -(1 / (2 : ℚ) ^ (dw + 2)) = -((dw : ℚ) / (2 : ℚ) ^ (dw + 2)) := by ring
      linarith
    -- Approximate each b i ∈ DB.R₀ mod DB.grp (deg + 1) by ι (c i) with c i ∈ DL.R₀!
    have happrox : ∀ i : ℕ, ∃ c ∈ DL.R₀, b i - ι c ∈ DB.grp (deg + 1) :=
      fun i => TateCompletion.exists_approx_of_mem_R₀Hat DL (hb i) (deg + 1)
    choose c hc_R₀ hc_diff using happrox
    -- Multiply by (DB.ϖ : B)^deg to land in DB.grp (deg + 1)
    have happrox_sum :
        ι ((DL.ϖ : L) ^ deg * ((locMap z) ^ deg +
          ∑ i ∈ Finset.range deg, c i * (locMap z) ^ i)) ∈ DB.grp (deg + 1) := by
      have hdiff_eq :
          ι ((DL.ϖ : L) ^ deg * ((locMap z) ^ deg +
            ∑ i ∈ Finset.range deg, c i * (locMap z) ^ i)) =
          (DB.ϖ : B) ^ deg * ((φ z) ^ deg + ∑ i ∈ Finset.range deg, b i * (φ z) ^ i) -
          ∑ i ∈ Finset.range deg, (b i - ι (c i)) * ((DB.ϖ : B) ^ deg * (φ z) ^ i) := by
        have hϖB : ι (DL.ϖ : L) = (DB.ϖ : B) := rfl
        have hsum_id : ∀ (S : Finset ℕ),
            (DB.ϖ : B) ^ deg * ∑ i ∈ S, ι (c i * (locMap z) ^ i) =
            (DB.ϖ : B) ^ deg * ∑ i ∈ S, b i * (φ z) ^ i -
              ∑ i ∈ S, (b i - ι (c i)) * ((DB.ϖ : B) ^ deg * (φ z) ^ i) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert k S hk ih =>
            rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk,
              mul_add, mul_add, ih, map_mul, map_pow]
            change (DB.ϖ : B) ^ deg * (ι (c k) * (φ z) ^ k) + _ = _
            ring
        rw [map_mul, map_pow, map_add, map_pow, map_sum, hϖB, mul_add, mul_add, hsum_id]
        change (DB.ϖ : B) ^ deg * (φ z) ^ deg + _ = _
        ring
      rw [hdiff_eq, hrel_B, mul_zero, zero_sub]
      refine (DB.grp (deg + 1)).neg_mem ((DB.grp (deg + 1)).sum_mem fun i _ => ?_)
      rcases hc_diff i with ⟨r, hr, hr_eq⟩
      have hterm_R₀ : (DB.ϖ : B) ^ deg * (φ z) ^ i ∈ DB.R₀ := by
        have heq : (DB.ϖ : B) ^ deg * (φ z) ^ i =
            (DB.ϖ : B) ^ (deg - 1) * ((DB.ϖ : B) * (φ z) ^ i) := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hdeg_pos]
        rw [heq]
        exact DB.R₀.mul_mem (DB.R₀.pow_mem DB.ϖ_mem _) (hz_pow_mem i)
      refine ⟨r * ((DB.ϖ : B) ^ deg * (φ z) ^ i), DB.R₀.mul_mem hr hterm_R₀, ?_⟩
      rw [hr_eq]; ring
    have hL_grp : (DL.ϖ : L) ^ deg * ((locMap z) ^ deg +
        ∑ i ∈ Finset.range deg, c i * (locMap z) ^ i) ∈ DL.grp (deg + 1) :=
      (TateCompletion.toCompletion_mem_grp_iff DL (deg + 1) _).mp happrox_sum
    rcases hL_grp with ⟨w, hw_R₀, hw_eq⟩
    -- Cancel (DL.ϖ : L)^deg (a unit in L) to get (locMap z)^deg = (DL.ϖ) * w - ∑ c i * (locMap z)^i
    have hrel_L : (locMap z) ^ deg =
        (DL.ϖ : L) * w - ∑ i ∈ Finset.range deg, c i * (locMap z) ^ i := by
      have h1 : (locMap z) ^ deg + ∑ i ∈ Finset.range deg, c i * (locMap z) ^ i =
          (DL.ϖ : L) * w := by
        calc (locMap z) ^ deg + ∑ i ∈ Finset.range deg, c i * (locMap z) ^ i
            = (((DL.ϖ⁻¹ : Lˣ) : L) ^ deg * (DL.ϖ : L) ^ deg) *
                ((locMap z) ^ deg + ∑ i ∈ Finset.range deg, c i * (locMap z) ^ i) := by
              rw [← mul_pow, Units.inv_mul, one_pow, one_mul]
          _ = ((DL.ϖ⁻¹ : Lˣ) : L) ^ deg *
                ((DL.ϖ : L) ^ deg *
                  ((locMap z) ^ deg + ∑ i ∈ Finset.range deg, c i * (locMap z) ^ i)) := by
              rw [mul_assoc]
          _ = ((DL.ϖ⁻¹ : Lˣ) : L) ^ deg * ((DL.ϖ : L) ^ (deg + 1) * w) := by rw [hw_eq]
          _ = (((DL.ϖ⁻¹ : Lˣ) : L) ^ deg * (DL.ϖ : L) ^ deg) * ((DL.ϖ : L) * w) := by
              rw [pow_succ]; ring
          _ = (DL.ϖ : L) * w := by rw [← mul_pow, Units.inv_mul, one_pow, one_mul]
      exact eq_sub_of_add_eq h1
    -- Extract uniform degree bound d for w and all c i (i < deg)
    rcases (hmem_iff w).mp hw_R₀ with ⟨dw, hdw⟩
    have hdc_ex : ∀ i : ℕ, ∃ di : ℕ, ∀ (n : ℕ) (hs : s.1 n ≠ 0),
        (((di : ℚ) * qMin n : ℚ) : WithTop ℚ) ≤ (evalLoc n hs (c i)).orderTop :=
      fun i => (hmem_iff (c i)).mp (hc_R₀ i)
    choose dc hdc using hdc_ex
    let d : ℕ := max dw ((Finset.range deg).sup dc)
    let n : ℕ := 2 * (d + 2)
    have hn_half : n / 2 + 1 = d + 3 := by omega
    have hn_succ : n + 1 = 2 * d + 5 := by omega
    -- At coordinate n: orderTop (z_n ^ deg) = -(deg : ℚ) / 2^(d + 3),
    -- while EVERY term on RHS has orderTop STRICTLY GREATER than -(deg : ℚ) / 2^(d + 3)!
    let target : ℚ := -((deg : ℚ) / (2 : ℚ) ^ (d + 3))
    have hzn_ord : (evalLoc n (hs_ne n) ((locMap z) ^ deg)).orderTop = (target : WithTop ℚ) := by
      rw [map_pow, evalLoc_algebraMap, exK_orderTop_pow]
      change deg • (HahnSeries.single (-(1 / (2 : ℚ) ^ (n / 2 + 1))) (1 : ZMod 2)).orderTop = _
      rw [HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0), hn_half]
      have hnsmul : ∀ j : ℕ, j • ((-(1 / (2 : ℚ) ^ (d + 3)) : ℚ) : WithTop ℚ) =
          (((j : ℚ) * -(1 / (2 : ℚ) ^ (d + 3)) : ℚ) : WithTop ℚ) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [succ_nsmul, ih, ← WithTop.coe_add]; congr 1; push_cast; ring
      rw [hnsmul deg]
      exact congrArg ((↑) : ℚ → WithTop ℚ) (by dsimp [target]; ring)
    have hd_lt_pow : (d : ℚ) / (2 : ℚ) ^ (2 * d + 5) < 1 / (2 : ℚ) ^ (d + 3) := by
      have hlt : (d : ℚ) < (2 : ℚ) ^ (d + 2) := by
        have : d < 2 ^ (d + 2) := lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      have hpow : (2 : ℚ) ^ (2 * d + 5) = (2 : ℚ) ^ (d + 2) * (2 : ℚ) ^ (d + 3) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos (by norm_num : (0 : ℚ) < 2) (d + 3)]
    have hw_term_gt : (target : WithTop ℚ) < (evalLoc n (hs_ne n) ((DL.ϖ : L) * w)).orderTop := by
      change (target : WithTop ℚ) < (evalLoc n (hs_ne n) (locMap (exT : ExA) * w)).orderTop
      rw [map_mul, evalLoc_algebraMap, HahnSeries.orderTop_mul]
      change (target : WithTop ℚ) < exTK.orderTop + (evalLoc n (hs_ne n) w).orderTop
      rw [exTK, HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0)]
      have hdw_n := hdw n (hs_ne n)
      rw [hqMin_val n, hn_succ] at hdw_n
      have hd_ge : (dw : ℚ) ≤ (d : ℚ) := by exact_mod_cast le_max_left dw _
      have hw_ge : ((-((d : ℚ) / (2 : ℚ) ^ (2 * d + 5)) : ℚ) : WithTop ℚ) ≤
          (evalLoc n (hs_ne n) w).orderTop := by
        refine le_trans ?_ hdw_n
        refine WithTop.coe_le_coe.mpr ?_
        have h1 : (dw : ℚ) * -(1 / (2 : ℚ) ^ (2 * d + 5)) =
            -((dw : ℚ) / (2 : ℚ) ^ (2 * d + 5)) := by ring
        rw [h1]
        have h2 : (dw : ℚ) / (2 : ℚ) ^ (2 * d + 5) ≤ (d : ℚ) / (2 : ℚ) ^ (2 * d + 5) :=
          div_le_div_of_nonneg_right hd_ge (by positivity)
        linarith
      refine lt_of_lt_of_le ?_ (add_le_add le_rfl hw_ge)
      rw [← WithTop.coe_add]
      refine WithTop.coe_lt_coe.mpr ?_
      have ht_neg : target < 0 := by
        dsimp [target]
        have hpos : (0 : ℚ) < (deg : ℚ) := by exact_mod_cast hdeg_pos
        have hdiv : (0 : ℚ) < (deg : ℚ) / (2 : ℚ) ^ (d + 3) := div_pos hpos (by positivity)
        linarith
      have hlt1 : (d : ℚ) / (2 : ℚ) ^ (2 * d + 5) < 1 := lt_trans hd_lt_pow
        ((div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega)))
      linarith
    have hc_term_gt : ∀ i ∈ Finset.range deg,
        (target : WithTop ℚ) < (evalLoc n (hs_ne n) (c i * (locMap z) ^ i)).orderTop := by
      intro i hi
      have hi_lt : i < deg := Finset.mem_range.mp hi
      rw [map_mul, map_pow, evalLoc_algebraMap, HahnSeries.orderTop_mul, exK_orderTop_pow]
      have hdci_le : (dc i : ℚ) ≤ (d : ℚ) := by
        have h1 : dc i ≤ (Finset.range deg).sup dc := Finset.le_sup hi
        exact_mod_cast le_trans h1 (le_max_right dw _)
      have hci_n := hdc i n (hs_ne n)
      rw [hqMin_val n, hn_succ] at hci_n
      have hci_ge : ((-((d : ℚ) / (2 : ℚ) ^ (2 * d + 5)) : ℚ) : WithTop ℚ) ≤
          (evalLoc n (hs_ne n) (c i)).orderTop := by
        refine le_trans ?_ hci_n
        refine WithTop.coe_le_coe.mpr ?_
        have h1 : (dc i : ℚ) * -(1 / (2 : ℚ) ^ (2 * d + 5)) =
            -((dc i : ℚ) / (2 : ℚ) ^ (2 * d + 5)) := by ring
        rw [h1]
        have h2 : (dc i : ℚ) / (2 : ℚ) ^ (2 * d + 5) ≤ (d : ℚ) / (2 : ℚ) ^ (2 * d + 5) :=
          div_le_div_of_nonneg_right hdci_le (by positivity)
        linarith
      have hzi_ord : i • (z.1 n).orderTop = ((-((i : ℚ) / (2 : ℚ) ^ (d + 3)) : ℚ) : WithTop ℚ) := by
        change i • (HahnSeries.single (-(1 / (2 : ℚ) ^ (n / 2 + 1))) (1 : ZMod 2)).orderTop = _
        rw [HahnSeries.orderTop_single (one_ne_zero : (1 : ZMod 2) ≠ 0), hn_half]
        have hnsmul : ∀ j : ℕ, j • ((-(1 / (2 : ℚ) ^ (d + 3)) : ℚ) : WithTop ℚ) =
            (((j : ℚ) * -(1 / (2 : ℚ) ^ (d + 3)) : ℚ) : WithTop ℚ) := by
          intro j
          induction j with
          | zero => simp
          | succ j ih => rw [succ_nsmul, ih, ← WithTop.coe_add]; congr 1; push_cast; ring
        rw [hnsmul i]
        exact congrArg ((↑) : ℚ → WithTop ℚ) (by ring)
      rw [hzi_ord]
      refine lt_of_lt_of_le ?_ (add_le_add hci_ge le_rfl)
      rw [← WithTop.coe_add]
      refine WithTop.coe_lt_coe.mpr ?_
      have hi1 : (i : ℚ) + 1 ≤ (deg : ℚ) := by exact_mod_cast hi_lt
      have hdiv_le : ((i : ℚ) + 1) / (2 : ℚ) ^ (d + 3) ≤ (deg : ℚ) / (2 : ℚ) ^ (d + 3) :=
        div_le_div_of_nonneg_right hi1 (by positivity)
      dsimp [target]
      have hsum : (i : ℚ) / (2 : ℚ) ^ (d + 3) + 1 / (2 : ℚ) ^ (d + 3) =
          ((i : ℚ) + 1) / (2 : ℚ) ^ (d + 3) := by ring
      linarith
    have hsum_gt : ∀ (S : Finset ℕ),
        (∀ i ∈ S, (target : WithTop ℚ) < (evalLoc n (hs_ne n) (c i * (locMap z) ^ i)).orderTop) →
        (target : WithTop ℚ) < (∑ i ∈ S, evalLoc n (hs_ne n) (c i * (locMap z) ^ i)).orderTop := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sum_empty, HahnSeries.orderTop_zero]
        exact WithTop.coe_lt_top target
      | @insert a S ha ih =>
        intro hS
        rw [Finset.sum_insert ha]
        exact lt_of_lt_of_le
          (lt_min (hS a (Finset.mem_insert_self a S))
            (ih fun i hi => hS i (Finset.mem_insert_of_mem hi)))
          HahnSeries.min_orderTop_le_orderTop_add
    have hrhs_gt : (target : WithTop ℚ) <
        (evalLoc n (hs_ne n)
          ((DL.ϖ : L) * w - ∑ i ∈ Finset.range deg, c i * (locMap z) ^ i)).orderTop := by
      rw [map_sub, map_sum, sub_eq_add_neg, exK_neg_eq]
      exact lt_of_lt_of_le (lt_min hw_term_gt (hsum_gt (Finset.range deg) hc_term_gt))
        HahnSeries.min_orderTop_le_orderTop_add
    rw [← hrel_L, hzn_ord] at hrhs_gt
    exact lt_irrefl _ hrhs_gt
  refine ⟨ExA, inferInstance, exDA.topology, 2, exA₀, T, s, B, inferInstance, DB.topology,
    Bplus, φ, exA_isCompleteTateRing, exA_isSheafy, Nat.prime_two, exA_charP_two,
    exA_perfectRing_two, exA₀_eq_powerBoundedSet, exA₀_isRingOfIntegralElements,
    hT_fin, hT_span, hlocB, ?_⟩
  intro heq
  have : φ z ∈ (Bplus : Set B) := by rw [heq]; exact hz_pb
  exact hz_not_Bplus this

end MO344770Proof

theorem OMA.solution : type_of% @OMA.S_mo_344770.main :=
  MO344770Proof.exA_counterexample
