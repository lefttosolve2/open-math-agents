import OMAStatements.S_mo_38565
import Mathlib

namespace OMA38565

variable {K : Type} [Field K] {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module K V]

/-- The degree one piece. -/
abbrev L1 (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Submodule K (ExteriorAlgebra K V) :=
  LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V)

/-- Graded commutation of a degree one element with a degree `j` element. -/
lemma gcomm (v : V) : ∀ (j : ℕ) (y : ExteriorAlgebra K V), y ∈ L1 K V ^ j →
    ExteriorAlgebra.ι K v * y = (-1 : K) ^ j • (y * ExteriorAlgebra.ι K v) := by
  intro j
  induction j with
  | zero =>
    intro y hy
    rw [pow_zero, Submodule.mem_one] at hy
    obtain ⟨c, rfl⟩ := hy
    simp [Algebra.commutes]
  | succ j ih =>
    intro y hy
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · rintro _ ⟨w, rfl⟩ b hb
      have h1 : ExteriorAlgebra.ι K v * ExteriorAlgebra.ι K w
          = - (ExteriorAlgebra.ι K w * ExteriorAlgebra.ι K v) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap v w)
      rw [← mul_assoc, h1, neg_mul, mul_assoc, ih b hb, pow_succ]
      simp [mul_assoc]
    · intro a b ha hb
      rw [mul_add, ha, hb, add_mul, smul_add]

/-- The induced maps preserve the degree `j` piece. -/
lemma map_mem (f : V →ₗ[K] V) (j : ℕ) {y : ExteriorAlgebra K V} (hy : y ∈ L1 K V ^ j) :
    ExteriorAlgebra.map f y ∈ L1 K V ^ j := by
  have h1 : Submodule.map (ExteriorAlgebra.map f).toLinearMap (L1 K V) ≤ L1 K V := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨f v, by simp⟩
  have h2 := Submodule.map_pow (L1 K V) (ExteriorAlgebra.map f) j
  have h3 : ExteriorAlgebra.map f y ∈
      Submodule.map (ExteriorAlgebra.map f).toLinearMap (L1 K V ^ j) :=
    Submodule.mem_map_of_mem hy
  rw [h2] at h3
  exact pow_le_pow_left' h1 j h3

/-- The span of the functions `h ↦ T h a * b` with `a` of degree `j ≥ 1`, `b` of degree `k`,
`j + k = n`. -/
def Q (ρ : G →* (V →ₗ[K] V)) (n : ℕ) : Submodule K (G → ExteriorAlgebra K V) :=
  Submodule.span K {φ | ∃ (j k : ℕ) (a b : ExteriorAlgebra K V), 1 ≤ j ∧ j + k = n ∧
    a ∈ L1 K V ^ j ∧ b ∈ L1 K V ^ k ∧ φ = fun h => ExteriorAlgebra.map (ρ h) a * b}

lemma span_pointwise {X : Type} {s : Set (X → ExteriorAlgebra K V)}
    {Q' : Submodule K (X → ExteriorAlgebra K V)}
    (F : X → ExteriorAlgebra K V →ₗ[K] ExteriorAlgebra K V)
    (hs : ∀ φ ∈ s, (fun h => F h (φ h)) ∈ Q') {φ : X → ExteriorAlgebra K V}
    (hφ : φ ∈ Submodule.span K s) : (fun h => F h (φ h)) ∈ Q' := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ => exact hs φ hφ
  | zero =>
    have : (fun h => F h ((0 : X → ExteriorAlgebra K V) h)) = 0 := by funext h; simp
    rw [this]; exact zero_mem _
  | add φ1 φ2 _ _ h1 h2 =>
    have : (fun h => F h ((φ1 + φ2) h)) = (fun h => F h (φ1 h)) + (fun h => F h (φ2 h)) := by
      funext h; simp
    rw [this]; exact add_mem h1 h2
  | smul c φ _ h1 =>
    have : (fun h => F h ((c • φ) h)) = c • (fun h => F h (φ h)) := by
      funext h; simp
    rw [this]; exact Submodule.smul_mem _ c h1

lemma Q_left_tau (ρ : G →* (V →ₗ[K] V)) (u : V) {n : ℕ} {φ : G → ExteriorAlgebra K V}
    (hφ : φ ∈ Q ρ n) :
    (fun h => ExteriorAlgebra.map (ρ h) (ExteriorAlgebra.ι K u) * φ h) ∈ Q ρ (n + 1) := by
  refine span_pointwise
    (fun h => LinearMap.mulLeft K (ExteriorAlgebra.map (ρ h) (ExteriorAlgebra.ι K u))) ?_ hφ
  rintro _ ⟨j, k, a, b, hj, hjk, ha, hb, rfl⟩
  refine Submodule.subset_span
    ⟨j + 1, k, ExteriorAlgebra.ι K u * a, b, by omega, by omega, ?_, hb, ?_⟩
  · rw [pow_succ']
    exact Submodule.mul_mem_mul ⟨u, rfl⟩ ha
  · funext h
    simp [mul_assoc]

lemma Q_left_const (ρ : G →* (V →ₗ[K] V)) (w : V) {n : ℕ} {φ : G → ExteriorAlgebra K V}
    (hφ : φ ∈ Q ρ n) :
    (fun h => ExteriorAlgebra.ι K w * φ h) ∈ Q ρ (n + 1) := by
  refine span_pointwise (fun _ => LinearMap.mulLeft K (ExteriorAlgebra.ι K w)) ?_ hφ
  rintro _ ⟨j, k, a, b, hj, hjk, ha, hb, rfl⟩
  have e : (fun h : G => LinearMap.mulLeft K (ExteriorAlgebra.ι K w)
        (ExteriorAlgebra.map (ρ h) a * b))
      = (-1 : K) ^ j • (fun h : G => ExteriorAlgebra.map (ρ h) a * (ExteriorAlgebra.ι K w * b)) := by
    funext h
    simp only [LinearMap.mulLeft_apply, Pi.smul_apply]
    rw [← mul_assoc, gcomm w j _ (map_mem (ρ h) j ha), smul_mul_assoc, mul_assoc]
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨j, k + 1, a, ExteriorAlgebra.ι K w * b, hj, by omega, ha, ?_, rfl⟩)
  rw [pow_succ']
  exact Submodule.mul_mem_mul ⟨w, rfl⟩ hb

/-- Expansion of the product of the `T (h * g) v - v`. -/
lemma expand (ρ : G →* (V →ₗ[K] V)) : ∀ (gs : List G) (y : ExteriorAlgebra K V),
    y ∈ L1 K V ^ gs.length →
    ∃ ψ : G → ExteriorAlgebra K V, (∀ h : G, h⁻¹ ∈ gs → ψ h = 0) ∧
      (ψ - fun _ => (-1 : K) ^ gs.length • y) ∈ Q ρ gs.length := by
  intro gs
  induction gs with
  | nil =>
    intro y hy
    refine ⟨fun _ => y, by simp, ?_⟩
    have : ((fun _ => y) - fun _ => (-1 : K) ^ ([] : List G).length • y)
        = (0 : G → ExteriorAlgebra K V) := by
      funext h; simp
    rw [this]; exact zero_mem _
  | cons g gs ih =>
    intro y hy
    simp only [List.length_cons] at hy ⊢
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · rintro _ ⟨w, rfl⟩ y' hy'
      obtain ⟨ψ', hz, hq⟩ := ih y' hy'
      refine ⟨fun h => (ExteriorAlgebra.map (ρ (h * g)) (ExteriorAlgebra.ι K w)
        - ExteriorAlgebra.ι K w) * ψ' h, ?_, ?_⟩
      · intro h hh
        rcases List.mem_cons.mp hh with hh | hh
        · have : h * g = 1 := by rw [← hh]; simp
          simp [this]
        · simp [hz h hh]
      · have e : ((fun h => (ExteriorAlgebra.map (ρ (h * g)) (ExteriorAlgebra.ι K w)
              - ExteriorAlgebra.ι K w) * ψ' h)
              - fun _ => (-1 : K) ^ (gs.length + 1) • (ExteriorAlgebra.ι K w * y'))
            = (fun h => ExteriorAlgebra.map (ρ h) (ExteriorAlgebra.ι K (ρ g w))
                * (ψ' h - (-1 : K) ^ gs.length • y'))
              - (fun h => ExteriorAlgebra.ι K w * (ψ' h - (-1 : K) ^ gs.length • y'))
              + (-1 : K) ^ gs.length •
                (fun h => ExteriorAlgebra.map (ρ h) (ExteriorAlgebra.ι K (ρ g w)) * y') := by
          funext h
          have hX : ExteriorAlgebra.map (ρ (h * g)) (ExteriorAlgebra.ι K w)
              = ExteriorAlgebra.map (ρ h) (ExteriorAlgebra.ι K (ρ g w)) := by
            simp [map_mul]
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hX, pow_succ, mul_neg, mul_one,
            neg_smul, sub_mul, mul_sub, mul_smul_comm]
          abel
        rw [e]
        refine add_mem (sub_mem (Q_left_tau ρ (ρ g w) hq) (Q_left_const ρ w hq))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨1, gs.length, ExteriorAlgebra.ι K (ρ g w), y', le_rfl, by omega, ?_, hy', rfl⟩))
        rw [pow_one]
        exact ⟨ρ g w, rfl⟩
    · rintro y1 y2 ⟨ψ1, hz1, hq1⟩ ⟨ψ2, hz2, hq2⟩
      refine ⟨ψ1 + ψ2, fun h hh => by simp [hz1 h hh, hz2 h hh], ?_⟩
      have e : (ψ1 + ψ2 - fun _ => (-1 : K) ^ (gs.length + 1) • (y1 + y2))
          = (ψ1 - fun _ => (-1 : K) ^ (gs.length + 1) • y1)
            + (ψ2 - fun _ => (-1 : K) ^ (gs.length + 1) • y2) := by
        funext h
        simp only [Pi.sub_apply, Pi.add_apply, smul_add]
        abel
      rw [e]
      exact add_mem hq1 hq2

/-- The span of the products `f * b` with `f` invariant of degree `j ≥ 1`, `b` of degree `k`,
`j + k = n`. -/
def Mspan (ρ : G →* (V →ₗ[K] V)) (n : ℕ) : Submodule K (ExteriorAlgebra K V) :=
  Submodule.span K {x | ∃ (j k : ℕ) (f b : ExteriorAlgebra K V), 1 ≤ j ∧ j + k = n ∧
    (∀ g : G, ExteriorAlgebra.map (ρ g) f = f) ∧
    f ∈ L1 K V ^ j ∧ b ∈ L1 K V ^ k ∧ x = f * b}

lemma sum_inv [Fintype G] (ρ : G →* (V →ₗ[K] V)) (a : ExteriorAlgebra K V) (g : G) :
    ExteriorAlgebra.map (ρ g) (∑ h : G, ExteriorAlgebra.map (ρ h) a)
      = ∑ h : G, ExteriorAlgebra.map (ρ h) a := by
  rw [map_sum]
  have key : ∀ h : G, ExteriorAlgebra.map (ρ g) (ExteriorAlgebra.map (ρ h) a)
      = ExteriorAlgebra.map (ρ (g * h)) a := by
    intro h
    have e : ρ (g * h) = (ρ g).comp (ρ h) := by rw [map_mul]; rfl
    rw [e, ← ExteriorAlgebra.map_comp_map]
    rfl
  simp_rw [key]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => rfl)

lemma sum_Q [Fintype G] (ρ : G →* (V →ₗ[K] V)) {n : ℕ} {φ : G → ExteriorAlgebra K V}
    (hφ : φ ∈ Q ρ n) : ∑ h : G, φ h ∈ Mspan ρ n := by
  unfold Q at hφ
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨j, k, a, b, hj, hjk, ha, hb, rfl⟩ := hφ
    refine Submodule.subset_span ⟨j, k, ∑ h : G, ExteriorAlgebra.map (ρ h) a, b, hj, hjk,
      sum_inv ρ a, sum_mem (fun h _ => map_mem (ρ h) j ha), hb, ?_⟩
    rw [Finset.sum_mul]
  | zero => simp
  | add φ1 φ2 _ _ h1 h2 =>
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact add_mem h1 h2
  | smul c φ _ h1 =>
    simp only [Pi.smul_apply, ← Finset.smul_sum]
    exact Submodule.smul_mem _ c h1

lemma fogarty [Fintype G] [CharZero K] (ρ : G →* (V →ₗ[K] V)) {y : ExteriorAlgebra K V}
    (hy : y ∈ L1 K V ^ Fintype.card G) : y ∈ Mspan ρ (Fintype.card G) := by
  have hlen : (Finset.univ : Finset G).toList.length = Fintype.card G := by simp
  obtain ⟨ψ, hz, hq⟩ := expand ρ (Finset.univ : Finset G).toList y (by rw [hlen]; exact hy)
  rw [hlen] at hq
  have hψ : ψ = 0 := by
    funext h
    exact hz h (by simp)
  have h1 := sum_Q ρ hq
  have h2 : ∑ h : G, (ψ - fun _ => (-1 : K) ^ (Fintype.card G) • y : G → ExteriorAlgebra K V) h
      = (-((-1 : K) ^ (Fintype.card G) * (Fintype.card G : K))) • y := by
    simp only [hψ, Pi.sub_apply, Pi.zero_apply, zero_sub, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K, smul_neg, smul_smul, neg_smul, mul_comm]
  rw [h2] at h1
  have hne : (-((-1 : K) ^ (Fintype.card G) * (Fintype.card G : K))) ≠ 0 := by
    simp [Fintype.card_ne_zero]
  have h3 := Submodule.smul_mem _ (-((-1 : K) ^ (Fintype.card G) * (Fintype.card G : K)))⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3

lemma reynolds_mem [Fintype G] [CharZero K] (ρ : G →* (V →ₗ[K] V))
    (S : Subalgebra K (ExteriorAlgebra K V))
    (hS : ∀ f : ExteriorAlgebra K V, (∀ g : G, ExteriorAlgebra.map (ρ g) f = f) →
      ∀ i : ℕ, 1 ≤ i → i ≤ Fintype.card G → f ∈ L1 K V ^ i → f ∈ S) :
    ∀ (m : ℕ) (x : ExteriorAlgebra K V), x ∈ L1 K V ^ m →
      ∑ g : G, ExteriorAlgebra.map (ρ g) x ∈ S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero, Submodule.mem_one] at hx
      obtain ⟨c, rfl⟩ := hx
      exact sum_mem (fun g _ => by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem S c)
    · by_cases hmN : m ≤ Fintype.card G
      · exact hS _ (sum_inv ρ x) m hm hmN (sum_mem (fun g _ => map_mem (ρ g) m hx))
      · obtain ⟨d, rfl⟩ : ∃ d, m = Fintype.card G + d := ⟨m - Fintype.card G, by omega⟩
        rw [pow_add] at hx
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro y hy z hz
          have hy' := fogarty ρ hy
          clear hy
          unfold Mspan at hy'
          induction hy' using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨j, k, f, b, hj, hjk, hf, hfj, hb, rfl⟩ := hy
            have e : ∑ g : G, ExteriorAlgebra.map (ρ g) (f * b * z)
                = f * ∑ g : G, ExteriorAlgebra.map (ρ g) (b * z) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun g _ => ?_)
              rw [mul_assoc, map_mul, hf g]
            rw [e]
            refine Subalgebra.mul_mem S (hS f hf j hj (by omega) hfj)
              (ih (k + d) (by omega) _ ?_)
            rw [pow_add]
            exact Submodule.mul_mem_mul hb hz
          | zero => simp
          | add y1 y2 _ _ h1 h2 =>
            simp only [add_mul, map_add, Finset.sum_add_distrib]
            exact add_mem h1 h2
          | smul c y _ h1 =>
            simp only [smul_mul_assoc, map_smul, ← Finset.smul_sum]
            exact Subalgebra.smul_mem S h1 c
        · intro x y hx hy
          simp only [map_add, Finset.sum_add_distrib]
          exact add_mem hx hy

lemma inv_mem [Fintype G] [CharZero K] (ρ : G →* (V →ₗ[K] V))
    (S : Subalgebra K (ExteriorAlgebra K V))
    (hS : ∀ f : ExteriorAlgebra K V, (∀ g : G, ExteriorAlgebra.map (ρ g) f = f) →
      ∀ i : ℕ, 1 ≤ i → i ≤ Fintype.card G → f ∈ L1 K V ^ i → f ∈ S)
    (x : ExteriorAlgebra K V) (hx : ∀ g : G, ExteriorAlgebra.map (ρ g) x = x) : x ∈ S := by
  have key : ∀ x : ExteriorAlgebra K V, ∑ g : G, ExteriorAlgebra.map (ρ g) x ∈ S := by
    intro x
    have htop : (⨆ i : ℕ, L1 K V ^ i) = ⊤ :=
      (DirectSum.Decomposition.isInternal (fun i : ℕ => ⋀[K]^i V)).submodule_iSup_eq_top
    have hx : x ∈ ⨆ i : ℕ, L1 K V ^ i := by rw [htop]; trivial
    refine Submodule.iSup_induction _
      (motive := fun x => ∑ g : G, ExteriorAlgebra.map (ρ g) x ∈ S) hx
      (fun i x hx => reynolds_mem ρ S hS i x hx) (by simp) (fun x y hx hy => ?_)
    simp only [map_add, Finset.sum_add_distrib]
    exact add_mem hx hy
  have h1 := key x
  simp only [hx, Finset.sum_const, Finset.card_univ] at h1
  have hne : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 := Subalgebra.smul_mem S h1 (Fintype.card G : K)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hne, one_smul] at h2

end OMA38565

theorem OMA.solution : type_of% @OMA.S_mo_38565.main := by
  intro K _ _ G _ _ V _ _ _ ρ
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hx
    refine OMA38565.inv_mem ρ _ ?_ x hx
    intro f hf i hi1 hi2 hfi
    exact Algebra.subset_adjoin ⟨hf, i, hi1, hi2, hfi⟩
  · intro hx g
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hx.1 g
    | algebraMap r => exact AlgHom.commutes _ r
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
