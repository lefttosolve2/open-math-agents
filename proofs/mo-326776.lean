import OMAStatements.S_mo_326776
import Mathlib

/-!
# Proof for MathOverflow 326776

Proves both parts of `OMA.S_mo_326776.main`:
1. For a primitive sublattice `L = orthogonal (orthogonal L)` whose orthogonal complement is spanned
   by `r < n` vectors `B : Fin r → Fin n → ℤ`, Siegel's pigeonhole principle on vectors in
   `{0, …, K}^n` with `K = (2 * entrySum B + 1)^r` yields two distinct lattice vectors whose
   difference `v ≠ 0` lies in `orthogonal (orthogonal L) = L` and satisfies
   `squaredLength v ≤ n * K^2`.
2. Without primitivity, `L = span ℤ {![(C + 1 : ℤ), 0]}` has the same orthogonal complement as
   `horizontalAxis`, is nontrivial, and satisfies `(C : ℤ)^2 < squaredLength v` for all nonzero
   `v ∈ L`.
-/

namespace OMA.P_mo_326776

open Set
open scoped BigOperators Matrix
open OMA.S_mo_326776

private lemma dot_abs_le {n : ℕ} (b x : Fin n → ℤ) (K : ℕ)
    (hx0 : ∀ j, 0 ≤ x j) (hxK : ∀ j, x j ≤ K) :
    |x ⬝ᵥ b| ≤ (∑ j, (b j).natAbs : ℤ) * K := by
  calc
    |x ⬝ᵥ b| = |∑ j, x j * b j| := rfl
    _ ≤ ∑ j, |x j * b j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |x j| * |b j| := by
      refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j, (K : ℤ) * (b j).natAbs := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_of_nonneg (hx0 j), Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_right (hxK j) (Int.natCast_nonneg _)
    _ = (∑ j, (b j).natAbs : ℤ) * K := by
      rw [← Finset.mul_sum, mul_comm]

private lemma siegel_bound (n r : ℕ) (hr : r < n) (L : Submodule ℤ (Fin n → ℤ))
    (hprim : orthogonal (orthogonal L) = L) (B : Fin r → Fin n → ℤ)
    (hB : Submodule.span ℤ (Set.range B) = orthogonal L) :
    ∃ v ∈ L, v ≠ 0 ∧
      squaredLength v ≤ (n : ℤ) * ((2 * (entrySum B : ℤ) + 1) ^ r) ^ 2 := by
  let E : ℕ := entrySum B
  let K : ℕ := (2 * E + 1) ^ r
  have hKpos : 0 < K := pow_pos (by omega) r
  let D : ℕ := 2 * E * K + 1
  have hcard : Fintype.card (Fin r → Fin D) < Fintype.card (Fin n → Fin (K + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    have hDle : D ≤ (2 * E + 1) * K := by
      dsimp [D]
      nlinarith [hKpos]
    have hr1 : r + 1 ≤ n := hr
    calc
      D ^ r ≤ ((2 * E + 1) * K) ^ r := Nat.pow_le_pow_left hDle r
      _ = (2 * E + 1) ^ r * K ^ r := mul_pow _ _ _
      _ = K * K ^ r := rfl
      _ = K ^ (r + 1) := by rw [pow_succ']
      _ < (K + 1) ^ (r + 1) := Nat.pow_lt_pow_left (Nat.lt_succ_self K) (Nat.succ_ne_zero r)
      _ ≤ (K + 1) ^ n := Nat.pow_le_pow_right (by omega) hr1
  let mapVec (x : Fin n → Fin (K + 1)) (i : Fin r) : Fin D :=
    let xv : Fin n → ℤ := fun j => (x j).val
    let val : ℤ := xv ⬝ᵥ B i + (E * K : ℕ)
    have hbd : |xv ⬝ᵥ B i| ≤ (E : ℤ) * K := by
      have hrow : (∑ j, (B i j).natAbs : ℤ) ≤ E := by
        dsimp [E, entrySum]
        exact_mod_cast Finset.single_le_sum (f := fun i' => ∑ j, (B i' j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hd := dot_abs_le (B i) xv K (fun j => Int.natCast_nonneg _)
        (fun j => Int.ofNat_le.mpr (Nat.le_of_lt_succ (x j).isLt))
      exact hd.trans (mul_le_mul_of_nonneg_right hrow (Int.natCast_nonneg K))
    have h0 : 0 ≤ val := by
      dsimp [val]
      linarith [(abs_le.mp hbd).1]
    have hlt : val.toNat < D := by
      have hltZ : val < D := by
        dsimp [val, D]
        linarith [(abs_le.mp hbd).2]
      omega
    ⟨val.toNat, hlt⟩
  obtain ⟨x, y, hxy, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt mapVec hcard
  let v : Fin n → ℤ := fun j => ((x j).val : ℤ) - ((y j).val : ℤ)
  refine ⟨v, ?_, ?_, ?_⟩
  · rw [← hprim]
    intro w hw
    rw [← hB] at hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩
      have hi := congrArg Fin.val (congrFun heq i)
      dsimp [mapVec] at hi
      have hbdx : |(fun j => ((x j).val : ℤ)) ⬝ᵥ B i| ≤ (E : ℤ) * K := by
        have hrow : (∑ j, (B i j).natAbs : ℤ) ≤ E := by
          dsimp [E, entrySum]
          exact_mod_cast Finset.single_le_sum (f := fun i' => ∑ j, (B i' j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact (dot_abs_le (B i) (fun j => (x j).val) K (fun _ => Int.natCast_nonneg _)
          (fun j => Int.ofNat_le.mpr (Nat.le_of_lt_succ (x j).isLt))).trans
          (mul_le_mul_of_nonneg_right hrow (Int.natCast_nonneg K))
      have hbdy : |(fun j => ((y j).val : ℤ)) ⬝ᵥ B i| ≤ (E : ℤ) * K := by
        have hrow : (∑ j, (B i j).natAbs : ℤ) ≤ E := by
          dsimp [E, entrySum]
          exact_mod_cast Finset.single_le_sum (f := fun i' => ∑ j, (B i' j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact (dot_abs_le (B i) (fun j => (y j).val) K (fun _ => Int.natCast_nonneg _)
          (fun j => Int.ofNat_le.mpr (Nat.le_of_lt_succ (y j).isLt))).trans
          (mul_le_mul_of_nonneg_right hrow (Int.natCast_nonneg K))
      have h0x : 0 ≤ (fun j => ((x j).val : ℤ)) ⬝ᵥ B i + (E * K : ℕ) := by
        push_cast; linarith [(abs_le.mp hbdx).1]
      have h0y : 0 ≤ (fun j => ((y j).val : ℤ)) ⬝ᵥ B i + (E * K : ℕ) := by
        push_cast; linarith [(abs_le.mp hbdy).1]
      have hdot_eq : (fun j => ((x j).val : ℤ)) ⬝ᵥ B i =
          (fun j => ((y j).val : ℤ)) ⬝ᵥ B i := by
        omega
      have hdot_sub : B i ⬝ᵥ v =
          ((fun j => ((x j).val : ℤ)) ⬝ᵥ B i) - ((fun j => ((y j).val : ℤ)) ⬝ᵥ B i) := by
        simp only [dotProduct, v, mul_sub, Finset.sum_sub_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hdot_sub, hdot_eq, sub_self]
    | zero => simp [dotProduct]
    | add a b _ _ ha hb =>
      rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha =>
      rw [smul_dotProduct, ha, smul_zero]
  · intro hv0
    apply hxy
    ext j
    have hvj : ((x j).val : ℤ) - ((y j).val : ℤ) = 0 := congrFun hv0 j
    omega
  · have hK_eq : ((2 * (entrySum B : ℤ) + 1) ^ r) = (K : ℤ) := by
      dsimp [K, E]
    rw [hK_eq]
    dsimp [squaredLength]
    calc
      ∑ j : Fin n, (v j) ^ 2 ≤ ∑ _j : Fin n, (K : ℤ) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hjx : 0 ≤ ((x j).val : ℤ) ∧ ((x j).val : ℤ) ≤ K :=
          ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ (x j).isLt)⟩
        have hjy : 0 ≤ ((y j).val : ℤ) ∧ ((y j).val : ℤ) ≤ K :=
          ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ (y j).isLt)⟩
        have hvabs : |v j| ≤ (K : ℤ) := abs_le.mpr ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
        nlinarith [sq_abs (v j), abs_nonneg (v j), Int.natCast_nonneg K]
      _ = (n : ℤ) * (K : ℤ) ^ 2 := by
        simp [Finset.sum_const]

private lemma nonprim_unbounded (C : ℕ) :
    ∃ L : Submodule ℤ (Fin 2 → ℤ),
      orthogonal L = orthogonal horizontalAxis ∧ L ≠ ⊥ ∧
        ∀ v ∈ L, v ≠ 0 → (C : ℤ) ^ 2 < squaredLength v := by
  let g : Fin 2 → ℤ := ![(C + 1 : ℤ), 0]
  let L : Submodule ℤ (Fin 2 → ℤ) := Submodule.span ℤ ({g} : Set (Fin 2 → ℤ))
  refine ⟨L, ?_, ?_, ?_⟩
  · ext w
    change (∀ z ∈ L, z ⬝ᵥ w = 0) ↔ (∀ z ∈ horizontalAxis, z ⬝ᵥ w = 0)
    constructor
    · intro hw z hz
      rw [horizontalAxis, Submodule.mem_span_singleton] at hz
      rcases hz with ⟨k, rfl⟩
      have hgw := hw g (Submodule.subset_span (Set.mem_singleton _))
      have hdot : g ⬝ᵥ w = (C + 1 : ℤ) * w 0 := by
        simp [g, dotProduct, Fin.sum_univ_two]
      rw [hdot] at hgw
      have hw0 : w 0 = 0 := (mul_eq_zero.mp hgw).resolve_left (by positivity)
      simp [dotProduct, Fin.sum_univ_two, hw0]
    · intro hw z hz
      change z ∈ Submodule.span ℤ ({g} : Set (Fin 2 → ℤ)) at hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨k, rfl⟩
      have haxis := hw ![1, 0] (by rw [horizontalAxis]; exact Submodule.subset_span (Set.mem_singleton _))
      have hw0 : w 0 = 0 := by
        simpa [dotProduct, Fin.sum_univ_two] using haxis
      simp [g, dotProduct, Fin.sum_univ_two, hw0]
  · intro hbot
    have hgL : g ∈ L := Submodule.subset_span (Set.mem_singleton g)
    rw [hbot, Submodule.mem_bot] at hgL
    have hg0 := congrFun hgL 0
    simp [g] at hg0
    omega
  · intro v hv hv0
    change v ∈ Submodule.span ℤ ({g} : Set (Fin 2 → ℤ)) at hv
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨k, rfl⟩
    have hk0 : k ≠ 0 := by
      intro hk
      apply hv0
      simp [hk]
    have hka : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
    have hk2 : 1 ≤ k ^ 2 := by nlinarith [sq_abs k]
    have hlen : squaredLength (k • g) = k ^ 2 * ((C : ℤ) + 1) ^ 2 := by
      simp [squaredLength, g, Fin.sum_univ_two]
      ring
    rw [hlen]
    nlinarith [Int.natCast_nonneg C]

end OMA.P_mo_326776

/-- Proves `OMA.S_mo_326776.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_326776.main :=
  ⟨OMA.P_mo_326776.siegel_bound, OMA.P_mo_326776.nonprim_unbounded⟩
