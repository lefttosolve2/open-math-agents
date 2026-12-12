import OMAStatements.S_mo_108732
import Mathlib

-- Problem: mo-108732
-- Upstream: https://mathoverflow.net/questions/108732
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_108732
open OMA.S_mo_108732

lemma part0 :
    ∀ {K A L : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
      [AddCommGroup L] [Module K L]
      (τ : A →ₗ[K] A) (ρ : L → A),
      (∀ a : A, τ (τ a) = a) →
      (∀ a b : A, τ (a * b) = τ b * τ a) →
      (∀ x : L, τ (ρ x) = -ρ x) →
      (∀ (x : L) (a : A), τ (ρ x * a - a * ρ x) = ρ x * τ a - τ a * ρ x) ∧
      IsCompl (LinearMap.ker (τ - 1)) (LinearMap.ker (τ + 1)) ∧
      (∀ φ : L →ₗ[K] A,
        ∃! p : (L →ₗ[K] A) × (L →ₗ[K] A),
          (∀ x, τ (p.1 x) = p.1 x) ∧
          (∀ x, τ (p.2 x) = -p.2 x) ∧
          ∀ x, φ x = p.1 x + p.2 x) := by
  intro K A L _ _ _ _ _ _ τ ρ ht hm hr
  have half (a : A) : (2 : K)⁻¹ • (a + a) = a := by
    rw [← two_smul K, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]
  have hp (a : A) : τ ((2 : K)⁻¹ • (a + τ a)) = (2 : K)⁻¹ • (a + τ a) := by
    rw [map_smul, map_add, ht, add_comm (τ a)]
  have hn (a : A) : τ ((2 : K)⁻¹ • (a - τ a)) = -((2 : K)⁻¹ • (a - τ a)) := by
    rw [map_smul, map_sub, ht, ← smul_neg, neg_sub]
  have hs (a : A) : (2 : K)⁻¹ • (a + τ a) + (2 : K)⁻¹ • (a - τ a) = a := by
    rw [← smul_add, show a + τ a + (a - τ a) = a + a by abel, half]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro x a
    rw [map_sub, hm, hm, hr, mul_neg, neg_mul]
    abel
  · rw [Submodule.disjoint_def]
    intro a ha hb
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.add_apply, sub_eq_zero] at ha hb
    rw [ha] at hb
    exact (half a).symm.trans (by rw [hb, smul_zero])
  · rw [codisjoint_iff, eq_top_iff]
    intro a _
    exact Submodule.mem_sup.mpr ⟨(2 : K)⁻¹ • (a + τ a), LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hp a)),
      (2 : K)⁻¹ • (a - τ a), LinearMap.mem_ker.mpr (by
        rw [LinearMap.add_apply, Module.End.one_apply, hn, neg_add_cancel]), hs a⟩
  · intro φ
    refine ⟨((2 : K)⁻¹ • (φ + τ.comp φ), (2 : K)⁻¹ • (φ - τ.comp φ)),
      ⟨fun x => hp (φ x), fun x => hn (φ x), fun x => (hs (φ x)).symm⟩, ?_⟩
    rintro ⟨u,v⟩ ⟨hu,hv,he⟩
    apply Prod.ext
    · apply LinearMap.ext
      intro x
      change u x = (2 : K)⁻¹ • (φ x + τ (φ x))
      rw [he, map_add, hu, hv, show u x + v x + (u x + -v x) = u x + u x by abel, half]
    · apply LinearMap.ext
      intro x
      change v x = (2 : K)⁻¹ • (φ x - τ (φ x))
      rw [he, map_add, hu, hv, show u x + v x - (u x + -v x) = v x + v x by abel, half]

lemma pairs {S : Type*} [Fintype S] [DecidableEq S] (σ : S → S)
    (h : ∀ i, σ (σ i) = i) :
    Even (Finset.univ.filter fun i => σ i ≠ i).card := by
  let e := Fintype.equivFin S
  let t := Finset.univ.filter fun i => σ i ≠ i
  let p := fun i => e i < e (σ i)
  have flip (i : S) (hi : i ∈ t) : p (σ i) ↔ ¬ p i := by
    have ne := e.injective.ne (Finset.mem_filter.mp hi).2
    simp only [p, h, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left ne)
  have mem (i : S) (hi : i ∈ t) : σ i ∈ t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h]; exact (Finset.mem_filter.mp hi).2.symm⟩
  have eq : (t.filter p).card = (t.filter fun i => ¬ p i).card := by
    apply Finset.card_bij (fun i _ => σ i)
    · intro i hi
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨mem i a, fun c => (flip i a).mp c b⟩
    · intro i _ j _ hij
      simpa only [h] using congrArg σ hij
    · intro i hi
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
      exact ⟨σ i, Finset.mem_filter.mpr ⟨mem i a, (flip i a).mpr b⟩, h i⟩
  exact ⟨(t.filter p).card, by
    change t.card = _ + _
    nth_rw 2 [eq]
    exact (Finset.card_filter_add_card_filter_not p).symm⟩

lemma projections {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (M : A) (h : M * M = 1) :
    let a := (2 : K)⁻¹ • (1 - M)
    let b := (2 : K)⁻¹ • (1 + M)
    a * a = a ∧ b * b = b ∧ a * b = 0 ∧ b * a = 0 ∧ a + b = 1 := by
  intro a b
  have hs : a + b = 1 := by
    unfold a b
    rw [← smul_add, show 1 - M + (1 + M) = 1 + 1 by abel,
      ← two_smul K, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]
  have hab : a * b = 0 := by
    unfold a b
    rw [smul_mul_assoc, mul_smul_comm, sub_mul, one_mul, mul_add, mul_one, h,
      add_comm M, sub_self, smul_zero, smul_zero]
  have hba : b * a = 0 := by
    unfold a b
    rw [smul_mul_assoc, mul_smul_comm, mul_sub, mul_one, add_mul, one_mul, h,
      add_comm M, sub_self, smul_zero, smul_zero]
  exact ⟨by simpa only [mul_add, hab, add_zero, mul_one] using congrArg (a * ·) hs,
    by simpa only [mul_add, hba, zero_add, mul_one] using congrArg (b * ·) hs, hab, hba, hs⟩

lemma part1 :
    ∀ {K S : Type*} [Field K] [CharZero K] [Fintype S] [DecidableEq S]
      (σ : S → S),
      (∀ i : S, σ (σ i) = i) →
      let M := signedPermMat K σ
      let Palt := (2 : K)⁻¹ • ((1 : Matrix S S K) - M)
      let Psym := (2 : K)⁻¹ • ((1 : Matrix S S K) + M)
      let nFix := (Finset.univ.filter fun i : S => σ i = i).card
      let nMov := (Finset.univ.filter fun i : S => σ i ≠ i).card
      M * M = 1 ∧
      Palt * Palt = Palt ∧ Psym * Psym = Psym ∧
      Palt * Psym = 0 ∧ Psym * Palt = 0 ∧ Palt + Psym = 1 ∧
      Even nMov ∧
      Palt.trace = ((nFix + nMov / 2 : ℕ) : K) ∧
      Psym.trace = ((nMov / 2 : ℕ) : K) ∧
      (nFix + nMov / 2) + nMov / 2 = Fintype.card S ∧
      ((Psym = 0 ↔ ∀ i : S, σ i = i) ∧ (nMov / 2 = 0 ↔ ∀ i : S, σ i = i)) := by
  intro K S _ _ _ _ σ h M a b f m
  have sq : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
    · simp [M, signedPermMat, h, Matrix.one_apply, eq_comm]
    · intro k _ hk
      simp [M, signedPermMat, hk]
    · simp
  obtain ⟨aa,bb,ab,ba,hs⟩ := projections (K := K) M sq
  have ev : Even m := pairs σ h
  have card : f + m = Fintype.card S := Finset.card_filter_add_card_filter_not _
  have half : m = m / 2 + m / 2 := by obtain ⟨k,hk⟩ := ev; omega
  have tr : M.trace = -(f : K) := by
    unfold M f
    rw [Matrix.trace, ← Finset.sum_boole, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [Matrix.diag_apply, signedPermMat, eq_comm]
    split <;> simp
  have tb : b.trace = ((m / 2 : ℕ) : K) := by
    unfold b
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, tr, ← card,
      Nat.cast_add, smul_eq_mul]
    nth_rw 1 [half]
    rw [Nat.cast_add]
    ring
  have zero : m / 2 = 0 ↔ ∀ i, σ i = i := by
    rw [show m / 2 = 0 ↔ m = 0 by omega]
    simp [m, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨sq, aa, bb, ab, ba, hs, ev, ?_, tb, by omega, ⟨?_, ?_⟩, zero⟩
  · rw [show a = 1 - b from eq_sub_of_add_eq hs, Matrix.trace_sub, tb, Matrix.trace_one,
      ← show f + m / 2 + m / 2 = Fintype.card S by omega, Nat.cast_add, add_sub_cancel_right]
  · intro hb
    apply zero.mp
    rw [hb, Matrix.trace_zero] at tb
    exact_mod_cast tb.symm
  · intro hf
    ext i j
    simp [b, M, signedPermMat, hf, Matrix.one_apply, eq_comm]
    split <;> simp

open Matrix

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

lemma small (X Y : Matrix (Fin 2) (Fin 2) K)
    (hx : isTraceless X) (hy : isTraceless Y) : slJordan X Y = 0 := by
  simp [isTraceless, trace, Fin.sum_univ_two] at hx hy
  have ex := eq_neg_of_add_eq_zero_left hx
  have ey := eq_neg_of_add_eq_zero_left hy
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [slJordan, trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ex, ey] <;>
    ring

lemma bracketEx (hn : 2 ≤ n) :
    ∃ X Y : Matrix (Fin n) (Fin n) K,
      isTraceless X ∧ isTraceless Y ∧ slBracket X Y ≠ 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  refine ⟨single i j 1, single j i 1, trace_single_eq_of_ne _ _ _ hij,
    trace_single_eq_of_ne _ _ _ hij.symm, ?_⟩
  intro h
  have f := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i i) h
  simp [slBracket, single_mul_single_same, hij.symm] at f

lemma jordanEx (hn : 3 ≤ n) :
    ∃ X : Matrix (Fin n) (Fin n) K, isTraceless X ∧ slJordan X X ≠ 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hik : i ≠ k := by simp [i,k]
  have hjk : j ≠ k := by simp [j,k]
  let X : Matrix (Fin n) (Fin n) K := single i j 1 + single j i 1
  have sq : X * X = single i i 1 + single j j 1 := by
    unfold X
    rw [add_mul, mul_add, mul_add, single_mul_single_of_ne _ _ _ _ hij.symm,
      single_mul_single_of_ne _ _ _ _ hij, single_mul_single_same, single_mul_single_same]
    simp
  refine ⟨X, ?_, ?_⟩
  · unfold isTraceless X
    rw [trace_add, trace_single_eq_of_ne _ _ _ hij, trace_single_eq_of_ne _ _ _ hij.symm, add_zero]
  · intro h
    unfold slJordan at h
    rw [sq] at h
    have f := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i i - A k k) h
    simp [hij.symm, hik, hjk] at f

omit [CharZero K] in
lemma jordanAction (X Y Z : Matrix (Fin n) (Fin n) K) :
    slBracket Z (slJordan X Y) =
      slJordan (slBracket Z X) Y + slJordan X (slBracket Z Y) := by
  have ht : (slBracket Z X * Y).trace + (X * slBracket Z Y).trace = 0 := by
    unfold slBracket
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc,
      ← trace_mul_cycle' X Y Z]
    abel
  have hc : (X * slBracket Z Y).trace = -(slBracket Z X * Y).trace :=
    eq_neg_of_add_eq_zero_right ht
  unfold slJordan
  rw [hc, neg_smul, smul_neg]
  unfold slBracket
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  noncomm_ring

lemma part2 :
    ∀ {K : Type*} [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
      (∀ X Y Z : Matrix (Fin n) (Fin n) K,
        isTraceless (slBracket X Y) ∧
        isTraceless (slJordan X Y) ∧
        slBracket Y X = -slBracket X Y ∧
        slJordan Y X = slJordan X Y ∧
        slBracket Z (slBracket X Y) = slBracket (slBracket Z X) Y + slBracket X (slBracket Z Y) ∧
        slBracket Z (slJordan X Y) = slJordan (slBracket Z X) Y + slJordan X (slBracket Z Y) ∧
        (slBracket X Y * Z).trace = -(Y * slBracket X Z).trace ∧
        (isTraceless Y → isTraceless Z → (slJordan X Y * Z).trace = (Y * slJordan X Z).trace)) ∧
      (∃ X Y : Matrix (Fin n) (Fin n) K,
        isTraceless X ∧ isTraceless Y ∧ slBracket X Y ≠ 0) ∧
      (∀ X Y : Matrix (Fin 2) (Fin 2) K,
        isTraceless X → isTraceless Y → slJordan X Y = 0) ∧
      (3 ≤ n → ∃ X : Matrix (Fin n) (Fin n) K,
        isTraceless X ∧ slJordan X X ≠ 0) := by
  intro F _ _ d hd
  refine ⟨?_, bracketEx hd, small, fun h => jordanEx h⟩
  intro X Y Z
  refine ⟨?_, ?_, ?_, ?_, ?_, jordanAction X Y Z, ?_, ?_⟩
  · rw [isTraceless, slBracket, trace_sub, trace_mul_comm, sub_self]
  · have hd' : (d : F) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [isTraceless, slJordan, trace_sub, trace_add, trace_mul_comm Y X,
      trace_smul, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  · rw [slBracket, slBracket, neg_sub]
  · rw [slJordan, slJordan, trace_mul_comm Y X, add_comm]
  · unfold slBracket
    noncomm_ring
  · unfold slBracket
    rw [sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc,
      trace_mul_cycle' X Y Z, trace_mul_cycle' Z X Y]
    abel
  · intro hy hz
    unfold isTraceless at hy hz
    unfold slJordan
    simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, trace_sub, trace_add, trace_smul, hy, hz, smul_zero, sub_zero,
      mul_assoc]
    rw [trace_mul_cycle' X Y Z, trace_mul_cycle' Z X Y, add_comm]

end OMA.Aux_mo_108732

theorem OMA.solution : type_of% @OMA.S_mo_108732.main := by
  exact ⟨@OMA.Aux_mo_108732.part0, @OMA.Aux_mo_108732.part1, @OMA.Aux_mo_108732.part2⟩
