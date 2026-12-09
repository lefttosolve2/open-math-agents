import OMAStatements.S_mo_30413

/-!
# Proof of MO 30413: Homological Smoothness of Pomerleano's `A_∞`-Algebra `A_n`

We prove that for every `n > 1`:
1. The concrete `ℤ/2ℤ`-graded `A_∞`-algebra `stdAn n hn` on `ℂ × ℂ` (basis `{1, e}` in even degree,
   strict unit `1`, `e * e = 0`, single higher multiplication `m_{2n}(e, ..., e) = 1`) satisfies the
   Stasheff identities and realizes `IsAnAlgebra n`; and
2. Every realization `A` of `IsAnAlgebra n` is strictly isomorphic to `stdAn n hn`, whose diagonal
   bimodule `stdDiag n hn` is a strict `A_∞`-bimodule retract (`epsHom ∘ iHom = id`, `h = 0`) of
   the truncated bar bimodule `truncBar n hn (2 * n - 2)`, which is built inductively by
   `2 * n - 2` mapping cones of shifted free bimodules `shiftedFree n hn d` (`0 ≤ d ≤ 2 * n - 2`),
   hence belongs to the thick subcategory `IsPerfect`.
-/

namespace MO30413Proof

open scoped TensorProduct
open OMA.S_mo_30413

/-! ### Section 1: Product & Telescoping Lemmas on `ℂ × ℂ` -/

/-- Product of the `e`-coordinates (`Prod.snd`) of a tuple in `ℂ × ℂ`. -/
def prod2 {k : ℕ} (x : Fin k → ℂ × ℂ) : ℂ := ∏ i : Fin k, (x i).2

/-- Product of the `e`-coordinates of all entries of `x` except index `j`. -/
def prod2Ex {k : ℕ} (j : ℕ) (x : Fin k → ℂ × ℂ) : ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val ≠ j), (x i).2

/-- `x_j.1 * ∏_{i ≠ j} x_i.2` (0 if `j ≥ k`). -/
def term1 {k : ℕ} (j : ℕ) (x : Fin k → ℂ × ℂ) : ℂ :=
  if h : j < k then (x ⟨j, h⟩).1 * prod2Ex j x else 0

lemma prod2_zero (x : Fin 0 → ℂ × ℂ) : prod2 x = 1 := by
  simp [prod2]

lemma prod2_one (x : Fin 1 → ℂ × ℂ) : prod2 x = (x 0).2 := by
  simp [prod2]

lemma prod2_neg {k : ℕ} (x : Fin k → ℂ × ℂ) :
    prod2 (fun i => -x i) = (-1 : ℂ) ^ k * prod2 x := by
  simp only [prod2, Prod.snd_neg]
  calc
    ∏ i : Fin k, -(x i).2 = ∏ i : Fin k, ((-1 : ℂ) * (x i).2) := by
      congr 1; ext i; ring
    _ = (∏ _i : Fin k, (-1 : ℂ)) * ∏ i : Fin k, (x i).2 := Finset.prod_mul_distrib
    _ = (-1 : ℂ) ^ k * ∏ i : Fin k, (x i).2 := by simp

lemma prod2_take_mul_drop {k : ℕ} (r : ℕ) (hr : r ≤ k) (x : Fin k → ℂ × ℂ) :
    prod2 (finTake r x) * prod2 (finDrop r x) = prod2 x := by
  unfold prod2 finTake finDrop
  have h1 : (∏ i : Fin r, (if h : i.val < k then x ⟨i.val, h⟩ else 0).2) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < r), (x i).2 := by
    refine Finset.prod_bij (fun (i : Fin r) _ => ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro i₁ _ i₂ _ h; simpa [Fin.ext_iff] using h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro i _
      have hi : i.val < k := lt_of_lt_of_le i.isLt hr
      simp [hi]
  have h2 : (∏ i : Fin (k - r), (if h : r + i.val < k then x ⟨r + i.val, h⟩ else 0).2) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ (i.val < r)), (x i).2 := by
    refine Finset.prod_bij (fun (i : Fin (k - r)) _ => ⟨r + i.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i₁ _ i₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact ⟨⟨j.val - r, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
    · intro i _
      have hi : r + i.val < k := by omega
      simp [hi]
  rw [h1, h2]
  exact Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => i.val < r) _

lemma prod2_eq_mul_prod2Ex {k : ℕ} (j : Fin k) (x : Fin k → ℂ × ℂ) :
    prod2 x = (x j).2 * prod2Ex j.val x := by
  unfold prod2 prod2Ex
  have hmem : j ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j
  rw [← Finset.mul_prod_erase Finset.univ (fun i => (x i).2) hmem]
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext i
  simp [Fin.ext_iff]

lemma prod2_insert_m2 {k : ℕ} (r : ℕ) (hr : r + 2 ≤ k) (x : Fin k → ℂ × ℂ) :
    prod2 (finInsert r 2 (fun v => -v)
      (((x ⟨r, by omega⟩).1 * (x ⟨r + 1, by omega⟩).1,
        (x ⟨r, by omega⟩).1 * (x ⟨r + 1, by omega⟩).2 +
        (x ⟨r, by omega⟩).2 * (x ⟨r + 1, by omega⟩).1)) x) =
    (-1 : ℂ) ^ r * (term1 r x + term1 (r + 1) x) := by
  set mid : ℂ × ℂ :=
    ((x ⟨r, by omega⟩).1 * (x ⟨r + 1, by omega⟩).1,
     (x ⟨r, by omega⟩).1 * (x ⟨r + 1, by omega⟩).2 +
     (x ⟨r, by omega⟩).2 * (x ⟨r + 1, by omega⟩).1)
  have hrk : r < k - 2 + 1 := by omega
  let jr : Fin (k - 2 + 1) := ⟨r, hrk⟩
  unfold prod2
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jr)]
  have hmid : (finInsert r 2 (fun v => -v) mid x jr).2 = mid.2 := by
    simp [finInsert, jr]
  rw [hmid]
  set S : Finset (Fin k) :=
    Finset.univ.filter (fun i : Fin k => i.val ≠ r ∧ i.val ≠ r + 1)
  have hrest :
      (∏ i ∈ Finset.univ.erase jr, (finInsert r 2 (fun v => -v) mid x i).2) =
      (-1 : ℂ) ^ r * ∏ i ∈ S, (x i).2 := by
    let p : Fin (k - 2 + 1) → Prop := fun i => i.val < r
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase jr) p]
    have hL :
        (∏ i ∈ (Finset.univ.erase jr).filter p, (finInsert r 2 (fun v => -v) mid x i).2) =
        (-1 : ℂ) ^ r * ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < r), (x i).2 := by
      have hsub :
          (∏ i ∈ (Finset.univ.erase jr).filter p, (finInsert r 2 (fun v => -v) mid x i).2) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < r), (-(x i).2) := by
        refine Finset.prod_bij
          (fun (i : Fin (k - 2 + 1)) _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, p] at hi
          simp [hi.2]
        · intro i₁ _ i₂ _ h; simpa [Fin.ext_iff] using h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, p, jr,
            ne_eq, Fin.ext_iff]
          exact ⟨by omega, hj⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, p] at hi
          have hik : i.val < k := by omega
          simp [finInsert, hi.2, hik]
      rw [hsub]
      have hcard : (Finset.univ.filter (fun i : Fin k => i.val < r)).card = r := by
        rw [Finset.card_eq_of_bijective (fun a (ha : a < r) => ⟨a, by omega⟩)]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.val, hj, by ext; rfl⟩
        · intro a ha; simp [ha]
        · intro a₁ a₂ _ _ h; exact congrArg Fin.val h
      calc
        ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < r), -(x i).2
            = ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < r), ((-1 : ℂ) * (x i).2) := by
              congr 1; ext i; ring
        _ = (∏ _i ∈ Finset.univ.filter (fun i : Fin k => i.val < r), (-1 : ℂ)) *
              ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < r), (x i).2 :=
              Finset.prod_mul_distrib
        _ = (-1 : ℂ) ^ r * ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < r), (x i).2 := by
              rw [Finset.prod_const, hcard]
    have hR :
        (∏ i ∈ (Finset.univ.erase jr).filter (fun i => ¬p i),
          (finInsert r 2 (fun v => -v) mid x i).2) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin k => r + 1 < i.val), (x i).2 := by
      refine Finset.prod_bij
        (fun (i : Fin (k - 2 + 1)) _ => ⟨i.val + 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, p, jr,
          ne_eq, Fin.ext_iff, not_lt] at hi
        simp; omega
      · intro i₁ _ i₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val - 1, by omega⟩, ?_, by ext; dsimp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, p, jr,
          ne_eq, Fin.ext_iff, not_lt]
        omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, p, jr,
          ne_eq, Fin.ext_iff, not_lt] at hi
        have h1 : ¬(i.val < r) := by omega
        have h2 : i.val ≠ r := hi.1
        have h3 : i.val + 1 < k := by omega
        have h4 : i.val - 1 + 2 = i.val + 1 := by omega
        simp [finInsert, h1, h2, h4, h3]
    rw [hL, hR, mul_assoc]
    congr 1
    rw [← Finset.prod_union]
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S]
      omega
    · rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      omega
  rw [hrest]
  have hEx0 : prod2Ex r x = (x ⟨r + 1, by omega⟩).2 * ∏ i ∈ S, (x i).2 := by
    unfold prod2Ex
    have hmem : (⟨r + 1, by omega⟩ : Fin k) ∈ Finset.univ.filter (fun i : Fin k => i.val ≠ r) := by
      simp
    rw [← Finset.mul_prod_erase _ _ hmem]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff, S]
    tauto
  have hEx1 : prod2Ex (r + 1) x = (x ⟨r, by omega⟩).2 * ∏ i ∈ S, (x i).2 := by
    unfold prod2Ex
    have hmem : (⟨r, by omega⟩ : Fin k) ∈
        Finset.univ.filter (fun i : Fin k => i.val ≠ r + 1) := by
      simp
    rw [← Finset.mul_prod_erase _ _ hmem]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff, S]
  have hr0 : r < k := by omega
  have hr1 : r + 1 < k := by omega
  simp only [mid, term1, hr0, hr1, dite_true, hEx0, hEx1]
  ring

/-- Binary multiplication of `A_n` on `ℂ × ℂ` (`(1, 0)` is unit, `(0, 1) * (0, 1) = 0`). -/
def mul2 (a b : ℂ × ℂ) : ℂ × ℂ := (a.1 * b.1, a.1 * b.2 + a.2 * b.1)

lemma finSlice_two {V : Type*} [Zero V] {k r : ℕ} (hr : r + 2 ≤ k) (x : Fin k → V) :
    finSlice r 2 x 0 = x ⟨r, by omega⟩ ∧ finSlice r 2 x 1 = x ⟨r + 1, by omega⟩ := by
  constructor
  · simp [finSlice, show r < k by omega]
  · simp [finSlice, show r + 1 < k by omega]

lemma sum_prod2_insert_m2 {k : ℕ} (hk : 2 ≤ k) (x : Fin k → ℂ × ℂ) :
    (∑ r ∈ Finset.range (k - 1),
      prod2 (finInsert r 2 (fun v => -v)
        (mul2 (finSlice r 2 x 0) (finSlice r 2 x 1)) x)) =
    term1 0 x - (-1 : ℂ) ^ (k - 1) * term1 (k - 1) x := by
  have hterm : ∀ r ∈ Finset.range (k - 1),
      prod2 (finInsert r 2 (fun v => -v)
        (mul2 (finSlice r 2 x 0) (finSlice r 2 x 1)) x) =
      (-1 : ℂ) ^ r * term1 r x - (-1 : ℂ) ^ (r + 1) * term1 (r + 1) x := by
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨h0, h1⟩ := finSlice_two (by omega : r + 2 ≤ k) x
    rw [h0, h1]
    simp only [mul2]
    rw [prod2_insert_m2 r (by omega) x, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun r => (-1 : ℂ) ^ r * term1 r x)]
  simp

lemma prod2_insert_zero_snd {k : ℕ} (r s : ℕ) (hrs : r + s ≤ k) (_hs : 1 ≤ s) (c : ℂ)
    (x : Fin k → ℂ × ℂ) :
    prod2 (finInsert r s (fun v => -v) (c, 0) x) = 0 := by
  unfold prod2
  refine Finset.prod_eq_zero (i := ⟨r, by omega⟩) (Finset.mem_univ _) ?_
  simp [finInsert]

/-! ### Section 2: Concrete Standard Model `stdAn n hn` and Strict-Iso Transfer -/

/-- The `k`-ary multilinear operation of the concrete model `stdAn n` on `ℂ × ℂ`. -/
def stdM (n k : ℕ) : MultilinearMap ℂ (fun _ : Fin k => ℂ × ℂ) (ℂ × ℂ) where
  toFun x :=
    if h2 : k = 2 then
      mul2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)
    else if k = 2 * n then
      (prod2 x, 0)
    else 0
  map_update_add' := by
    intro _ x i u v
    split_ifs with h2 h2n
    · subst h2
      fin_cases i <;> (ext <;> simp [mul2, Function.update] <;> ring)
    · simp only [Prod.mk_add_mk, add_zero]
      congr 1
      unfold prod2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hcongr : ∀ w : ℂ × ℂ,
          (∏ j ∈ Finset.univ.erase i, (Function.update x i w j).2) =
          ∏ j ∈ Finset.univ.erase i, (x j).2 := fun w =>
        Finset.prod_congr rfl (fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      rw [hcongr, hcongr, hcongr, Function.update_self, Function.update_self,
          Function.update_self, Prod.snd_add, add_mul]
    · simp
  map_update_smul' := by
    intro _ x i c u
    split_ifs with h2 h2n
    · subst h2
      fin_cases i <;> (ext <;> simp [mul2, Function.update] <;> ring)
    · simp only [Prod.smul_mk, smul_eq_mul, mul_zero]
      congr 1
      unfold prod2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hcongr : ∀ w : ℂ × ℂ,
          (∏ j ∈ Finset.univ.erase i, (Function.update x i w j).2) =
          ∏ j ∈ Finset.univ.erase i, (x j).2 := fun w =>
        Finset.prod_congr rfl (fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      rw [hcongr, hcongr, Function.update_self, Function.update_self]
      change (c * u.2) * _ = _
      ring
    · simp

lemma stdM_eq_two {n k : ℕ} (hk : k = 2) (x : Fin k → ℂ × ℂ) :
    stdM n k x = mul2 (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) := by
  simp [stdM, hk]

lemma stdM_eq_two_mul {n k : ℕ} (hn : 1 < n) (hk : k = 2 * n) (x : Fin k → ℂ × ℂ) :
    stdM n k x = (prod2 x, 0) := by
  subst hk
  have h2 : ¬(2 * n = 2) := by omega
  simp [stdM, h2]

lemma stdM_two (n : ℕ) (x : Fin 2 → ℂ × ℂ) : stdM n 2 x = mul2 (x 0) (x 1) := by
  simp [stdM]

lemma stdM_two_mul {n : ℕ} (hn : 1 < n) (x : Fin (2 * n) → ℂ × ℂ) :
    stdM n (2 * n) x = (prod2 x, 0) := by
  have hne : 2 * n ≠ 2 := by omega
  simp [stdM, hne]

lemma stdM_ne {n k : ℕ} (h2 : k ≠ 2) (h2n : k ≠ 2 * n) : stdM n k = 0 := by
  ext x <;> simp [stdM, h2, h2n]

lemma stdM_apply_ne {n k : ℕ} (h2 : k ≠ 2) (h2n : k ≠ 2 * n) (x : Fin k → ℂ × ℂ) :
    stdM n k x = 0 := by
  simp [stdM, h2, h2n]

lemma stdM_insert_zero {n k r s : ℕ} (hr : r < k - s + 1) (fL : ℂ × ℂ → ℂ × ℂ)
    (x : Fin k → ℂ × ℂ) :
    stdM n (k - s + 1) (finInsert r s fL 0 x) = 0 := by
  refine (stdM n (k - s + 1)).map_coord_zero ⟨r, hr⟩ ?_
  simp [finInsert]

lemma prod2_finSlice_zero {k s : ℕ} (_hs : s ≤ k) (x : Fin k → ℂ × ℂ) :
    prod2 (finSlice 0 s x) = prod2 (finTake s x) := by
  unfold prod2 finSlice finTake
  congr 1; ext i; simp

lemma prod2_finSlice_one {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℂ × ℂ) :
    prod2 (finSlice 1 (k - 1) x) = prod2Ex 0 x := by
  unfold prod2 finSlice prod2Ex
  refine Finset.prod_bij (fun (i : Fin (k - 1)) _ => ⟨1 + i.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i₁ _ i₂ _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
  · intro i _
    have hi : 1 + i.val < k := by omega
    simp [hi]

lemma prod2_finTake_pred {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℂ × ℂ) :
    prod2 (finTake (k - 1) x) = prod2Ex (k - 1) x := by
  unfold prod2 finTake prod2Ex
  refine Finset.prod_bij (fun (i : Fin (k - 1)) _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro i _; simp; omega
  · intro i₁ _ i₂ _ h; simpa [Fin.ext_iff] using h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
  · intro i _
    have hi : i.val < k := by omega
    simp [hi]

/-- Concrete realization of Pomerleano's `A_∞`-algebra `A_n` for `n > 1`. -/
abbrev stdAn (n : ℕ) (hn : 1 < n) : AInfAlg where
  Carrier := ℂ × ℂ
  parity := LinearMap.id
  parity_inv _ := rfl
  m := stdM n
  m_zero := stdM_ne (by omega) (by omega)
  m_parity k x := by
    by_cases h2 : k = 2
    · subst h2; simp
    · by_cases h2n : k = 2 * n
      · subst h2n
        have hev : (-1 : ℂ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
        simp [hev]
      · simp [stdM_apply_ne h2 h2n]
  stasheff k hk x := by
    have hfun : (fun v : ℂ × ℂ => -LinearMap.id (R := ℂ) v) = (fun v : ℂ × ℂ => -v) := rfl
    simp only [hfun]
    have hterm_zero : ∀ r ∈ Finset.range k, ∀ s ∈ Finset.Icc 1 (k - r),
        ((s ≠ 2 ∧ s ≠ 2 * n) ∨ (k - s + 1 ≠ 2 ∧ k - s + 1 ≠ 2 * n)) →
        stdM n (k - s + 1)
          (finInsert r s (fun v : ℂ × ℂ => -v) (stdM n s (finSlice r s x)) x) = 0 := by
      intro r hr s hs h
      rw [Finset.mem_range] at hr
      rw [Finset.mem_Icc] at hs
      rcases h with ⟨hs2, hs2n⟩ | ⟨ho2, ho2n⟩
      · rw [stdM_apply_ne hs2 hs2n]
        exact stdM_insert_zero (by omega) _ _
      · exact stdM_apply_ne ho2 ho2n _
    by_cases hk3 : k = 3
    · subst hk3
      have hinner : ∀ r ∈ Finset.range 3,
          (∑ s ∈ Finset.Icc 1 (3 - r),
            stdM n (3 - s + 1)
              (finInsert r s (fun v : ℂ × ℂ => -v) (stdM n s (finSlice r s x)) x)) =
          if r < 2 then
            stdM n 2 (finInsert r 2 (fun v => -v) (stdM n 2 (finSlice r 2 x)) x)
          else 0 := by
        intro r hr
        rw [Finset.mem_range] at hr
        by_cases hr2 : r < 2
        · rw [if_pos hr2]
          refine Finset.sum_eq_single 2 ?_ ?_
          · intro s hs hs2
            exact hterm_zero r (Finset.mem_range.mpr hr) s hs (Or.inl ⟨hs2, by
              rw [Finset.mem_Icc] at hs; omega⟩)
          · intro h2; exfalso; apply h2; rw [Finset.mem_Icc]; omega
        · rw [if_neg hr2]
          refine Finset.sum_eq_zero fun s hs => ?_
          exact hterm_zero r (Finset.mem_range.mpr hr) s hs (Or.inl ⟨by
            rw [Finset.mem_Icc] at hs; omega, by rw [Finset.mem_Icc] at hs; omega⟩)
      rw [Finset.sum_congr rfl hinner]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h0 : stdM n 2 (finInsert 0 2 (fun v => -v) (stdM n 2 (finSlice 0 2 x)) x) =
          mul2 (mul2 (x 0) (x 1)) (x 2) := by
        rw [stdM_two, stdM_two]
        simp [finInsert, finSlice]
      have h1 : stdM n 2 (finInsert 1 2 (fun v => -v) (stdM n 2 (finSlice 1 2 x)) x) =
          mul2 (-(x 0)) (mul2 (x 1) (x 2)) := by
        rw [stdM_two, stdM_two]
        simp [finInsert, finSlice]
      simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega,
        show ¬((2 : ℕ) < 2) by omega, ↓reduceIte, add_zero, h0, h1]
      ext <;> simp [mul2] <;> ring
    · by_cases hk2n1 : k = 2 * n + 1
      · subst hk2n1
        have hinner : ∀ r ∈ Finset.range (2 * n + 1),
            (∑ s ∈ Finset.Icc 1 (2 * n + 1 - r),
              stdM n (2 * n + 1 - s + 1)
                (finInsert r s (fun v : ℂ × ℂ => -v) (stdM n s (finSlice r s x)) x)) =
            (if r < 2 * n then
              stdM n (2 * n + 1 - 2 + 1)
                (finInsert r 2 (fun v => -v) (stdM n 2 (finSlice r 2 x)) x)
             else 0) +
            (if r < 2 then
              stdM n (2 * n + 1 - 2 * n + 1)
                (finInsert r (2 * n) (fun v => -v) (stdM n (2 * n) (finSlice r (2 * n) x)) x)
             else 0) := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hsub : ∀ s ∈ Finset.Icc 1 (2 * n + 1 - r), s ≠ 2 → s ≠ 2 * n →
              stdM n (2 * n + 1 - s + 1)
                (finInsert r s (fun v : ℂ × ℂ => -v) (stdM n s (finSlice r s x)) x) = 0 :=
            fun s hs hs2 hs2n =>
              hterm_zero r (Finset.mem_range.mpr hr) s hs (Or.inl ⟨hs2, hs2n⟩)
          have hne22n : (2 : ℕ) ≠ 2 * n := by omega
          by_cases hr2 : r < 2
          · have hr2n : r < 2 * n := by omega
            rw [if_pos hr2n, if_pos hr2]
            have hmem2 : 2 ∈ Finset.Icc 1 (2 * n + 1 - r) := by rw [Finset.mem_Icc]; omega
            have hmem2n : 2 * n ∈ Finset.Icc 1 (2 * n + 1 - r) := by rw [Finset.mem_Icc]; omega
            rw [← Finset.add_sum_erase _ _ hmem2]
            have hmem2n' : 2 * n ∈ (Finset.Icc 1 (2 * n + 1 - r)).erase 2 :=
              Finset.mem_erase.mpr ⟨hne22n.symm, hmem2n⟩
            rw [← Finset.add_sum_erase _ _ hmem2n']
            have hzero : ∑ s ∈ ((Finset.Icc 1 (2 * n + 1 - r)).erase 2).erase (2 * n),
                stdM n (2 * n + 1 - s + 1)
                  (finInsert r s (fun v : ℂ × ℂ => -v)
                    (stdM n s (finSlice r s x)) x) = 0 := by
              refine Finset.sum_eq_zero fun s hs => ?_
              simp only [Finset.mem_erase] at hs
              exact hsub s hs.2.2 hs.2.1 hs.1
            rw [hzero, add_zero]
          · by_cases hr2n : r < 2 * n
            · rw [if_pos hr2n, if_neg hr2, add_zero]
              refine Finset.sum_eq_single 2 ?_ ?_
              · intro s hs hs2
                exact hsub s hs hs2 (by rw [Finset.mem_Icc] at hs; omega)
              · intro h2; exfalso; apply h2; rw [Finset.mem_Icc]; omega
            · rw [if_neg hr2n, if_neg hr2, add_zero]
              refine Finset.sum_eq_zero fun s hs => ?_
              exact hsub s hs (by rw [Finset.mem_Icc] at hs; omega)
                (by rw [Finset.mem_Icc] at hs; omega)
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        have hpart1 :
            (∑ r ∈ Finset.range (2 * n + 1),
              if r < 2 * n then
                stdM n (2 * n + 1 - 2 + 1)
                  (finInsert r 2 (fun v => -v) (stdM n 2 (finSlice r 2 x)) x)
              else 0) =
            (term1 0 x - term1 (2 * n) x, 0) := by
          rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
          have hcongr : ∀ r ∈ Finset.range (2 * n),
              (if r < 2 * n then
                stdM n (2 * n + 1 - 2 + 1)
                  (finInsert r 2 (fun v => -v) (stdM n 2 (finSlice r 2 x)) x)
               else 0) =
              (prod2 (finInsert r 2 (fun v => -v)
                (mul2 (finSlice r 2 x 0) (finSlice r 2 x 1)) x), 0) := by
            intro r hr
            rw [Finset.mem_range] at hr
            rw [if_pos hr, stdM_eq_two_mul hn (by omega), stdM_two]
          rw [Finset.sum_congr rfl hcongr]
          have hsum := sum_prod2_insert_m2 (by omega : 2 ≤ 2 * n + 1) x
          have hsub : 2 * n + 1 - 1 = 2 * n := by omega
          have hev : (-1 : ℂ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
          rw [hsub, hev, one_mul] at hsum
          ext
          · simp only [Prod.fst_sum]; exact hsum
          · simp [Prod.snd_sum]
        have hpart2 :
            (∑ r ∈ Finset.range (2 * n + 1),
              if r < 2 then
                stdM n (2 * n + 1 - 2 * n + 1)
                  (finInsert r (2 * n) (fun v => -v)
                    (stdM n (2 * n) (finSlice r (2 * n) x)) x)
              else 0) =
            (term1 (2 * n) x - term1 0 x, 0) := by
          have hfilt : (∑ r ∈ Finset.range (2 * n + 1),
              if r < 2 then
                stdM n (2 * n + 1 - 2 * n + 1)
                  (finInsert r (2 * n) (fun v => -v)
                    (stdM n (2 * n) (finSlice r (2 * n) x)) x)
              else 0) =
            stdM n (2 * n + 1 - 2 * n + 1) (finInsert 0 (2 * n) (fun v => -v)
              (stdM n (2 * n) (finSlice 0 (2 * n) x)) x) +
            stdM n (2 * n + 1 - 2 * n + 1) (finInsert 1 (2 * n) (fun v => -v)
              (stdM n (2 * n) (finSlice 1 (2 * n) x)) x) := by
            have h0m : 0 ∈ Finset.range (2 * n + 1) := by rw [Finset.mem_range]; omega
            have h1m : 1 ∈ (Finset.range (2 * n + 1)).erase 0 := by
              rw [Finset.mem_erase, Finset.mem_range]; omega
            rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h1m]
            have hz : ∑ r ∈ ((Finset.range (2 * n + 1)).erase 0).erase 1,
                (if r < 2 then
                  stdM n (2 * n + 1 - 2 * n + 1) (finInsert r (2 * n) (fun v => -v)
                    (stdM n (2 * n) (finSlice r (2 * n) x)) x)
                 else 0) = 0 := by
              refine Finset.sum_eq_zero fun r hr => ?_
              simp only [Finset.mem_erase] at hr
              rw [if_neg (by omega)]
            rw [hz, add_zero, if_pos (by omega), if_pos (by omega)]
          rw [hfilt, stdM_eq_two (k := 2 * n + 1 - 2 * n + 1) (by omega),
              stdM_eq_two (k := 2 * n + 1 - 2 * n + 1) (by omega),
              stdM_two_mul hn, stdM_two_mul hn]
          have ha0 : finInsert 0 (2 * n) (fun v => -v)
              (prod2 (finSlice 0 (2 * n) x), 0) x ⟨0, by omega⟩ =
              (prod2 (finSlice 0 (2 * n) x), 0) := by
            simp [finInsert]
          have ha1 : finInsert 0 (2 * n) (fun v => -v)
              (prod2 (finSlice 0 (2 * n) x), 0) x ⟨1, by omega⟩ = x ⟨2 * n, by omega⟩ := by
            simp [finInsert]
          have hb0 : finInsert 1 (2 * n) (fun v => -v)
              (prod2 (finSlice 1 (2 * n) x), 0) x ⟨0, by omega⟩ = -(x ⟨0, by omega⟩) := by
            simp [finInsert]
          have hb1 : finInsert 1 (2 * n) (fun v => -v)
              (prod2 (finSlice 1 (2 * n) x), 0) x ⟨1, by omega⟩ =
              (prod2 (finSlice 1 (2 * n) x), 0) := by
            simp [finInsert]
          rw [ha0, ha1, hb0, hb1]
          have hp0 : prod2 (finSlice 0 (2 * n) x) = prod2Ex (2 * n) x := by
            rw [prod2_finSlice_zero (by omega)]
            simpa using prod2_finTake_pred (k := 2 * n + 1) (by omega) x
          have hp1 : prod2 (finSlice 1 (2 * n) x) = prod2Ex 0 x := by
            simpa using prod2_finSlice_one (k := 2 * n + 1) (by omega) x
          rw [hp0, hp1]
          have htot0 := prod2_eq_mul_prod2Ex (⟨0, by omega⟩ : Fin (2 * n + 1)) x
          have htot1 := prod2_eq_mul_prod2Ex (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) x
          ext
          · simp [mul2, term1]; ring
          · simp only [Prod.snd_add, mul2, Prod.snd_neg, zero_mul, add_zero]
            linear_combination htot0 - htot1
        rw [hpart1, hpart2]
        ext <;> simp
      · by_cases hk4n : k = 4 * n - 1
        · subst hk4n
          refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
          by_cases hs2n : s = 2 * n
          · subst hs2n
            rw [Finset.mem_range] at hr
            rw [Finset.mem_Icc] at hs
            rw [stdM_eq_two_mul hn (by omega), stdM_two_mul hn]
            ext
            · exact prod2_insert_zero_snd r (2 * n) (by omega) (by omega) _ x
            · rfl
          · exact hterm_zero r hr s hs (by
              rw [Finset.mem_Icc] at hs
              by_cases hs2 : s = 2
              · right; omega
              · left; exact ⟨hs2, hs2n⟩)
        · refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
          exact hterm_zero r hr s hs (by
            rw [Finset.mem_Icc] at hs
            by_cases hs2 : s = 2
            · right; omega
            · by_cases hs2n : s = 2 * n
              · right; omega
              · left; exact ⟨hs2, hs2n⟩)

lemma isAnAlgebra_stdAn (n : ℕ) (hn : 1 < n) : IsAnAlgebra n (stdAn n hn) := by
  unfold IsAnAlgebra
  dsimp only [stdAn]
  refine ⟨((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (1 : ℂ)), ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : g 0 = 0 := by
      have := congrArg Prod.fst hg
      simpa [Fin.sum_univ_two] using this
    have h2 : g 1 = 0 := by
      have := congrArg Prod.snd hg
      simpa [Fin.sum_univ_two] using this
    fin_cases i
    · exact h1
    · exact h2
  · rw [eq_top_iff]
    intro x _
    have hx : x = x.1 • ((1 : ℂ), (0 : ℂ)) + x.2 • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro x
    constructor
    · rw [stdM_two]; ext <;> simp [mul2]
    · rw [stdM_two]; ext <;> simp [mul2]
  · rw [stdM_two]; ext <;> simp [mul2]
  · rw [stdM_two_mul hn]; ext <;> simp [prod2]
  · intro x ⟨i, hi⟩
    rw [stdM_two_mul hn]
    ext
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · rfl
  · intro k h2 h2n
    exact stdM_ne h2 h2n

/-! ### Section 3: Strict `A_∞`-Isomorphism Transfer of `IsPerfect` -/

/-- A strict isomorphism of `ℤ/2ℤ`-graded `A_∞`-algebras `A ≃ B`. -/
structure StrictIso (A B : AInfAlg) where
  equiv : A.Carrier ≃ₗ[ℂ] B.Carrier
  map_parity : ∀ x, equiv (A.parity x) = B.parity (equiv x)
  map_m : ∀ k (x : Fin k → A.Carrier), equiv (A.m k x) = B.m k (fun i => equiv (x i))

lemma StrictIso.map_rparity {A B : AInfAlg} (φ : StrictIso A B) (x : A.Carrier) :
    φ.equiv (A.rparity x) = B.rparity (φ.equiv x) := by
  simp [AInfAlg.rparity, φ.map_parity]

/-- Pull back a multilinear map on `Fin k → B` along `φ : A ≃ₗ B`. -/
def compML {A B W : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup W] [Module ℂ W] (φ : A →ₗ[ℂ] B) {k : ℕ}
    (F : MultilinearMap ℂ (fun _ : Fin k => B) W) :
    MultilinearMap ℂ (fun _ : Fin k => A) W :=
  F.compLinearMap (fun _ => φ)

/-- Pull back a bimodule curried multilinear family along `φ : A ≃ₗ B`. -/
def pullbackMap {A B : AInfAlg} (φ : A.Carrier →ₗ[ℂ] B.Carrier)
    {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (F : (r s : ℕ) → MultilinearMap ℂ (fun _ : Fin r => B.Carrier)
      (M →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => B.Carrier) N)) (r s : ℕ) :
    MultilinearMap ℂ (fun _ : Fin r => A.Carrier)
      (M →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => A.Carrier) N) :=
  ((LinearMap.llcomp ℂ M
      (MultilinearMap ℂ (fun _ : Fin s => B.Carrier) N)
      (MultilinearMap ℂ (fun _ : Fin s => A.Carrier) N)
      ({ toFun := fun g => g.compLinearMap (fun _ => φ)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        MultilinearMap ℂ (fun _ : Fin s => B.Carrier) N →ₗ[ℂ]
        MultilinearMap ℂ (fun _ : Fin s => A.Carrier) N)).compMultilinearMap (F r s)).compLinearMap
    (fun _ => φ)

@[simp]
lemma pullbackMap_apply {A B : AInfAlg} (φ : A.Carrier →ₗ[ℂ] B.Carrier)
    {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (F : (r s : ℕ) → MultilinearMap ℂ (fun _ : Fin r => B.Carrier)
      (M →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => B.Carrier) N))
    (r s : ℕ) (xs : Fin r → A.Carrier) (m : M) (ys : Fin s → A.Carrier) :
    pullbackMap φ F r s xs m ys = F r s (fun i => φ (xs i)) m (fun j => φ (ys j)) := rfl

lemma map_finTake_apply {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φ : V ≃ₗ[ℂ] W) {k : ℕ} (r : ℕ) (x : Fin k → V) (i : Fin r) :
    φ (finTake r x i) = finTake r (fun j => φ (x j)) i := by
  simp only [finTake]; split_ifs <;> simp

lemma map_finTake {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φ : V ≃ₗ[ℂ] W) {k : ℕ} (r : ℕ) (x : Fin k → V) :
    (fun i => φ (finTake r x i)) = finTake r (fun j => φ (x j)) := by
  ext i; exact map_finTake_apply φ r x i

lemma map_finDrop {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φ : V ≃ₗ[ℂ] W) {k : ℕ} (r : ℕ) (x : Fin k → V) :
    (fun i => φ (finDrop r x i)) = finDrop r (fun j => φ (x j)) := by
  ext i; simp only [finDrop]; split_ifs <;> simp

lemma map_finSlice {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φ : V ≃ₗ[ℂ] W) {k : ℕ} (r s : ℕ) (x : Fin k → V) :
    (fun i => φ (finSlice r s x i)) = finSlice r s (fun j => φ (x j)) := by
  ext i; simp only [finSlice]; split_ifs <;> simp

lemma map_finInsert {A B : AInfAlg} (φ : StrictIso A B) {k : ℕ}
    (r s : ℕ) (mid : A.Carrier) (x : Fin k → A.Carrier) :
    (fun i => φ.equiv (finInsert r s A.rparity mid x i)) =
    finInsert r s B.rparity (φ.equiv mid) (fun j => φ.equiv (x j)) := by
  ext i
  simp only [finInsert]
  split_ifs <;> simp [φ.map_rparity]

lemma map_finSnoc {V W : Type*} (φ : V → W) {r : ℕ} (xs : Fin r → V) (a : V) :
    (fun i => φ (finSnoc xs a i)) = finSnoc (fun j => φ (xs j)) (φ a) := by
  ext i; simp only [finSnoc]; split_ifs <;> rfl

lemma map_finCons {V W : Type*} (φ : V → W) {s : ℕ} (b : V) (ys : Fin s → V) :
    (fun i => φ (finCons b ys i)) = finCons (φ b) (fun j => φ (ys j)) := by
  ext i; simp only [finCons]; split_ifs <;> rfl

lemma map_finConcat3 {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (φ : V ≃ₗ[ℂ] W) {r s : ℕ} (xs : Fin r → V) (m : V) (ys : Fin s → V) :
    (fun i => φ (finConcat3 xs m ys i)) =
    finConcat3 (fun i => φ (xs i)) (φ m) (fun j => φ (ys j)) := by
  ext i; simp only [finConcat3]; split_ifs <;> simp

/-- Pull back an `A_∞`-bimodule over `B` along a strict isomorphism `φ : A ≃ B`. -/
abbrev pullbackBimod {A B : AInfAlg} (φ : StrictIso A B) (M : AInfBimodule B) : AInfBimodule A where
  Carrier := M.Carrier
  parity := M.parity
  parity_inv := M.parity_inv
  mu := pullbackMap φ.equiv.toLinearMap M.mu
  mu_parity r s xs m ys := by
    change M.parity (M.mu r s (fun i => φ.equiv (xs i)) m (fun j => φ.equiv (ys j))) =
      (-1 : ℂ) ^ (r + s + 1) •
        M.mu r s (fun i => φ.equiv (A.parity (xs i))) (M.parity m)
          (fun j => φ.equiv (A.parity (ys j)))
    simp only [φ.map_parity]
    exact M.mu_parity r s (fun i => φ.equiv (xs i)) m (fun j => φ.equiv (ys j))
  bimod_axiom r s xs m ys := by
    have h := M.bimod_axiom r s (fun i => φ.equiv (xs i)) m (fun j => φ.equiv (ys j))
    dsimp only [pullbackMap_apply, LinearEquiv.coe_toLinearMap]
    simp only [φ.map_rparity, φ.map_m, map_finTake_apply φ.equiv,
      map_finDrop φ.equiv, map_finSlice φ.equiv, map_finInsert φ]
    exact h

/-- Pull back a closed bimodule morphism along `φ : A ≃ B`. -/
abbrev pullbackHom {A B : AInfAlg} (φ : StrictIso A B) {M N : AInfBimodule B}
    (f : BimodHom B M N) : BimodHom A (pullbackBimod φ M) (pullbackBimod φ N) where
  map := pullbackMap φ.equiv.toLinearMap f.map
  map_parity r s xs m ys := by
    change N.parity (f.map r s (fun i => φ.equiv (xs i)) m (fun j => φ.equiv (ys j))) =
      (-1 : ℂ) ^ (r + s) •
        f.map r s (fun i => φ.equiv (A.parity (xs i))) (M.parity m)
          (fun j => φ.equiv (A.parity (ys j)))
    simp only [φ.map_parity]
    exact f.map_parity r s (fun i => φ.equiv (xs i)) m (fun j => φ.equiv (ys j))
  closed r s xs m ys := by
    have h := f.closed r s (fun i => φ.equiv (xs i)) m (fun j => φ.equiv (ys j))
    dsimp only [pullbackBimod, pullbackMap_apply, LinearEquiv.coe_toLinearMap,
      AInfBimodule.rparity]
    simp only [φ.map_rparity, φ.map_m, map_finTake_apply φ.equiv,
      map_finDrop φ.equiv, map_finSlice φ.equiv, map_finInsert φ]
    exact h

/-- Pull back a degree-1 pre-morphism along `φ : A ≃ B`. -/
abbrev pullbackPreHom {A B : AInfAlg} (φ : StrictIso A B) {M N : AInfBimodule B}
    (h : BimodPreHom B M N) : BimodPreHom A (pullbackBimod φ M) (pullbackBimod φ N) where
  map := pullbackMap φ.equiv.toLinearMap h.map
  map_parity r s xs m ys := by
    change N.parity (h.map r s (fun i => φ.equiv (xs i)) m (fun j => φ.equiv (ys j))) =
      (-1 : ℂ) ^ (r + s + 1) •
        h.map r s (fun i => φ.equiv (A.parity (xs i))) (M.parity m)
          (fun j => φ.equiv (A.parity (ys j)))
    simp only [φ.map_parity]
    exact h.map_parity r s (fun i => φ.equiv (xs i)) m (fun j => φ.equiv (ys j))

lemma isPerfect_pullback {A B : AInfAlg} (φ : StrictIso A B) {M : AInfBimodule B}
    (hM : IsPerfect B M) : IsPerfect A (pullbackBimod φ M) := by
  induction hM with
  | free hF =>
    rcases hF with ⟨e, hpar, hmu⟩
    refine IsPerfect.free ⟨(TensorProduct.congr φ.equiv φ.equiv).trans e, ?_, ?_⟩
    · intro a b
      dsimp only [pullbackBimod, LinearEquiv.trans_apply]
      rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, hpar, φ.map_parity, φ.map_parity]
    · intro r s xs a b ys
      dsimp only [pullbackBimod, pullbackMap_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply]
      rw [TensorProduct.congr_tmul, hmu]
      simp only [TensorProduct.congr_tmul, φ.map_m, φ.map_parity, map_finSnoc, map_finCons]
  | shift _ hS ih =>
    rcases hS with ⟨e, hpar, hmu⟩
    refine IsPerfect.shift ih ⟨e, hpar, ?_⟩
    intro r s xs m ys
    dsimp only [pullbackBimod, pullbackMap_apply, LinearEquiv.coe_toLinearMap]
    simp only [φ.map_rparity]
    exact hmu r s (fun i => φ.equiv (xs i)) m (fun j => φ.equiv (ys j))
  | cone f _ _ hC ihM ihN =>
    rcases hC with ⟨e, hpar, hmu⟩
    refine IsPerfect.cone (pullbackHom φ f) ihM ihN ⟨e, hpar, ?_⟩
    intro r s xs m n ys
    dsimp only [pullbackBimod, pullbackHom, pullbackMap_apply, LinearEquiv.coe_toLinearMap]
    simp only [φ.map_rparity]
    exact hmu r s (fun i => φ.equiv (xs i)) m n (fun j => φ.equiv (ys j))
  | retract _ hR ih =>
    rcases hR with ⟨i, p, h, hret⟩
    refine IsPerfect.retract ih ⟨pullbackHom φ i, pullbackHom φ p, pullbackPreHom φ h, ?_⟩
    intro r s xs m ys
    have hr := hret r s (fun t => φ.equiv (xs t)) m (fun t => φ.equiv (ys t))
    dsimp only [pullbackBimod, pullbackHom, pullbackPreHom, pullbackMap_apply,
      LinearEquiv.coe_toLinearMap, dPreHom, AInfBimodule.rparity]
    simp only [φ.map_rparity, φ.map_m, map_finTake_apply φ.equiv,
      map_finDrop φ.equiv, map_finSlice φ.equiv, map_finInsert φ]
    exact hr

/-- Every realization `A` of `A_n` (`n > 1`) is strictly isomorphic to `stdAn n hn`. -/
lemma exists_strictIsoStdAn {n : ℕ} (hn : 1 < n) {A : AInfAlg} (hA : IsAnAlgebra n A) :
    Nonempty (StrictIso A (stdAn n hn)) := by
  rcases hA with ⟨one, e, hli, hspan, hpar1, hpare, hm2u, hm2ee, hm2ne, hm2n1, hmk⟩
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range ![one, e]) := by
    rw [← hspan]
    refine Submodule.span_mono ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  let b : Module.Basis (Fin 2) ℂ A.Carrier := Module.Basis.mk hli hsp
  have hb0 : b 0 = one := by simp [b]
  have hb1 : b 1 = e := by simp [b]
  let equiv : A.Carrier ≃ₗ[ℂ] (ℂ × ℂ) :=
    b.equivFun.trans
      { toFun := fun f => (f 0, f 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun p => ![p.1, p.2]
        left_inv := fun f => by ext i; fin_cases i <;> rfl
        right_inv := fun p => by ext <;> rfl }
  have hexpand : ∀ x : A.Carrier, x = (equiv x).1 • one + (equiv x).2 • e := by
    intro x
    have := (b.sum_repr x).symm
    rw [Fin.sum_univ_two, hb0, hb1] at this
    exact this
  have hpar_eq : ∀ x : A.Carrier, equiv (A.parity x) = equiv x := by
    intro x
    have hx := hexpand x
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, hpar1, hpare, ← hx]
  have hm_eq : ∀ k (x : Fin k → A.Carrier), equiv (A.m k x) = stdM n k (fun i => equiv (x i)) := by
    intro k x
    by_cases h2 : k = 2
    · subst h2
      have hx0 := hexpand (x 0)
      have hx1 := hexpand (x 1)
      have hvec : x = ![((equiv (x 0)).1 • one + (equiv (x 0)).2 • e),
                        ((equiv (x 1)).1 • one + (equiv (x 1)).2 • e)] := by
        ext i; fin_cases i
        · exact hx0
        · exact hx1
      have hmul : A.m 2 x =
          ((equiv (x 0)).1 * (equiv (x 1)).1) • one +
          ((equiv (x 0)).1 * (equiv (x 1)).2 + (equiv (x 0)).2 * (equiv (x 1)).1) • e := by
        conv_lhs => rw [hvec]
        have hu1 : ∀ a b c d : ℂ,
            A.m 2 ![a • one + b • e, c • one + d • e] =
            (a * c) • one + (a * d + b * c) • e := by
          intro a b c d
          have s1 : ![a • one + b • e, c • one + d • e] =
              Function.update ![a • one + b • e, c • one + d • e] 0 (a • one + b • e) := by
            ext i; fin_cases i <;> rfl
          rw [s1, (A.m 2).map_update_add]
          have t1 : Function.update ![a • one + b • e, c • one + d • e] 0 (a • one) =
              Function.update ![a • one, c • one + d • e] 0 (a • one) := by
            ext i; fin_cases i <;> rfl
          have t2 : Function.update ![a • one + b • e, c • one + d • e] 0 (b • e) =
              Function.update ![b • e, c • one + d • e] 0 (b • e) := by
            ext i; fin_cases i <;> rfl
          rw [t1, t2, (A.m 2).map_update_smul, (A.m 2).map_update_smul]
          have u1 : Function.update ![a • one, c • one + d • e] 0 one =
              ![one, c • one + d • e] := by ext i; fin_cases i <;> rfl
          have u2 : Function.update ![b • e, c • one + d • e] 0 e =
              Function.update ![e, c • one + d • e] 1 (c • one + d • e) := by
            ext i; fin_cases i <;> rfl
          rw [u1, (hm2u _).1, u2, (A.m 2).map_update_add]
          have v1 : Function.update ![e, c • one + d • e] 1 (c • one) =
              Function.update ![e, one] 1 (c • one) := by ext i; fin_cases i <;> rfl
          have v2 : Function.update ![e, c • one + d • e] 1 (d • e) =
              Function.update ![e, e] 1 (d • e) := by ext i; fin_cases i <;> rfl
          rw [v1, v2, (A.m 2).map_update_smul, (A.m 2).map_update_smul]
          have w1 : Function.update ![e, one] 1 one = ![e, one] := by ext i; fin_cases i <;> rfl
          have w2 : Function.update ![e, e] 1 e = ![e, e] := by ext i; fin_cases i <;> rfl
          rw [w1, w2, (hm2u e).2, hm2ee, smul_zero, add_zero, smul_add, smul_smul, smul_smul,
            smul_smul, add_smul]
          abel
        exact hu1 _ _ _ _
      rw [hmul, map_add, map_smul, map_smul]
      have he1 : equiv one = (1, 0) := by rw [← hb0]; ext <;> simp [equiv]
      have hee : equiv e = (0, 1) := by rw [← hb1]; ext <;> simp [equiv]
      rw [he1, hee, stdM_two]
      ext <;> simp [mul2]
    · by_cases h2n : k = 2 * n
      · subst h2n
        have hstep : ∀ d : ℕ, d ≤ 2 * n →
            ∀ (y : Fin (2 * n) → A.Carrier),
              (∀ i : Fin (2 * n), i.val < 2 * n - d → y i = e) →
              A.m (2 * n) y =
                (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * n) => 2 * n - d ≤ i.val),
                  (equiv (y i)).2) • one := by
          intro d
          induction d with
          | zero =>
            intro _ y hy
            have hy_eq : y = fun _ => e := funext fun i => hy i (by omega)
            rw [hy_eq, hm2ne]
            have hempty : Finset.univ.filter (fun i : Fin (2 * n) => 2 * n - 0 ≤ i.val) = ∅ := by
              ext i; simp
            rw [hempty, Finset.prod_empty, one_smul]
          | succ d ih =>
            intro hd y hy
            set m := 2 * n - (d + 1)
            have hm_lt : m < 2 * n := by omega
            let im : Fin (2 * n) := ⟨m, hm_lt⟩
            have hym :
                y = Function.update y im ((equiv (y im)).1 • one + (equiv (y im)).2 • e) := by
              ext i
              by_cases hi : i = im
              · subst hi; simp [← hexpand]
              · simp [Function.update_of_ne hi]
            conv_lhs => rw [hym]
            rw [(A.m (2 * n)).map_update_add, (A.m (2 * n)).map_update_smul,
                (A.m (2 * n)).map_update_smul]
            have hz : A.m (2 * n) (Function.update y im one) = 0 :=
              hm2n1 _ ⟨im, by simp⟩
            rw [hz, smul_zero, zero_add]
            have hy' : ∀ i : Fin (2 * n), i.val < 2 * n - d → Function.update y im e i = e := by
              intro i hi
              by_cases him : i = im
              · subst him; simp
              · rw [Function.update_of_ne him]
                apply hy i
                have : i.val ≠ m := fun h => him (Fin.ext h)
                omega
            rw [ih (by omega) _ hy', smul_smul]
            congr 1
            have hmem : im ∈ Finset.univ.filter (fun i : Fin (2 * n) => m ≤ i.val) := by
              simp [im]
            rw [← Finset.mul_prod_erase _ _ hmem]
            congr 1
            refine Finset.prod_congr ?_ (fun i hi => ?_)
            · ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                ne_eq, Fin.ext_iff, im]
              omega
            · rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hm := hstep (2 * n) le_rfl x (fun _ hi => by omega)
        simp only [Nat.sub_self, Nat.zero_le, Finset.filter_true] at hm
        rw [hm, map_smul]
        have he1 : equiv one = (1, 0) := by rw [← hb0]; ext <;> simp [equiv]
        rw [he1, stdM_two_mul hn]
        ext <;> simp [prod2]
      · simp [hmk k h2 h2n, stdM_apply_ne h2 h2n]
  exact ⟨⟨equiv, hpar_eq, hm_eq⟩⟩

/-! ### Section 4: Multilinear Building Blocks, `stdDiag`, `shiftedFree`, and `truncBar` -/

/-- Strict (0-higher-component) bimodule map induced by a linear map `g : P →ₗ Q`. -/
def mkStrictMap {A : AInfAlg} {P Q : Type*} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] (g : P →ₗ[ℂ] Q) (r s : ℕ) :
    MultilinearMap ℂ (fun _ : Fin r => A.Carrier)
      (P →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => A.Carrier) Q) :=
  if h : r = 0 ∧ s = 0 then
    { toFun := fun _ =>
        { toFun := fun p =>
            { toFun := fun _ => g p
              map_update_add' := fun _ i => by exfalso; exact absurd i.isLt (by omega)
              map_update_smul' := fun _ i => by exfalso; exact absurd i.isLt (by omega) }
          map_add' := fun p₁ p₂ => by ext _; exact map_add g p₁ p₂
          map_smul' := fun c p => by ext _; exact map_smul g c p }
      map_update_add' := fun _ i => by exfalso; exact absurd i.isLt (by omega)
      map_update_smul' := fun _ i => by exfalso; exact absurd i.isLt (by omega) }
  else 0

lemma mkStrictMap_apply {A : AInfAlg} {P Q : Type*} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] (g : P →ₗ[ℂ] Q) (r s : ℕ)
    (xs : Fin r → A.Carrier) (p : P) (ys : Fin s → A.Carrier) :
    mkStrictMap (A := A) g r s xs p ys = if r = 0 ∧ s = 0 then g p else 0 := by
  unfold mkStrictMap
  split_ifs <;> rfl

/-- Closed strict bimodule morphism from a linear equiv commuting with `parity` and `mu`. -/
def mkStrictHom {A : AInfAlg} {P Q : AInfBimodule A} (g : P.Carrier ≃ₗ[ℂ] Q.Carrier)
    (hgpar : ∀ p, Q.parity (g p) = g (P.parity p))
    (hgmu : ∀ r s xs p ys, Q.mu r s xs (g p) ys = g (P.mu r s xs p ys)) :
    BimodHom A P Q where
  map := mkStrictMap g.toLinearMap
  map_parity r s xs p ys := by
    simp only [mkStrictMap_apply, LinearEquiv.coe_toLinearMap]
    by_cases h : r = 0 ∧ s = 0
    · rcases h with ⟨rfl, rfl⟩; simp [hgpar]
    · simp [h]
  closed r s xs p ys := by
    simp only [mkStrictMap_apply, LinearEquiv.coe_toLinearMap]
    have h1 : (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        Q.mu r1 (s - s1) (finTake r1 xs)
          (if r - r1 = 0 ∧ s1 = 0 then g p else 0) (finDrop s1 ys)) =
        Q.mu r s xs (g p) ys := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single 0]
        · simp only [Nat.sub_self, Nat.sub_zero, and_self, ↓reduceIte]
          have ht : finTake r xs = xs := funext fun i => by simp [finTake, i.isLt]
          have hd : finDrop 0 ys = ys := funext fun i => by simp [finDrop]
          rw [ht, hd]
        · intro s1 _ hs1; simp [hs1]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos s))
      · intro r1 hr1 hne
        refine Finset.sum_eq_zero fun s1 _ => ?_
        rw [Finset.mem_range] at hr1
        have : ¬(r - r1 = 0 ∧ s1 = 0) := by omega
        simp [this]
      · intro hr; exfalso; exact hr (Finset.mem_range.mpr (Nat.lt_succ_self r))
    have h2 : (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        if r1 = 0 ∧ s - s1 = 0 then
          g (P.mu (r - r1) s1 (finDrop r1 xs) p (finTake s1 ys))
        else 0) =
        g (P.mu r s xs p ys) := by
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single s]
        · simp only [Nat.sub_zero, Nat.sub_self, and_self, ↓reduceIte]
          have hd : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
          have ht : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
          rw [hd, ht]
        · intro s1 hs1 hne
          rw [Finset.mem_range] at hs1
          have hne' : s - s1 ≠ 0 := by omega
          simp [hne']
        · intro hs; exfalso; exact hs (Finset.mem_range.mpr (Nat.lt_succ_self s))
      · intro r1 _ hne
        refine Finset.sum_eq_zero fun s1 _ => ?_
        simp [hne]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
    have h3 : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        if r - j + 1 = 0 ∧ s = 0 then g p else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp
    have h4 : (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        if r = 0 ∧ s - j + 1 = 0 then g (P.rparity p) else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp
    rw [h1, h2, h3, h4, hgmu, sub_self, sub_zero, sub_zero]

/-- Strict isomorphism of `A_∞`-bimodules transfers `IsPerfect` (via a strict retract `h = 0`). -/
lemma isPerfect_of_strictIsoBimod {A : AInfAlg} {M N : AInfBimodule A}
    (e : M.Carrier ≃ₗ[ℂ] N.Carrier)
    (hpar : ∀ m, N.parity (e m) = e (M.parity m))
    (hmu : ∀ r s xs m ys, N.mu r s xs (e m) ys = e (M.mu r s xs m ys))
    (hN : IsPerfect A N) : IsPerfect A M := by
  have hpar_symm : ∀ n, M.parity (e.symm n) = e.symm (N.parity n) := fun n =>
    e.injective (by rw [← hpar, e.apply_symm_apply, e.apply_symm_apply])
  have hmu_symm : ∀ r s xs n ys, M.mu r s xs (e.symm n) ys = e.symm (N.mu r s xs n ys) :=
    fun r s xs n ys => e.injective (by rw [← hmu, e.apply_symm_apply, e.apply_symm_apply])
  refine IsPerfect.retract hN ⟨mkStrictHom e hpar hmu, mkStrictHom e.symm hpar_symm hmu_symm,
    ⟨fun _ _ => 0, fun _ _ _ _ _ => by simp⟩, ?_⟩
  intro r s xs m ys
  have hd : dPreHom A M M ⟨fun _ _ => 0, fun _ _ _ _ _ => by simp⟩ r s xs m ys = 0 := by
    simp [dPreHom]
  rw [hd]
  simp only [mkStrictHom, mkStrictMap_apply, LinearEquiv.coe_toLinearMap]
  by_cases h : r = 0 ∧ s = 0
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [if_neg h, sub_zero]
    refine Finset.sum_eq_zero fun r1 hr1 => Finset.sum_eq_zero fun s1 hs1 => ?_
    rw [Finset.mem_range] at hr1 hs1
    by_cases h1 : r1 = 0 ∧ s - s1 = 0
    · have h2 : ¬(r - r1 = 0 ∧ s1 = 0) := by omega
      rw [if_pos h1, if_neg h2, map_zero]
    · rw [if_neg h1]

/-- Multilinear map `(xs, m, ys) ↦ (prod2 xs * prod2 ys) • L m`. -/
def mkProdMap {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (r s : ℕ) (L : M →ₗ[ℂ] N) :
    MultilinearMap ℂ (fun _ : Fin r => ℂ × ℂ)
      (M →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => ℂ × ℂ) N) where
  toFun xs :=
    { toFun := fun m =>
        { toFun := fun ys => (prod2 xs * prod2 ys) • L m
          map_update_add' := fun ys i u v => by
            have hadd : prod2 (Function.update ys i (u + v)) =
                prod2 (Function.update ys i u) + prod2 (Function.update ys i v) := by
              unfold prod2
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              have hc : ∀ w : ℂ × ℂ,
                  (∏ j ∈ Finset.univ.erase i, (Function.update ys i w j).2) =
                  ∏ j ∈ Finset.univ.erase i, (ys j).2 := fun w =>
                Finset.prod_congr rfl (fun j hj => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
              rw [hc, hc, hc, Function.update_self, Function.update_self,
                  Function.update_self, Prod.snd_add, add_mul]
            rw [hadd, mul_add, add_smul]
          map_update_smul' := fun ys i c u => by
            have hsmul : prod2 (Function.update ys i (c • u)) =
                c * prod2 (Function.update ys i u) := by
              unfold prod2
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              have hc : ∀ w : ℂ × ℂ,
                  (∏ j ∈ Finset.univ.erase i, (Function.update ys i w j).2) =
                  ∏ j ∈ Finset.univ.erase i, (ys j).2 := fun w =>
                Finset.prod_congr rfl (fun j hj => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
              rw [hc, hc, Function.update_self, Function.update_self]
              change (c * u.2) * _ = _; ring
            rw [hsmul, show prod2 xs * (c * prod2 (Function.update ys i u)) =
              c * (prod2 xs * prod2 (Function.update ys i u)) by ring, mul_smul] }
      map_add' := fun m₁ m₂ => by ext ys; simp [smul_add]
      map_smul' := fun c m => by
        ext ys
        change (prod2 xs * prod2 ys) • L (c • m) = c • ((prod2 xs * prod2 ys) • L m)
        rw [map_smul, smul_comm] }
  map_update_add' := fun xs i u v => by
    ext m ys
    have hadd : prod2 (Function.update xs i (u + v)) =
        prod2 (Function.update xs i u) + prod2 (Function.update xs i v) := by
      unfold prod2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hc : ∀ w : ℂ × ℂ,
          (∏ j ∈ Finset.univ.erase i, (Function.update xs i w j).2) =
          ∏ j ∈ Finset.univ.erase i, (xs j).2 := fun w =>
        Finset.prod_congr rfl (fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      rw [hc, hc, hc, Function.update_self, Function.update_self,
          Function.update_self, Prod.snd_add, add_mul]
    change (prod2 (Function.update xs i (u + v)) * prod2 ys) • L m =
      (prod2 (Function.update xs i u) * prod2 ys) • L m +
      (prod2 (Function.update xs i v) * prod2 ys) • L m
    rw [hadd, add_mul, add_smul]
  map_update_smul' := fun xs i c u => by
    ext m ys
    have hsmul : prod2 (Function.update xs i (c • u)) =
        c * prod2 (Function.update xs i u) := by
      unfold prod2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hc : ∀ w : ℂ × ℂ,
          (∏ j ∈ Finset.univ.erase i, (Function.update xs i w j).2) =
          ∏ j ∈ Finset.univ.erase i, (xs j).2 := fun w =>
        Finset.prod_congr rfl (fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      rw [hc, hc, Function.update_self, Function.update_self]
      change (c * u.2) * _ = _; ring
    change (prod2 (Function.update xs i (c • u)) * prod2 ys) • L m =
      c • ((prod2 (Function.update xs i u) * prod2 ys) • L m)
    rw [hsmul, mul_assoc, mul_smul]

@[simp]
lemma mkProdMap_apply {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (r s : ℕ) (L : M →ₗ[ℂ] N) (xs : Fin r → ℂ × ℂ) (m : M) (ys : Fin s → ℂ × ℂ) :
    mkProdMap r s L xs m ys = (prod2 xs * prod2 ys) • L m := rfl

/-- Multilinear map supported at `(r = 1, s = 0)` sending `(xs, m, _) ↦ x.1 • L1 m + x.2 • L2 m`. -/
def mkLeft1Map {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (r s : ℕ) (L1 L2 : M →ₗ[ℂ] N) :
    MultilinearMap ℂ (fun _ : Fin r => ℂ × ℂ)
      (M →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => ℂ × ℂ) N) :=
  if h : r = 1 ∧ s = 0 then
    { toFun := fun xs =>
        { toFun := fun m =>
            { toFun := fun _ =>
                (xs ⟨0, by omega⟩).1 • L1 m + (xs ⟨0, by omega⟩).2 • L2 m
              map_update_add' := fun _ i _ _ => by exfalso; exact absurd i.isLt (by omega)
              map_update_smul' := fun _ i _ _ => by exfalso; exact absurd i.isLt (by omega) }
          map_add' := fun m₁ m₂ => by
            ext _
            change (xs ⟨0, by omega⟩).1 • L1 (m₁ + m₂) + (xs ⟨0, by omega⟩).2 • L2 (m₁ + m₂) =
              ((xs ⟨0, by omega⟩).1 • L1 m₁ + (xs ⟨0, by omega⟩).2 • L2 m₁) +
              ((xs ⟨0, by omega⟩).1 • L1 m₂ + (xs ⟨0, by omega⟩).2 • L2 m₂)
            rw [map_add, map_add, smul_add, smul_add]; abel
          map_smul' := fun c m => by
            ext _
            change (xs ⟨0, by omega⟩).1 • L1 (c • m) + (xs ⟨0, by omega⟩).2 • L2 (c • m) =
              c • ((xs ⟨0, by omega⟩).1 • L1 m + (xs ⟨0, by omega⟩).2 • L2 m)
            rw [map_smul, map_smul, smul_add, smul_comm (xs ⟨0, by omega⟩).1 c,
                smul_comm (xs ⟨0, by omega⟩).2 c] }
      map_update_add' := fun xs i u v => by
        ext m _
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi
        change (Function.update xs ⟨0, by omega⟩ (u + v) ⟨0, by omega⟩).1 • L1 m +
            (Function.update xs ⟨0, by omega⟩ (u + v) ⟨0, by omega⟩).2 • L2 m =
          ((Function.update xs ⟨0, by omega⟩ u ⟨0, by omega⟩).1 • L1 m +
            (Function.update xs ⟨0, by omega⟩ u ⟨0, by omega⟩).2 • L2 m) +
          ((Function.update xs ⟨0, by omega⟩ v ⟨0, by omega⟩).1 • L1 m +
            (Function.update xs ⟨0, by omega⟩ v ⟨0, by omega⟩).2 • L2 m)
        simp only [Function.update_self, Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_update_smul' := fun xs i c u => by
        ext m _
        have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hi
        change (Function.update xs ⟨0, by omega⟩ (c • u) ⟨0, by omega⟩).1 • L1 m +
            (Function.update xs ⟨0, by omega⟩ (c • u) ⟨0, by omega⟩).2 • L2 m =
          c • ((Function.update xs ⟨0, by omega⟩ u ⟨0, by omega⟩).1 • L1 m +
            (Function.update xs ⟨0, by omega⟩ u ⟨0, by omega⟩).2 • L2 m)
        simp only [Function.update_self, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add,
          mul_smul] }
  else 0

/-- Multilinear map supported at `(r = 0, s = 1)` sending `(_, m, ys) ↦ y.1 • R1 m + y.2 • R2 m`. -/
def mkRight1Map {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (r s : ℕ) (R1 R2 : M →ₗ[ℂ] N) :
    MultilinearMap ℂ (fun _ : Fin r => ℂ × ℂ)
      (M →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => ℂ × ℂ) N) :=
  if h : r = 0 ∧ s = 1 then
    { toFun := fun _ =>
        { toFun := fun m =>
            { toFun := fun ys =>
                (ys ⟨0, by omega⟩).1 • R1 m + (ys ⟨0, by omega⟩).2 • R2 m
              map_update_add' := fun ys i u v => by
                have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
                subst hi
                simp only [Function.update_self, Prod.fst_add, Prod.snd_add, add_smul]; abel
              map_update_smul' := fun ys i c u => by
                have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
                subst hi
                simp only [Function.update_self, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
                  smul_add, mul_smul] }
          map_add' := fun m₁ m₂ => by
            ext ys
            change (ys ⟨0, by omega⟩).1 • R1 (m₁ + m₂) + (ys ⟨0, by omega⟩).2 • R2 (m₁ + m₂) =
              ((ys ⟨0, by omega⟩).1 • R1 m₁ + (ys ⟨0, by omega⟩).2 • R2 m₁) +
              ((ys ⟨0, by omega⟩).1 • R1 m₂ + (ys ⟨0, by omega⟩).2 • R2 m₂)
            rw [map_add, map_add, smul_add, smul_add]; abel
          map_smul' := fun c m => by
            ext ys
            change (ys ⟨0, by omega⟩).1 • R1 (c • m) + (ys ⟨0, by omega⟩).2 • R2 (c • m) =
              c • ((ys ⟨0, by omega⟩).1 • R1 m + (ys ⟨0, by omega⟩).2 • R2 m)
            rw [map_smul, map_smul, smul_add, smul_comm (ys ⟨0, by omega⟩).1 c,
                smul_comm (ys ⟨0, by omega⟩).2 c] }
      map_update_add' := fun _ i _ _ => by exfalso; exact absurd i.isLt (by omega)
      map_update_smul' := fun _ i _ _ => by exfalso; exact absurd i.isLt (by omega) }
  else 0

lemma mkLeft1Map_apply {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (r s : ℕ) (L1 L2 : M →ₗ[ℂ] N) (xs : Fin r → ℂ × ℂ) (m : M) (ys : Fin s → ℂ × ℂ) :
    mkLeft1Map r s L1 L2 xs m ys =
      if h : r = 1 ∧ s = 0 then
        (xs ⟨0, by omega⟩).1 • L1 m + (xs ⟨0, by omega⟩).2 • L2 m
      else 0 := by
  unfold mkLeft1Map
  split_ifs <;> rfl

lemma mkRight1Map_apply {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (r s : ℕ) (R1 R2 : M →ₗ[ℂ] N) (xs : Fin r → ℂ × ℂ) (m : M) (ys : Fin s → ℂ × ℂ) :
    mkRight1Map r s R1 R2 xs m ys =
      if h : r = 0 ∧ s = 1 then
        (ys ⟨0, by omega⟩).1 • R1 m + (ys ⟨0, by omega⟩).2 • R2 m
      else 0 := by
  unfold mkRight1Map
  split_ifs <;> rfl

/-! ### Section 4B: Standard Diagonal Bimodule `stdDiag` -/

/-- Linear map `(a, b) ↦ (0, a)` (multiplication by `e` in `ℂ × ℂ`). -/
def mulEProd : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun p := (0, p.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Linear map `(a, b) ↦ (b, 0)` (extracting `e`-coordinate into the unit slot). -/
def sndToFst : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun p := (p.2, 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- The structure maps of the diagonal bimodule over `stdAn n hn`. -/
def stdDiagMu (n r s : ℕ) :
    MultilinearMap ℂ (fun _ : Fin r => ℂ × ℂ)
      ((ℂ × ℂ) →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => ℂ × ℂ) (ℂ × ℂ)) :=
  mkLeft1Map r s LinearMap.id mulEProd +
  mkRight1Map r s LinearMap.id mulEProd +
  (if r + 1 + s = 2 * n then mkProdMap r s sndToFst else 0)

lemma prod2_finConcat3 {r s : ℕ} (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ) (ys : Fin s → ℂ × ℂ) :
    prod2 (finConcat3 xs m ys) = prod2 xs * m.2 * prod2 ys := by
  unfold prod2
  let mr : Fin (r + 1 + s) := ⟨r, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mr)]
  have hm : (finConcat3 xs m ys mr).2 = m.2 := by simp [finConcat3, mr]
  rw [hm]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase mr) (fun i => i.val < r)]
  have hL : (∏ i ∈ (Finset.univ.erase mr).filter (fun i => i.val < r),
      (finConcat3 xs m ys i).2) = ∏ i : Fin r, (xs i).2 := by
    refine Finset.prod_bij (fun i hi => ⟨i.val, by
      simp only [Finset.mem_filter] at hi; exact hi.2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; simpa [Fin.ext_iff] using h
    · intro j _
      refine ⟨⟨j.val, by omega⟩, ?_, by ext; rfl⟩
      simp [mr, Fin.ext_iff, j.isLt, show j.val ≠ r by omega]
    · intro i hi
      simp only [Finset.mem_filter] at hi
      simp [finConcat3, hi.2]
  have hR : (∏ i ∈ (Finset.univ.erase mr).filter (fun i => ¬(i.val < r)),
      (finConcat3 xs m ys i).2) = ∏ j : Fin s, (ys j).2 := by
    refine Finset.prod_bij (fun i hi => ⟨i.val - (r + 1), by
      simp only [Finset.mem_filter, Finset.mem_erase, mr] at hi
      have hne : i.val ≠ r := fun h => hi.1.1 (Fin.ext h)
      omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_erase, mr] at hi₁ hi₂
      have hne₁ : i₁.val ≠ r := fun hh => hi₁.1.1 (Fin.ext hh)
      have hne₂ : i₂.val ≠ r := fun hh => hi₂.1.1 (Fin.ext hh)
      have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨r + 1 + j.val, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mr, ne_eq,
        Fin.ext_iff, not_lt]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase, mr, not_lt] at hi
      have h1 : ¬(i.val < r) := Nat.not_lt.mpr hi.2
      have h2 : i.val ≠ r := fun hh => hi.1.1 (Fin.ext hh)
      have h3 : i.val - (r + 1) < s := by omega
      simp [finConcat3, h1, h2, h3]
  rw [hL, hR]; ring

lemma stdDiagMu_eq_stdM {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ) (ys : Fin s → ℂ × ℂ) :
    stdDiagMu n r s xs m ys = stdM n (r + 1 + s) (finConcat3 xs m ys) := by
  simp only [stdDiagMu, add_apply, LinearMap.add_apply, mkLeft1Map_apply, mkRight1Map_apply]
  by_cases h10 : r = 1 ∧ s = 0
  · rcases h10 with ⟨rfl, rfl⟩
    have hne : ¬(1 + 1 + 0 = 2 * n) := by omega
    simp only [and_self, ↓reduceDIte, show ¬((1 : ℕ) = 0 ∧ (0 : ℕ) = 1) by omega, hne,
      ↓reduceIte, zero_apply, LinearMap.zero_apply, add_zero]
    rw [stdM_eq_two (by omega)]
    ext <;> simp [mul2, mulEProd, finConcat3]
  · by_cases h01 : r = 0 ∧ s = 1
    · rcases h01 with ⟨rfl, rfl⟩
      have hne : ¬(0 + 1 + 1 = 2 * n) := by omega
      simp only [show ¬((0 : ℕ) = 1 ∧ (1 : ℕ) = 0) by omega, ↓reduceDIte, and_self, hne,
        ↓reduceIte, zero_apply, LinearMap.zero_apply, zero_add, add_zero]
      rw [stdM_eq_two (by omega)]
      ext <;> simp [mul2, mulEProd, finConcat3] <;> ring
    · by_cases h2n : r + 1 + s = 2 * n
      · simp only [h10, h01, ↓reduceDIte, h2n, ↓reduceIte, zero_add, mkProdMap_apply]
        rw [stdM_eq_two_mul hn h2n, prod2_finConcat3]
        ext
        · simp [sndToFst]; ring
        · simp [sndToFst]
      · have hne2 : r + 1 + s ≠ 2 := by omega
        simp only [h10, h01, ↓reduceDIte, h2n, ↓reduceIte, zero_apply, LinearMap.zero_apply,
          add_zero, stdM_apply_ne hne2 h2n]

/-- The standard diagonal `A_∞`-bimodule over `stdAn n hn`. -/
abbrev stdDiag (n : ℕ) (hn : 1 < n) : AInfBimodule (stdAn n hn) where
  Carrier := ℂ × ℂ
  parity := LinearMap.id
  parity_inv _ := rfl
  mu := stdDiagMu n
  mu_parity r s xs m ys := by
    rw [stdDiagMu_eq_stdM hn, stdDiagMu_eq_stdM hn]
    have h1 := (stdAn n hn).m_parity (r + 1 + s) (finConcat3 xs m ys)
    simp only [stdAn, LinearMap.id_apply] at h1 ⊢
    rw [show r + s + 1 = r + 1 + s by omega]
    exact h1
  bimod_axiom r s xs m ys := by
    have hst := (stdAn n hn).stasheff (r + 1 + s) (by omega) (finConcat3 xs m ys)
    have hfun : (fun v : ℂ × ℂ => -LinearMap.id (R := ℂ) v) = (fun v : ℂ × ℂ => -v) := rfl
    have hrp : ∀ v : ℂ × ℂ, (stdAn n hn).rparity v = -v := fun _ => rfl
    simp only [stdAn, hfun] at hst
    simp only [stdDiagMu_eq_stdM hn, hrp]
    change (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        stdM n (r1 + 1 + (s - s1))
          (finConcat3 (fun i => -finTake r1 xs i)
            (stdM n (r - r1 + 1 + s1) (finConcat3 (finDrop r1 xs) m (finTake s1 ys)))
            (finDrop s1 ys))) +
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        stdM n (r - j + 1 + 1 + s)
          (finConcat3 (finInsert i j (fun v => -v) (stdM n j (finSlice i j xs)) xs) m ys)) +
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        stdM n (r + 1 + (s - j + 1))
          (finConcat3 (fun t => -xs t) (-m)
            (finInsert i j (fun v => -v) (stdM n j (finSlice i j ys)) ys))) = 0
    -- Split `stasheff` over `(r0, s0)` into three disjoint regions:
    -- (A) `r0 ≤ r ∧ r < r0 + s0` (straddles `m` -> 1st double sum),
    -- (B) `r0 + s0 ≤ r` (inside `xs` -> 2nd double sum),
    -- (C) `r < r0` (inside `ys` -> 3rd double sum).
    let F : ℕ → ℕ → ℂ × ℂ := fun r0 s0 =>
      stdM n (r + 1 + s - s0 + 1)
        (finInsert r0 s0 (fun v => -v) (stdM n s0 (finSlice r0 s0 (finConcat3 xs m ys)))
          (finConcat3 xs m ys))
    have hsplit : (∑ r0 ∈ Finset.range (r + 1 + s), ∑ s0 ∈ Finset.Icc 1 (r + 1 + s - r0), F r0 s0) =
        (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1), F r1 (r - r1 + 1 + s1)) +
        (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i), F i j) +
        (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i), F (r + 1 + i) j) := by
      have hrange : Finset.range (r + 1 + s) =
          Finset.range (r + 1) ∪ (Finset.range s).image (fun i => r + 1 + i) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx
          by_cases hxr : x < r + 1
          · exact Or.inl hxr
          · exact Or.inr ⟨x - (r + 1), by omega, by omega⟩
        · rintro (hx | ⟨i, hi, rfl⟩) <;> omega
      rw [hrange, Finset.sum_union]
      · rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
        congr 1
        · have hleft : ∀ r0 ∈ Finset.range (r + 1),
              (∑ s0 ∈ Finset.Icc 1 (r + 1 + s - r0), F r0 s0) =
              (∑ s1 ∈ Finset.range (s + 1), F r0 (r - r0 + 1 + s1)) +
              (if r0 < r then ∑ j ∈ Finset.Icc 1 (r - r0), F r0 j else 0) := by
            intro r0 hr0
            rw [Finset.mem_range] at hr0
            by_cases hlt : r0 < r
            · rw [if_pos hlt]
              have hu : Finset.Icc 1 (r + 1 + s - r0) =
                  (Finset.range (s + 1)).image (fun s1 => r - r0 + 1 + s1) ∪
                  Finset.Icc 1 (r - r0) := by
                ext s0
                simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
                constructor
                · intro ⟨h1, h2⟩
                  by_cases hs : s0 ≤ r - r0
                  · exact Or.inr ⟨h1, hs⟩
                  · exact Or.inl ⟨s0 - (r - r0 + 1), by omega, by omega⟩
                · rintro (⟨s1, hs1, rfl⟩ | ⟨h1, h2⟩) <;> omega
              rw [hu, Finset.sum_union, Finset.sum_image (fun _ _ _ _ h => by omega)]
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hx1 hx2
              rcases hx1 with ⟨s1, _, rfl⟩; omega
            · have hr0eq : r0 = r := by omega
              rw [if_neg hlt, add_zero, hr0eq]
              have hu : Finset.Icc 1 (r + 1 + s - r) =
                  (Finset.range (s + 1)).image (fun s1 => r - r + 1 + s1) := by
                ext s0
                simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
                constructor
                · intro ⟨h1, h2⟩; exact ⟨s0 - 1, by omega, by omega⟩
                · rintro ⟨s1, hs1, rfl⟩; omega
              rw [hu, Finset.sum_image (fun _ _ _ _ h => by omega)]
          rw [Finset.sum_congr rfl hleft, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [if_pos (Finset.mem_range.mp hi)]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [show r + 1 + s - (r + 1 + i) = s - i by omega]
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
        rcases hx2 with ⟨i, _, rfl⟩; omega
    have hfun_eq : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (f₁ : Fin k₁ → ℂ × ℂ) (f₂ : Fin k₂ → ℂ × ℂ),
        (∀ i : Fin k₁, f₁ i = f₂ ⟨i.val, hk ▸ i.isLt⟩) → stdM n k₁ f₁ = stdM n k₂ f₂ := by
      intro k₁ k₂ hk f₁ f₂ hfg; subst hk; congr 1; exact funext fun i => hfg i
    have hA : ∀ r1 ∈ Finset.range (r + 1), ∀ s1 ∈ Finset.range (s + 1),
        stdM n (r1 + 1 + (s - s1))
          (finConcat3 (fun i => -finTake r1 xs i)
            (stdM n (r - r1 + 1 + s1) (finConcat3 (finDrop r1 xs) m (finTake s1 ys)))
            (finDrop s1 ys)) =
        F r1 (r - r1 + 1 + s1) := by
      intro r1 hr1 s1 hs1
      rw [Finset.mem_range] at hr1 hs1
      have hlen : r1 + 1 + (s - s1) = r + 1 + s - (r - r1 + 1 + s1) + 1 := by omega
      have hinner_eq : finConcat3 (finDrop r1 xs) m (finTake s1 ys) =
          finSlice r1 (r - r1 + 1 + s1) (finConcat3 xs m ys) := by
        refine funext fun i => ?_
        by_cases h1 : i.val < r - r1
        · simp [finConcat3, finDrop, finSlice, h1, show r1 + i.val < r by omega,
            show r1 + i.val < r + 1 + s by omega]
        · by_cases h2 : i.val = r - r1
          · simp only [finConcat3, finSlice, h2, ↓reduceDIte, ↓reduceIte,
              show r1 + (r - r1) = r by omega, show r < r + 1 + s by omega, lt_irrefl]
          · simp only [finConcat3, finTake, finSlice, h1, h2, ↓reduceDIte, ↓reduceIte,
              show i.val - (r - r1 + 1) < s1 by omega,
              show i.val - (r - r1 + 1) < s by omega,
              show r1 + i.val < r + 1 + s by omega,
              show ¬(r1 + i.val < r) by omega,
              show r1 + i.val ≠ r by omega,
              show r1 + i.val - (r + 1) < s by omega]
            congr 1; ext; dsimp; omega
      rw [hinner_eq]
      dsimp only [F]
      generalize hmid : stdM n (r - r1 + 1 + s1)
        (finSlice r1 (r - r1 + 1 + s1) (finConcat3 xs m ys)) = mid
      refine hfun_eq _ _ hlen _ _ fun i => ?_
      by_cases h1 : i.val < r1
      · simp [finConcat3, finInsert, finTake, h1, show i.val < r by omega,
          show i.val < r + 1 + s by omega]
      · by_cases h2 : i.val = r1
        · simp only [finConcat3, finInsert, h2, ↓reduceDIte, ↓reduceIte, lt_irrefl]
        · simp only [finConcat3, finInsert, finDrop, h1, h2, ↓reduceDIte, ↓reduceIte,
            show i.val - (r1 + 1) < s - s1 by omega,
            show s1 + (i.val - (r1 + 1)) < s by omega,
            show i.val - 1 + (r - r1 + 1 + s1) < r + 1 + s by omega,
            show ¬(i.val - 1 + (r - r1 + 1 + s1) < r) by omega,
            show i.val - 1 + (r - r1 + 1 + s1) ≠ r by omega,
            show i.val - 1 + (r - r1 + 1 + s1) - (r + 1) < s by omega]
          congr 1; ext; dsimp; omega
    have hB : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Icc 1 (r - i),
        stdM n (r - j + 1 + 1 + s)
          (finConcat3 (finInsert i j (fun v => -v) (stdM n j (finSlice i j xs)) xs) m ys) =
        F i j := by
      intro i hi j hj
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      have hlen : r - j + 1 + 1 + s = r + 1 + s - j + 1 := by omega
      have hsl : finSlice i j xs = finSlice i j (finConcat3 xs m ys) := by
        refine funext fun t => ?_
        simp [finSlice, finConcat3, show i + t.val < r by omega,
          show i + t.val < r + 1 + s by omega]
      rw [hsl]
      dsimp only [F]
      generalize hmid : stdM n j (finSlice i j (finConcat3 xs m ys)) = mid
      refine hfun_eq _ _ hlen _ _ fun t => ?_
      by_cases h1 : t.val < i
      · simp [finConcat3, finInsert, h1, show t.val < r - j + 1 by omega,
          show t.val < r by omega, show t.val < r + 1 + s by omega]
      · by_cases h2 : t.val = i
        · simp only [finConcat3, finInsert, h2, ↓reduceDIte, ↓reduceIte, lt_irrefl,
            show i < r - j + 1 by omega]
        · by_cases h3 : t.val < r - j + 1
          · simp [finConcat3, finInsert, h1, h2, h3, show t.val - 1 + j < r by omega,
              show t.val - 1 + j < r + 1 + s by omega]
          · by_cases h4 : t.val = r - j + 1
            · simp only [finConcat3, finInsert, h4, ↓reduceDIte, ↓reduceIte, lt_irrefl,
                show ¬(r - j + 1 < i) by omega, show r - j + 1 ≠ i by omega,
                show r - j + 1 - 1 + j = r by omega, show r < r + 1 + s by omega]
            · simp only [finConcat3, finInsert, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte,
                show t.val - (r - j + 1 + 1) < s by omega,
                show t.val - 1 + j < r + 1 + s by omega,
                show ¬(t.val - 1 + j < r) by omega,
                show t.val - 1 + j ≠ r by omega,
                show t.val - 1 + j - (r + 1) < s by omega]
              congr 1; ext; dsimp; omega
    have hC : ∀ i ∈ Finset.range s, ∀ j ∈ Finset.Icc 1 (s - i),
        stdM n (r + 1 + (s - j + 1))
          (finConcat3 (fun t => -xs t) (-m)
            (finInsert i j (fun v => -v) (stdM n j (finSlice i j ys)) ys)) =
        F (r + 1 + i) j := by
      intro i hi j hj
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      have hlen : r + 1 + (s - j + 1) = r + 1 + s - j + 1 := by omega
      have hsl : finSlice i j ys = finSlice (r + 1 + i) j (finConcat3 xs m ys) := by
        refine funext fun t => ?_
        have h1 : i + t.val < s := by omega
        have h2 : r + 1 + i + t.val < r + 1 + s := by omega
        have h3 : ¬(r + 1 + i + t.val < r) := by omega
        have h4 : r + 1 + i + t.val ≠ r := by omega
        have h5 : r + 1 + i + t.val - (r + 1) = i + t.val := by omega
        simp [finSlice, finConcat3, h1, h2, h3, h4, h5]
      rw [hsl]
      dsimp only [F]
      generalize hmid : stdM n j (finSlice (r + 1 + i) j (finConcat3 xs m ys)) = mid
      refine hfun_eq _ _ hlen _ _ fun t => ?_
      by_cases h1 : t.val < r
      · simp [finConcat3, finInsert, h1, show t.val < r + 1 + i by omega,
          show t.val < r + 1 + s by omega]
      · by_cases h2 : t.val = r
        · simp only [finConcat3, finInsert, h2, ↓reduceDIte, ↓reduceIte,
            show r < r + 1 + i by omega, show r < r + 1 + s by omega, lt_irrefl]
        · have h3 : t.val - (r + 1) < s - j + 1 := by omega
          by_cases h4 : t.val - (r + 1) < i
          · have h5 : t.val < r + 1 + i := by omega
            have h6 : t.val < r + 1 + s := by omega
            have h7 : t.val - (r + 1) < s := by omega
            simp [finConcat3, finInsert, h1, h2, h3, h4, h5, h6, h7]
          · by_cases h5 : t.val - (r + 1) = i
            · have ht : t.val = r + 1 + i := by omega
              simp only [finConcat3, finInsert, ht, ↓reduceDIte, ↓reduceIte, lt_irrefl,
                show ¬(r + 1 + i < r) by omega, show r + 1 + i ≠ r by omega,
                show r + 1 + i - (r + 1) = i by omega, show i < s - j + 1 by omega]
            · simp only [finConcat3, finInsert, h1, h2, h3, h4, h5, ↓reduceDIte, ↓reduceIte,
                show ¬(t.val < r + 1 + i) by omega,
                show t.val ≠ r + 1 + i by omega,
                show t.val - (r + 1) - 1 + j < s by omega,
                show t.val - 1 + j < r + 1 + s by omega,
                show ¬(t.val - 1 + j < r) by omega,
                show t.val - 1 + j ≠ r by omega,
                show t.val - 1 + j - (r + 1) < s by omega]
              congr 1; ext; dsimp; omega
    rw [Finset.sum_congr rfl fun r1 hr1 => Finset.sum_congr rfl fun s1 hs1 => hA r1 hr1 s1 hs1,
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hB i hi j hj,
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hC i hi j hj,
        ← hsplit]
    exact hst

lemma isDiagBimodule_stdDiag (n : ℕ) (hn : 1 < n) :
    IsDiagBimodule (stdAn n hn) (stdDiag n hn) := by
  refine ⟨LinearEquiv.refl ℂ (ℂ × ℂ), fun _ => rfl, fun r s xs a ys => ?_⟩
  exact stdDiagMu_eq_stdM hn r s xs a ys

/-! ### Section 4C: Shifted Free Bimodules & Truncated Reduced Bar Bimodule `truncBar` -/

abbrev Mat2 : Type := Fin 2 → Fin 2 → ℂ
abbrev BarCar (M : ℕ) : Type := Fin (M + 1) → Mat2

/-- Extract coordinate `0 ↦ p.1`, `1 ↦ p.2` of `p : ℂ × ℂ`. -/
def coord2 (p : ℂ × ℂ) : Fin 2 → ℂ := fun i => if i = 0 then p.1 else p.2

/-- Linear equivalence `(ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) ≃ₗ[ℂ] Mat2`. -/
def tensorEquivMat2 : ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) ≃ₗ[ℂ] Mat2 :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift
      { toFun := fun x =>
          { toFun := fun y a b => coord2 x a * coord2 y b
            map_add' := fun y₁ y₂ => by
              funext a b; fin_cases a <;> fin_cases b <;> simp [coord2, mul_add]
            map_smul' := fun c y => by
              funext a b; fin_cases a <;> fin_cases b <;> simp [coord2] <;> ring }
        map_add' := fun x₁ x₂ => by
          refine LinearMap.ext fun y => funext fun a => funext fun b => ?_
          fin_cases a <;> fin_cases b <;> simp [coord2, add_mul]
        map_smul' := fun c x => by
          refine LinearMap.ext fun y => funext fun a => funext fun b => ?_
          fin_cases a <;> fin_cases b <;> simp [coord2] <;> ring })
    { toFun := fun v =>
        v 0 0 • (((1 : ℂ), (0 : ℂ)) ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ))) +
        v 0 1 • (((1 : ℂ), (0 : ℂ)) ⊗ₜ[ℂ] ((0 : ℂ), (1 : ℂ))) +
        v 1 0 • (((0 : ℂ), (1 : ℂ)) ⊗ₜ[ℂ] ((1 : ℂ), (0 : ℂ))) +
        v 1 1 • (((0 : ℂ), (1 : ℂ)) ⊗ₜ[ℂ] ((0 : ℂ), (1 : ℂ)))
      map_add' := fun v₁ v₂ => by simp [add_smul]; abel
      map_smul' := fun c v => by simp [smul_add, mul_smul] }
    (by
      refine LinearMap.ext fun v => funext fun a => funext fun b => ?_
      fin_cases a <;> fin_cases b <;> simp [coord2])
    (by
      apply TensorProduct.ext'
      intro x y
      have hx : x = x.1 • ((1 : ℂ), (0 : ℂ)) + x.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      have hy : y = y.1 • ((1 : ℂ), (0 : ℂ)) + y.2 • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.lift.tmul, LinearMap.id_apply, coord2, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
      conv_rhs => rw [hx, hy]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul, smul_add, smul_smul, mul_comm]
      abel)

@[simp]
lemma tensorEquivMat2_tmul (x y : ℂ × ℂ) (a b : Fin 2) :
    tensorEquivMat2 (x ⊗ₜ[ℂ] y) a b = coord2 x a * coord2 y b := by
  simp [tensorEquivMat2]

/-- Linear operators on `BarCar M` for the truncated bar bimodule (`M ≤ 2 * n - 2`). -/
def barParity (M : ℕ) : BarCar M →ₗ[ℂ] BarCar M where
  toFun v k a b := (-1 : ℂ) ^ k.val * v k a b
  map_add' _ _ := by funext k a b; simp [mul_add]
  map_smul' _ _ := by funext k a b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def shiftL2 (M : ℕ) : BarCar M →ₗ[ℂ] BarCar M where
  toFun v k a b := if h : k.val + 1 ≤ M ∧ a = 1 then v ⟨k.val + 1, by omega⟩ 0 b else 0
  map_add' _ _ := by funext k a b; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    funext k a b; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

def mulLE (M : ℕ) : BarCar M →ₗ[ℂ] BarCar M where
  toFun v k a b := if a = 1 then v k 0 b else 0
  map_add' _ _ := by funext k a b; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    funext k a b; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

def shiftL2n (M q : ℕ) : BarCar M →ₗ[ℂ] BarCar M where
  toFun v k a b := if h : k.val + q ≤ M ∧ a = 0 then v ⟨k.val + q, by omega⟩ 1 b else 0
  map_add' _ _ := by funext k a b; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    funext k a b; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

def shiftR2 (M : ℕ) : BarCar M →ₗ[ℂ] BarCar M where
  toFun v k a b :=
    if h : k.val + 1 ≤ M ∧ b = 1 then (-1 : ℂ) ^ (k.val + 1) * v ⟨k.val + 1, by omega⟩ a 0 else 0
  map_add' _ _ := by funext k a b; dsimp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' _ _ := by
    funext k a b
    dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

def mulR1 (M : ℕ) : BarCar M →ₗ[ℂ] BarCar M := barParity M

def mulRE (M : ℕ) : BarCar M →ₗ[ℂ] BarCar M where
  toFun v k a b := if b = 1 then (-1 : ℂ) ^ k.val * v k a 0 else 0
  map_add' _ _ := by funext k a b; dsimp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' _ _ := by
    funext k a b
    dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

def shiftR2n (M q : ℕ) : BarCar M →ₗ[ℂ] BarCar M where
  toFun v k a b :=
    if h : k.val + q ≤ M ∧ b = 0 then (-1 : ℂ) ^ (k.val + q) * v ⟨k.val + q, by omega⟩ a 1 else 0
  map_add' _ _ := by funext k a b; dsimp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' _ _ := by
    funext k a b
    dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

lemma mat2_zero_apply (a b : Fin 2) : (0 : Mat2) a b = 0 := rfl
lemma mat2_add_apply (u v : Mat2) (a b : Fin 2) : (u + v) a b = u a b + v a b := rfl
lemma mat2_smul_apply (c : ℂ) (v : Mat2) (a b : Fin 2) : (c • v) a b = c * v a b := rfl
lemma mat2_neg_apply (v : Mat2) (a b : Fin 2) : (-v) a b = -(v a b) := rfl

lemma bar_add_apply {M : ℕ} (u v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    (u + v) k a b = u k a b + v k a b := rfl

lemma bar_smul_apply {M : ℕ} (c : ℂ) (v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    (c • v) k a b = c * v k a b := rfl

lemma bar_zero_apply {M : ℕ} (k : Fin (M + 1)) (a b : Fin 2) :
    (0 : BarCar M) k a b = 0 := rfl

lemma barParity_apply (M : ℕ) (v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    barParity M v k a b = (-1 : ℂ) ^ k.val * v k a b := rfl

lemma shiftL2_apply (M : ℕ) (v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    shiftL2 M v k a b = if h : k.val + 1 ≤ M ∧ a = 1 then v ⟨k.val + 1, by omega⟩ 0 b else 0 := rfl

lemma mulLE_apply (M : ℕ) (v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    mulLE M v k a b = if a = 1 then v k 0 b else 0 := rfl

lemma shiftL2n_apply (M q : ℕ) (v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    shiftL2n M q v k a b =
      if h : k.val + q ≤ M ∧ a = 0 then v ⟨k.val + q, by omega⟩ 1 b else 0 := rfl

lemma shiftR2_apply (M : ℕ) (v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    shiftR2 M v k a b =
      if h : k.val + 1 ≤ M ∧ b = 1 then (-1 : ℂ) ^ (k.val + 1) * v ⟨k.val + 1, by omega⟩ a 0
      else 0 := rfl

lemma mulR1_apply (M : ℕ) (v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    mulR1 M v k a b = (-1 : ℂ) ^ k.val * v k a b := rfl

lemma mulRE_apply (M : ℕ) (v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    mulRE M v k a b = if b = 1 then (-1 : ℂ) ^ k.val * v k a 0 else 0 := rfl

lemma shiftR2n_apply (M q : ℕ) (v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    shiftR2n M q v k a b =
      if h : k.val + q ≤ M ∧ b = 0 then (-1 : ℂ) ^ (k.val + q) * v ⟨k.val + q, by omega⟩ a 1
      else 0 := rfl

/-- Pure left action on `BarCar M` (for `M ≤ 2 * n - 2`). -/
def leftOp (n M r : ℕ) (xs : Fin r → ℂ × ℂ) (v : BarCar M) : BarCar M :=
  (if r = 0 then shiftL2 M v else 0) +
  (if h : r = 1 then (xs ⟨0, by omega⟩).1 • v + (xs ⟨0, by omega⟩).2 • mulLE M v else 0) +
  (if 1 ≤ r ∧ r ≤ 2 * n - 1 then prod2 xs • shiftL2n M (2 * n - 1 - r) v else 0)

/-- Pure right action on `BarCar M` (for `M ≤ 2 * n - 2`). -/
def rightOp (n M s : ℕ) (v : BarCar M) (ys : Fin s → ℂ × ℂ) : BarCar M :=
  (if s = 0 then shiftR2 M v else 0) +
  (if h : s = 1 then (ys ⟨0, by omega⟩).1 • mulR1 M v + (ys ⟨0, by omega⟩).2 • mulRE M v else 0) +
  (if 1 ≤ s ∧ s ≤ 2 * n - 1 then prod2 ys • shiftR2n M (2 * n - 1 - s) v else 0)

/-- The `A_∞`-bimodule structure maps of `truncBar n hn M` (`M ≤ 2 * n - 2`). -/
def truncBarMu (n M r s : ℕ) :
    MultilinearMap ℂ (fun _ : Fin r => ℂ × ℂ)
      (BarCar M →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => ℂ × ℂ) (BarCar M)) :=
  (if s = 0 then
    (if r = 0 then mkProdMap r s (shiftL2 M) else 0) +
    mkLeft1Map r s LinearMap.id (mulLE M) +
    (if 1 ≤ r ∧ r ≤ 2 * n - 1 then mkProdMap r s (shiftL2n M (2 * n - 1 - r)) else 0)
   else 0) +
  (if r = 0 then
    (if s = 0 then mkProdMap r s (shiftR2 M) else 0) +
    mkRight1Map r s (mulR1 M) (mulRE M) +
    (if 1 ≤ s ∧ s ≤ 2 * n - 1 then mkProdMap r s (shiftR2n M (2 * n - 1 - s)) else 0)
   else 0)

lemma truncBarMu_apply (n M r s : ℕ) (xs : Fin r → ℂ × ℂ) (v : BarCar M) (ys : Fin s → ℂ × ℂ) :
    truncBarMu n M r s xs v ys =
      (if s = 0 then leftOp n M r xs v else 0) +
      (if r = 0 then rightOp n M s v ys else 0) := by
  unfold truncBarMu leftOp rightOp
  simp only [add_apply, LinearMap.add_apply]
  congr 1
  · by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte, add_apply, LinearMap.add_apply, mkLeft1Map_apply,
        and_true]
      congr 1
      · congr 1
        · by_cases hr : r = 0
          · subst hr; simp [prod2]
          · simp [hr]
      · by_cases hr : 1 ≤ r ∧ r ≤ 2 * n - 1
        · simp [hr, prod2]
        · simp [hr]
    · simp [hs]
  · by_cases hr : r = 0
    · subst hr
      simp only [↓reduceIte, add_apply, LinearMap.add_apply, mkRight1Map_apply,
        true_and]
      congr 1
      · congr 1
        · by_cases hs : s = 0
          · subst hs; simp [prod2]
          · simp [hs]
      · by_cases hs : 1 ≤ s ∧ s ≤ 2 * n - 1
        · simp [hs, prod2]
        · simp [hs]
    · simp [hr]

lemma pow_neg_one_parity (a b : ℕ) (h : a % 2 = b % 2) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have ha : (-1 : ℂ) ^ a = (-1 : ℂ) ^ (a % 2) := by
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
    norm_num
  have hb : (-1 : ℂ) ^ b = (-1 : ℂ) ^ (b % 2) := by
    conv_lhs => rw [← Nat.div_add_mod b 2, pow_add, pow_mul]
    norm_num
  rw [ha, hb, h]

lemma leftOp_neg (n M r : ℕ) (xs : Fin r → ℂ × ℂ) (v : BarCar M) :
    leftOp n M r (fun i => -xs i) v = (-1 : ℂ) ^ r • leftOp n M r xs v := by
  unfold leftOp
  simp only [prod2_neg]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · by_cases hr1 : r = 1
    · subst hr1; simp [smul_add]
    · simp only [hr0, hr1, ↓reduceIte, ↓reduceDIte, zero_add]
      by_cases h : 1 ≤ r ∧ r ≤ 2 * n - 1
      · simp [h, mul_smul]
      · simp [h]

lemma rightOp_neg (n M s : ℕ) (v : BarCar M) (ys : Fin s → ℂ × ℂ) :
    rightOp n M s v (fun j => -ys j) = (-1 : ℂ) ^ s • rightOp n M s v ys := by
  unfold rightOp
  simp only [prod2_neg]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · by_cases hs1 : s = 1
    · subst hs1; simp [smul_add]
    · simp only [hs0, hs1, ↓reduceIte, ↓reduceDIte, zero_add]
      by_cases h : 1 ≤ s ∧ s ≤ 2 * n - 1
      · simp [h, mul_smul]
      · simp [h]

lemma leftOp_zero_of_gt {n : ℕ} (hn : 1 < n) (M r : ℕ) (hr : 2 * n ≤ r)
    (xs : Fin r → ℂ × ℂ) (v : BarCar M) :
    leftOp n M r xs v = 0 := by
  unfold leftOp
  have h0 : r ≠ 0 := by omega
  have h1 : r ≠ 1 := by omega
  have h2 : ¬(1 ≤ r ∧ r ≤ 2 * n - 1) := by omega
  simp [h0, h1, h2]

lemma rightOp_zero_of_gt {n : ℕ} (hn : 1 < n) (M s : ℕ) (hs : 2 * n ≤ s)
    (v : BarCar M) (ys : Fin s → ℂ × ℂ) :
    rightOp n M s v ys = 0 := by
  unfold rightOp
  have h0 : s ≠ 0 := by omega
  have h1 : s ≠ 1 := by omega
  have h2 : ¬(1 ≤ s ∧ s ≤ 2 * n - 1) := by omega
  simp [h0, h1, h2]

lemma leftOp_add (n M r : ℕ) (xs : Fin r → ℂ × ℂ) (v₁ v₂ : BarCar M) :
    leftOp n M r xs (v₁ + v₂) = leftOp n M r xs v₁ + leftOp n M r xs v₂ := by
  have := (truncBarMu n M r 0 xs).map_add v₁ v₂
  have h := congrArg (fun F => F ![]) this
  by_cases hr : r = 0
  · subst hr; simp [leftOp, map_add]
  · simp only [add_apply, truncBarMu_apply, ↓reduceIte, hr, add_zero] at h
    exact h

lemma rightOp_add (n M s : ℕ) (v₁ v₂ : BarCar M) (ys : Fin s → ℂ × ℂ) :
    rightOp n M s (v₁ + v₂) ys = rightOp n M s v₁ ys + rightOp n M s v₂ ys := by
  by_cases hs : s = 0
  · subst hs; simp [rightOp, map_add]
  · have := (truncBarMu n M 0 s ![]).map_add v₁ v₂
    have h := congrArg (fun F => F ys) this
    simp only [add_apply, truncBarMu_apply, ↓reduceIte, hs, zero_add] at h
    exact h

lemma leftOp_smul (n M r : ℕ) (xs : Fin r → ℂ × ℂ) (c : ℂ) (v : BarCar M) :
    leftOp n M r xs (c • v) = c • leftOp n M r xs v := by
  unfold leftOp
  simp only [smul_add]
  congr 1
  · congr 1
    · by_cases h0 : r = 0 <;> simp [h0, map_smul]
    · by_cases h1 : r = 1
      · simp only [h1, ↓reduceDIte, map_smul, smul_add]
        rw [smul_comm (xs ⟨0, by omega⟩).1 c, smul_comm (xs ⟨0, by omega⟩).2 c]
      · simp [h1]
  · by_cases h2 : 1 ≤ r ∧ r ≤ 2 * n - 1
    · simp only [h2, and_self, ↓reduceIte, map_smul]
      rw [smul_comm (prod2 xs) c]
    · simp [h2]

lemma rightOp_smul (n M s : ℕ) (c : ℂ) (v : BarCar M) (ys : Fin s → ℂ × ℂ) :
    rightOp n M s (c • v) ys = c • rightOp n M s v ys := by
  unfold rightOp
  simp only [smul_add]
  congr 1
  · congr 1
    · by_cases h0 : s = 0 <;> simp [h0, map_smul]
    · by_cases h1 : s = 1
      · simp only [h1, ↓reduceDIte, map_smul, smul_add]
        rw [smul_comm (ys ⟨0, by omega⟩).1 c, smul_comm (ys ⟨0, by omega⟩).2 c]
      · simp [h1]
  · by_cases h2 : 1 ≤ s ∧ s ≤ 2 * n - 1
    · simp only [h2, and_self, ↓reduceIte, map_smul]
      rw [smul_comm (prod2 ys) c]
    · simp [h2]

/-- Left and right actions on `BarCar M` strictly anticommute with the Koszul sign `(-1)^r`. -/
lemma leftOp_rightOp_anticomm (n M r s : ℕ) (xs : Fin r → ℂ × ℂ)
    (v : BarCar M) (ys : Fin s → ℂ × ℂ) :
    leftOp n M r (fun i => -xs i) (rightOp n M s v ys) +
      rightOp n M s (leftOp n M r xs v) ys = 0 := by
  rw [leftOp_neg]
  -- Check that each elementary left operator `L` (degree shift `qL ≡ r + 1 mod 2`) satisfies
  -- `(-1)^r • L (R v) + R (L v) = 0` for every elementary right operator `R`.
  have hcomm : ∀ (L R : BarCar M →ₗ[ℂ] BarCar M) (qL : ℕ),
      (∀ w k a b, L (R w) k a b = (-1 : ℂ) ^ qL * R (L w) k a b) →
      (-1 : ℂ) ^ (r + qL) = -1 →
      (-1 : ℂ) ^ r • L (R v) + R (L v) = 0 := by
    intro L R qL hLR hpar
    ext k a b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hLR]
    calc
      (-1 : ℂ) ^ r * ((-1 : ℂ) ^ qL * R (L v) k a b) + R (L v) k a b
          = ((-1 : ℂ) ^ (r + qL) + 1) * R (L v) k a b := by rw [pow_add]; ring
      _ = 0 := by rw [hpar]; ring
  have hshiftL2_R : ∀ (R : BarCar M →ₗ[ℂ] BarCar M),
      (R = shiftR2 M ∨ R = mulR1 M ∨ R = mulRE M ∨ ∃ qR, R = shiftR2n M qR) →
      ∀ w k a b, shiftL2 M (R w) k a b = (-1 : ℂ) ^ 1 * R (shiftL2 M w) k a b := by
    intro R hR w k a b
    rcases hR with rfl | rfl | rfl | ⟨qR, rfl⟩
    · simp only [shiftL2, shiftR2, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> by_cases hk : k.val + 2 ≤ M
      · simp [ha, hb, show k.val + 1 ≤ M by omega, hk, pow_succ]
      · simp [ha, hb, show ¬(k.val + 1 + 1 ≤ M) by omega]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    · simp only [shiftL2, mulR1, barParity, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : k.val + 1 ≤ M ∧ a = 1
      · simp only [h, and_self, ↓reduceDIte, pow_succ]; ring
      · simp only [h, ↓reduceDIte, mul_zero]
    · simp only [shiftL2, mulRE, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : k.val + 1 ≤ M ∧ a = 1 <;> by_cases hb : b = 1
      · simp only [h, hb, and_self, ↓reduceDIte, ↓reduceIte, pow_succ]; ring
      · simp only [h, hb, and_self, ↓reduceDIte, ↓reduceIte, mul_zero]
      · simp only [h, hb, ↓reduceDIte, ↓reduceIte, mul_zero]
      · simp only [h, hb, ↓reduceDIte, ↓reduceIte, mul_zero]
    · simp only [shiftL2, shiftR2n, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ha : a = 1 <;> by_cases hb : b = 0 <;> by_cases hk : k.val + 1 + qR ≤ M
      · have h1 : k.val + 1 ≤ M := by omega
        have h2 : k.val + qR ≤ M := by omega
        have h3 : k.val + qR + 1 ≤ M := by omega
        have h4 : k.val + 1 + qR = k.val + qR + 1 := by omega
        simp only [ha, hb, h1, h2, h3, h4, and_self, ↓reduceDIte, pow_succ]; ring
      · have h3 : ¬(k.val + qR + 1 ≤ M) := by omega
        simp [ha, hb, hk, h3]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
  have hmulLE_R : ∀ (R : BarCar M →ₗ[ℂ] BarCar M),
      (R = shiftR2 M ∨ R = mulR1 M ∨ R = mulRE M ∨ ∃ qR, R = shiftR2n M qR) →
      ∀ w k a b, mulLE M (R w) k a b = (-1 : ℂ) ^ 0 * R (mulLE M w) k a b := by
    intro R hR w k a b
    rcases hR with rfl | rfl | rfl | ⟨qR, rfl⟩
    · simp only [mulLE, shiftR2, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ha : a = 1 <;> by_cases h : k.val + 1 ≤ M ∧ b = 1 <;> simp [ha, h]
    · simp only [mulLE, mulR1, barParity, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ha : a = 1 <;> simp [ha]
    · simp only [mulLE, mulRE, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb]
    · simp only [mulLE, shiftR2n, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ha : a = 1 <;> by_cases h : k.val + qR ≤ M ∧ b = 0 <;> simp [ha, h]
  have hshiftL2n_R : ∀ (qL : ℕ) (R : BarCar M →ₗ[ℂ] BarCar M),
      (R = shiftR2 M ∨ R = mulR1 M ∨ R = mulRE M ∨ ∃ qR, R = shiftR2n M qR) →
      ∀ w k a b, shiftL2n M qL (R w) k a b = (-1 : ℂ) ^ qL * R (shiftL2n M qL w) k a b := by
    intro qL R hR w k a b
    rcases hR with rfl | rfl | rfl | ⟨qR, rfl⟩
    · simp only [shiftL2n, shiftR2, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ha : a = 0 <;> by_cases hb : b = 1 <;> by_cases hk : k.val + qL + 1 ≤ M
      · have h1 : k.val + qL ≤ M := by omega
        have h2 : k.val + 1 ≤ M := by omega
        have h3 : k.val + 1 + qL ≤ M := by omega
        have h4 : k.val + 1 + qL = k.val + qL + 1 := by omega
        simp only [ha, hb, h1, h2, hk, h4, and_self, ↓reduceDIte]
        have hpow : (-1 : ℂ) ^ (k.val + qL + 1) = (-1 : ℂ) ^ qL * (-1 : ℂ) ^ (k.val + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      · have h3 : ¬(k.val + 1 + qL ≤ M) := by omega
        simp [ha, hb, hk, h3]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    · simp only [shiftL2n, mulR1, barParity, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : k.val + qL ≤ M ∧ a = 0
      · simp [h, pow_add]; ring
      · simp [h]
    · simp only [shiftL2n, mulRE, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : k.val + qL ≤ M ∧ a = 0 <;> by_cases hb : b = 1
      · simp [h, hb, pow_add]; ring
      · simp [h, hb]
      · simp [h, hb]
      · simp [h, hb]
    · simp only [shiftL2n, shiftR2n, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hk : k.val + qL + qR ≤ M
      · have h1 : k.val + qL ≤ M := by omega
        have h2 : k.val + qR ≤ M := by omega
        have h3 : k.val + qR + qL ≤ M := by omega
        have h4 : k.val + qR + qL = k.val + qL + qR := by omega
        simp only [ha, hb, h1, h2, hk, h4, and_self, ↓reduceDIte]
        have hpow : (-1 : ℂ) ^ (k.val + qL + qR) = (-1 : ℂ) ^ qL * (-1 : ℂ) ^ (k.val + qR) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      · have h3 : ¬(k.val + qR + qL ≤ M) := by omega
        simp [ha, hb, hk, h3]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
  -- Reduce `rightOp` to a linear combination of elementary right operators `R`.
  have hsingle : ∀ (R : BarCar M →ₗ[ℂ] BarCar M),
      (R = shiftR2 M ∨ R = mulR1 M ∨ R = mulRE M ∨ ∃ qR, R = shiftR2n M qR) →
      (-1 : ℂ) ^ r • leftOp n M r xs (R v) + R (leftOp n M r xs v) = 0 := by
    intro R hR
    unfold leftOp
    simp only [smul_add, map_add]
    have t1 : (-1 : ℂ) ^ r • (if r = 0 then shiftL2 M (R v) else 0) +
        R (if r = 0 then shiftL2 M v else 0) = 0 := by
      by_cases hr0 : r = 0
      · subst hr0; simpa using hcomm (shiftL2 M) R 1 (hshiftL2_R R hR) (by norm_num)
      · simp [hr0]
    have t2 : (-1 : ℂ) ^ r • (if h : r = 1 then
          (xs ⟨0, by omega⟩).1 • R v + (xs ⟨0, by omega⟩).2 • mulLE M (R v) else 0) +
        R (if h : r = 1 then
          (xs ⟨0, by omega⟩).1 • v + (xs ⟨0, by omega⟩).2 • mulLE M v else 0) = 0 := by
      by_cases hr1 : r = 1
      · subst hr1
        simp only [↓reduceDIte, pow_one, map_add, map_smul, smul_add]
        have hE := hcomm (mulLE M) R 0 (hmulLE_R R hR) (by norm_num)
        ext k a b
        have hEk := congrArg (fun f : BarCar M => f k a b) hE
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, pow_one] at hEk ⊢
        have hz0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
        rw [hz0]
        linear_combination (xs 0).2 * hEk
      · simp [hr1]
    have t3 : (-1 : ℂ) ^ r • (if 1 ≤ r ∧ r ≤ 2 * n - 1 then
          prod2 xs • shiftL2n M (2 * n - 1 - r) (R v) else 0) +
        R (if 1 ≤ r ∧ r ≤ 2 * n - 1 then
          prod2 xs • shiftL2n M (2 * n - 1 - r) v else 0) = 0 := by
      by_cases h : 1 ≤ r ∧ r ≤ 2 * n - 1
      · simp only [h, and_self, ↓reduceIte, map_smul]
        have hodd : (-1 : ℂ) ^ (r + (2 * n - 1 - r)) = -1 := by
          rw [show r + (2 * n - 1 - r) = 2 * n - 1 by omega]
          rw [pow_neg_one_parity (2 * n - 1) 1 (by omega)]
          norm_num
        have hL := hcomm (shiftL2n M (2 * n - 1 - r)) R (2 * n - 1 - r)
          (hshiftL2n_R (2 * n - 1 - r) R hR) hodd
        rw [smul_comm, ← smul_add, hL, smul_zero]
      · simp [h]
    calc
      ((-1 : ℂ) ^ r • (if r = 0 then shiftL2 M (R v) else 0) +
        (-1 : ℂ) ^ r • (if h : r = 1 then
          (xs ⟨0, by omega⟩).1 • R v + (xs ⟨0, by omega⟩).2 • mulLE M (R v) else 0) +
        (-1 : ℂ) ^ r • (if 1 ≤ r ∧ r ≤ 2 * n - 1 then
          prod2 xs • shiftL2n M (2 * n - 1 - r) (R v) else 0)) +
      (R (if r = 0 then shiftL2 M v else 0) +
        R (if h : r = 1 then (xs ⟨0, by omega⟩).1 • v + (xs ⟨0, by omega⟩).2 • mulLE M v else 0) +
        R (if 1 ≤ r ∧ r ≤ 2 * n - 1 then
          prod2 xs • shiftL2n M (2 * n - 1 - r) v else 0))
          = ((-1 : ℂ) ^ r • (if r = 0 then shiftL2 M (R v) else 0) +
              R (if r = 0 then shiftL2 M v else 0)) +
            ((-1 : ℂ) ^ r • (if h : r = 1 then
              (xs ⟨0, by omega⟩).1 • R v + (xs ⟨0, by omega⟩).2 • mulLE M (R v) else 0) +
              R (if h : r = 1 then
                (xs ⟨0, by omega⟩).1 • v + (xs ⟨0, by omega⟩).2 • mulLE M v else 0)) +
            ((-1 : ℂ) ^ r • (if 1 ≤ r ∧ r ≤ 2 * n - 1 then
              prod2 xs • shiftL2n M (2 * n - 1 - r) (R v) else 0) +
              R (if 1 ≤ r ∧ r ≤ 2 * n - 1 then
                prod2 xs • shiftL2n M (2 * n - 1 - r) v else 0)) := by abel
      _ = 0 := by rw [t1, t2, t3]; simp
  unfold rightOp
  simp only [leftOp_add, smul_add]
  have u1 : (-1 : ℂ) ^ r • leftOp n M r xs (if s = 0 then shiftR2 M v else 0) +
      (if s = 0 then shiftR2 M (leftOp n M r xs v) else 0) = 0 := by
    by_cases hs0 : s = 0
    · subst hs0; simpa using hsingle (shiftR2 M) (Or.inl rfl)
    · simp [hs0, leftOp]
  have u2 : (-1 : ℂ) ^ r • leftOp n M r xs (if h : s = 1 then
        (ys ⟨0, by omega⟩).1 • mulR1 M v + (ys ⟨0, by omega⟩).2 • mulRE M v else 0) +
      (if h : s = 1 then (ys ⟨0, by omega⟩).1 • mulR1 M (leftOp n M r xs v) +
        (ys ⟨0, by omega⟩).2 • mulRE M (leftOp n M r xs v) else 0) = 0 := by
    by_cases hs1 : s = 1
    · subst hs1
      simp only [↓reduceDIte, leftOp_add, leftOp_smul, smul_add]
      have h1 := hsingle (mulR1 M) (Or.inr (Or.inl rfl))
      have h2 := hsingle (mulRE M) (Or.inr (Or.inr (Or.inl rfl)))
      calc
        ((-1 : ℂ) ^ r • ((ys 0).1 • leftOp n M r xs (mulR1 M v)) +
          (-1 : ℂ) ^ r • ((ys 0).2 • leftOp n M r xs (mulRE M v))) +
        ((ys 0).1 • mulR1 M (leftOp n M r xs v) + (ys 0).2 • mulRE M (leftOp n M r xs v))
            = (ys 0).1 • ((-1 : ℂ) ^ r • leftOp n M r xs (mulR1 M v) +
                mulR1 M (leftOp n M r xs v)) +
              (ys 0).2 • ((-1 : ℂ) ^ r • leftOp n M r xs (mulRE M v) +
                mulRE M (leftOp n M r xs v)) := by
              rw [smul_comm ((-1 : ℂ) ^ r), smul_comm ((-1 : ℂ) ^ r), smul_add, smul_add]; abel
        _ = 0 := by rw [h1, h2]; simp
    · simp [hs1, leftOp]
  have u3 : (-1 : ℂ) ^ r • leftOp n M r xs (if 1 ≤ s ∧ s ≤ 2 * n - 1 then
        prod2 ys • shiftR2n M (2 * n - 1 - s) v else 0) +
      (if 1 ≤ s ∧ s ≤ 2 * n - 1 then
        prod2 ys • shiftR2n M (2 * n - 1 - s) (leftOp n M r xs v) else 0) = 0 := by
    by_cases h : 1 ≤ s ∧ s ≤ 2 * n - 1
    · simp only [h, and_self, ↓reduceIte, leftOp_smul]
      have h3 := hsingle (shiftR2n M (2 * n - 1 - s)) (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))
      rw [smul_comm, ← smul_add, h3, smul_zero]
    · simp [h, leftOp]
  calc
    ((-1 : ℂ) ^ r • leftOp n M r xs (if s = 0 then shiftR2 M v else 0) +
      (-1 : ℂ) ^ r • leftOp n M r xs (if h : s = 1 then
        (ys ⟨0, by omega⟩).1 • mulR1 M v + (ys ⟨0, by omega⟩).2 • mulRE M v else 0) +
      (-1 : ℂ) ^ r • leftOp n M r xs (if 1 ≤ s ∧ s ≤ 2 * n - 1 then
        prod2 ys • shiftR2n M (2 * n - 1 - s) v else 0)) +
    ((if s = 0 then shiftR2 M (leftOp n M r xs v) else 0) +
      (if h : s = 1 then (ys ⟨0, by omega⟩).1 • mulR1 M (leftOp n M r xs v) +
        (ys ⟨0, by omega⟩).2 • mulRE M (leftOp n M r xs v) else 0) +
      (if 1 ≤ s ∧ s ≤ 2 * n - 1 then
        prod2 ys • shiftR2n M (2 * n - 1 - s) (leftOp n M r xs v) else 0))
        = ((-1 : ℂ) ^ r • leftOp n M r xs (if s = 0 then shiftR2 M v else 0) +
            (if s = 0 then shiftR2 M (leftOp n M r xs v) else 0)) +
          ((-1 : ℂ) ^ r • leftOp n M r xs (if h : s = 1 then
            (ys ⟨0, by omega⟩).1 • mulR1 M v + (ys ⟨0, by omega⟩).2 • mulRE M v else 0) +
            (if h : s = 1 then (ys ⟨0, by omega⟩).1 • mulR1 M (leftOp n M r xs v) +
              (ys ⟨0, by omega⟩).2 • mulRE M (leftOp n M r xs v) else 0)) +
          ((-1 : ℂ) ^ r • leftOp n M r xs (if 1 ≤ s ∧ s ≤ 2 * n - 1 then
            prod2 ys • shiftR2n M (2 * n - 1 - s) v else 0) +
            (if 1 ≤ s ∧ s ≤ 2 * n - 1 then
              prod2 ys • shiftR2n M (2 * n - 1 - s) (leftOp n M r xs v) else 0)) := by abel
    _ = 0 := by rw [u1, u2, u3]; simp

/-- Pure left `A_∞`-module axiom on `BarCar M` for `M ≤ 2 * n - 2`. -/
private lemma shiftL2n_comp {M : ℕ} (q₁ q₂ : ℕ) (w : BarCar M) :
    shiftL2n M q₁ (shiftL2n M q₂ w) = 0 := by
  ext k a b; simp [shiftL2n]

private lemma shiftL2_comp {M : ℕ} (w : BarCar M) : shiftL2 M (shiftL2 M w) = 0 := by
  ext k a b; simp [shiftL2]

private lemma leftOp_inner_zero {n M r : ℕ} (xs : Fin r → ℂ × ℂ) (v : BarCar M)
    (i : ℕ) (hi : i ∈ Finset.range r) (j : ℕ) (hj : j ∈ Finset.Icc 1 (r - i))
    (hj2 : j ≠ 2) (hj2n : j ≠ 2 * n) :
    leftOp n M (r - j + 1)
      (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v = 0 := by
  rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
  rw [stdM_apply_ne hj2 hj2n]
  have hi_lt : i < r - j + 1 := by omega
  have h0 := (truncBarMu n M (r - j + 1) 0).map_coord_zero ⟨i, hi_lt⟩
    (by simp [finInsert] :
      finInsert i j (fun u => -u) (0 : ℂ × ℂ) xs ⟨i, hi_lt⟩ = 0)
  have h1 := congrArg (fun F => F v ![]) h0
  simp only [truncBarMu_apply, ↓reduceIte] at h1
  have hne : r - j + 1 ≠ 0 := by omega
  simpa [hne] using h1

private lemma leftOp_axiom_one {n M : ℕ} (hn : 1 < n) (hM : M ≤ 2 * n - 2)
    (xs : Fin 1 → ℂ × ℂ) (v : BarCar M) :
    (∑ r1 ∈ Finset.range (1 + 1),
        leftOp n M r1 (fun i => -finTake r1 xs i) (leftOp n M (1 - r1) (finDrop r1 xs) v)) +
    (∑ i ∈ Finset.range 1, ∑ j ∈ Finset.Icc 1 (1 - i),
        leftOp n M (1 - j + 1) (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
    0 := by
  have hin0 : ∑ i ∈ Finset.range 1, ∑ j ∈ Finset.Icc 1 (1 - i),
      leftOp n M (1 - j + 1)
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      leftOp_inner_zero xs v i hi j hj
        (by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj; omega)
        (by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj; omega)
  rw [hin0, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have ht1 : finTake 1 xs ⟨0, by omega⟩ = xs 0 := by simp [finTake]
  have hd0 : finDrop 0 xs ⟨0, by omega⟩ = xs 0 := by simp [finDrop]
  have ht1' : finTake 1 xs 0 = xs 0 := ht1
  have hd0' : finDrop 0 xs 0 = xs 0 := hd0
  ext k a b
  simp only [leftOp, Nat.sub_zero, Nat.sub_self, show (1 : ℕ) ≠ 0 by omega,
    show (0 : ℕ) ≠ 1 by omega, show ¬(1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ 2 * n - 1) by omega,
    show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega, and_self, ↓reduceIte, ↓reduceDIte,
    zero_add, add_zero, prod2_one, Prod.fst_neg, Prod.snd_neg, ht1, hd0, ht1', hd0']
  simp only [bar_add_apply, bar_smul_apply, bar_zero_apply,
    shiftL2_apply, mulLE_apply, shiftL2n_apply]
  have hbad : ¬(k.val + 1 + (2 * n - 2) ≤ M) := by omega
  have hbad2 : ¬(k.val + (2 * n - 2) + 1 ≤ M) := by omega
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
  · simp only [show 2 * n - 1 - 1 = 2 * n - 2 by omega, hbad2,
      show (0 : Fin 2) ≠ 1 by decide, and_false, and_true, ↓reduceDIte, ↓reduceIte]
    by_cases hk : k.val + (2 * n - 2) ≤ M
    · simp only [hk, ↓reduceDIte]; ring
    · simp only [hk, ↓reduceDIte]; ring
  · simp only [show 2 * n - 1 - 1 = 2 * n - 2 by omega, hbad,
      show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
      and_false, and_true, ↓reduceDIte, ↓reduceIte]
    by_cases hk : k.val + 1 ≤ M
    · simp only [hk, ↓reduceDIte]; ring
    · simp only [hk, ↓reduceDIte]; ring

private lemma leftOp_axiom_two {n M : ℕ} (hn : 1 < n) (hM : M ≤ 2 * n - 2)
    (xs : Fin 2 → ℂ × ℂ) (v : BarCar M) :
    (∑ r1 ∈ Finset.range (2 + 1),
        leftOp n M r1 (fun i => -finTake r1 xs i) (leftOp n M (2 - r1) (finDrop r1 xs) v)) +
    (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.Icc 1 (2 - i),
        leftOp n M (2 - j + 1) (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
    0 := by
  have hin : (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.Icc 1 (2 - i),
      leftOp n M (2 - j + 1)
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
      leftOp n M 1 (fun _ => mul2 (xs 0) (xs 1)) v := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h1 : (∑ j ∈ Finset.Icc 1 (2 - 1), leftOp n M (2 - j + 1)
        (finInsert 1 j (fun u => -u) (stdM n j (finSlice 1 j xs)) xs) v) = 0 :=
      Finset.sum_eq_zero fun j hj =>
        leftOp_inner_zero xs v 1 (by simp) j hj (by rw [Finset.mem_Icc] at hj; omega)
          (by rw [Finset.mem_Icc] at hj; omega)
    rw [h1, add_zero, Finset.sum_eq_single 2]
    · refine congrArg (fun x => leftOp n M 1 x v) ?_
      funext t
      have ht : t = 0 := Fin.ext (by omega)
      subst ht
      rw [stdM_two]
      obtain ⟨hs0, hs1⟩ := finSlice_two (by omega : 0 + 2 ≤ 2) xs
      simp [finInsert, hs0, hs1]
    · intro j hj hj2
      exact leftOp_inner_zero xs v 0 (by simp) j hj hj2 (by rw [Finset.mem_Icc] at hj; omega)
    · intro h2; exfalso; apply h2; rw [Finset.mem_Icc]; omega
  rw [hin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hdrop0 : prod2 (finDrop 0 xs) = (xs 0).2 * (xs 1).2 := by
    simp [prod2, finDrop, Fin.prod_univ_two]
  have htake2 : prod2 (fun i => -finTake 2 xs i) = (xs 0).2 * (xs 1).2 := by
    rw [prod2_neg]; simp [prod2, finTake, Fin.prod_univ_two]
  have ht1 : finTake 1 xs ⟨0, by omega⟩ = xs 0 := by simp [finTake]
  have hd1 : finDrop 1 xs ⟨0, by omega⟩ = xs 1 := by simp [finDrop]
  have ht1' : finTake 1 xs 0 = xs 0 := ht1
  have hd1' : finDrop 1 xs 0 = xs 1 := hd1
  ext k a b
  simp only [leftOp, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by omega,
    show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    show (1 : ℕ) ≠ 0 by omega, show (0 : ℕ) ≠ 1 by omega,
    show ¬(1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ 2 * n - 1) by omega,
    show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
    show 1 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 2 * n - 1 by omega,
    and_self, ↓reduceIte, ↓reduceDIte, zero_add, add_zero,
    hdrop0, htake2, prod2_one, Prod.fst_neg, Prod.snd_neg, ht1, hd1, ht1', hd1', mul2]
  simp only [bar_add_apply, bar_smul_apply, bar_zero_apply,
    shiftL2_apply, mulLE_apply, shiftL2n_apply]
  have hq' : 2 * n - 1 - 1 = 2 * n - 2 := by omega
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
  · by_cases hk : k.val + (2 * n - 2) ≤ M
    · have hk1 : k.val + (2 * n - 1 - 2) ≤ M := by omega
      have hq2 : k.val + (2 * n - 1 - 2) + 1 = k.val + (2 * n - 2) := by omega
      simp only [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        and_false, ↓reduceDIte, ↓reduceIte, and_true, hq', hk, hk1, hq2]
      ring
    · have hk2 : ¬(k.val + (2 * n - 1 - 2) + 1 ≤ M) := by omega
      simp only [show (0 : Fin 2) ≠ 1 by decide,
        and_false, ↓reduceDIte, ↓reduceIte, and_true, hq', hk, hk2]
      by_cases hk1 : k.val + (2 * n - 1 - 2) ≤ M
      · simp only [hk1, ↓reduceDIte]; ring
      · simp only [hk1, ↓reduceDIte]; ring
  · by_cases hk : k.val + (2 * n - 2) ≤ M
    · have hk1 : k.val + 1 ≤ M := by omega
      have heq : k.val + 1 + (2 * n - 1 - 2) = k.val + (2 * n - 2) := by omega
      simp only [show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
        and_false, ↓reduceDIte, ↓reduceIte, and_true, hq', hk, hk1, heq]
      ring
    · have hk2 : ¬(k.val + 1 + (2 * n - 1 - 2) ≤ M) := by omega
      simp only [show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide,
        and_false, ↓reduceDIte, ↓reduceIte, and_true, hq', hk, hk2]
      by_cases hk1 : k.val + 1 ≤ M
      · simp only [hk1, ↓reduceDIte]; ring
      · simp only [hk1, ↓reduceDIte]; ring

private lemma leftOp_axiom_mid {n M : ℕ} (hn : 1 < n) (hM : M ≤ 2 * n - 2)
    (r : ℕ) (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hr2 : r ≠ 2) (hr_mid : r ≤ 2 * n - 1)
    (xs : Fin r → ℂ × ℂ) (v : BarCar M) :
    (∑ r1 ∈ Finset.range (r + 1),
        leftOp n M r1 (fun i => -finTake r1 xs i) (leftOp n M (r - r1) (finDrop r1 xs) v)) +
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        leftOp n M (r - j + 1) (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
    0 := by
  have hr3 : 3 ≤ r := by omega
  have hdouble : (∑ r1 ∈ Finset.range (r + 1),
      leftOp n M r1 (fun i => -finTake r1 xs i) (leftOp n M (r - r1) (finDrop r1 xs) v)) =
      leftOp n M 0 (fun i => -finTake 0 xs i) (leftOp n M (r - 0) (finDrop 0 xs) v) +
      leftOp n M 1 (fun i => -finTake 1 xs i) (leftOp n M (r - 1) (finDrop 1 xs) v) +
      leftOp n M (r - 1) (fun i => -finTake (r - 1) xs i)
        (leftOp n M (r - (r - 1)) (finDrop (r - 1) xs) v) +
      leftOp n M r (fun i => -finTake r xs i) (leftOp n M (r - r) (finDrop r xs) v) := by
    have h0m : 0 ∈ Finset.range (r + 1) := by rw [Finset.mem_range]; omega
    have h1m : 1 ∈ (Finset.range (r + 1)).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]; omega
    have hrm1 : r - 1 ∈ ((Finset.range (r + 1)).erase 0).erase 1 := by
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    have hrm : r ∈ (((Finset.range (r + 1)).erase 0).erase 1).erase (r - 1) := by
      simp only [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ h0m, ← Finset.add_sum_erase _ _ h1m,
        ← Finset.add_sum_erase _ _ hrm1, ← Finset.add_sum_erase _ _ hrm]
    have hz : ∑ r1 ∈ ((((Finset.range (r + 1)).erase 0).erase 1).erase (r - 1)).erase r,
        leftOp n M r1 (fun i => -finTake r1 xs i)
          (leftOp n M (r - r1) (finDrop r1 xs) v) = 0 := by
      refine Finset.sum_eq_zero fun r1 hr1 => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hr1
      have hA : r1 ≠ 0 := hr1.2.2.2.1
      have hB : r1 ≠ 1 := hr1.2.2.1
      have hC : r - r1 ≠ 0 := by omega
      have hD : r - r1 ≠ 1 := by omega
      have hL : 1 ≤ r1 ∧ r1 ≤ 2 * n - 1 := by omega
      have hR : 1 ≤ r - r1 ∧ r - r1 ≤ 2 * n - 1 := by omega
      simp only [leftOp, hA, hB, hC, hD, hL, hR, and_self, ↓reduceIte, ↓reduceDIte,
        zero_add, map_smul, shiftL2n_comp, smul_zero]
    rw [hz, add_zero]; abel
  have hin : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
      leftOp n M (r - j + 1)
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
      (term1 0 xs - (-1 : ℂ) ^ (r - 1) * term1 (r - 1) xs) •
        shiftL2n M (2 * n - r) v := by
    have hstep : ∀ i ∈ Finset.range r,
        (∑ j ∈ Finset.Icc 1 (r - i),
          leftOp n M (r - j + 1)
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
        if i < r - 1 then
          prod2 (finInsert i 2 (fun u => -u)
            (mul2 (finSlice i 2 xs 0) (finSlice i 2 xs 1)) xs) •
            shiftL2n M (2 * n - r) v
        else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hlt : i < r - 1
      · rw [if_pos hlt, Finset.sum_eq_single 2]
        · have hlen : r - 2 + 1 ≠ 0 ∧ r - 2 + 1 ≠ 1 ∧
              (1 ≤ r - 2 + 1 ∧ r - 2 + 1 ≤ 2 * n - 1) := by omega
          simp only [leftOp, hlen.1, hlen.2.1, hlen.2.2, and_self, ↓reduceIte, ↓reduceDIte,
            zero_add, stdM_two]
          rw [show 2 * n - 1 - (r - 2 + 1) = 2 * n - r by omega]
        · intro j hj hj2
          exact leftOp_inner_zero xs v i (Finset.mem_range.mpr hi) j hj hj2
            (by rw [Finset.mem_Icc] at hj; omega)
        · intro h2; exfalso; apply h2; rw [Finset.mem_Icc]; omega
      · rw [if_neg hlt]
        refine Finset.sum_eq_zero fun j hj => ?_
        exact leftOp_inner_zero xs v i (Finset.mem_range.mpr hi) j hj
          (by rw [Finset.mem_Icc] at hj; omega)
          (by rw [Finset.mem_Icc] at hj; omega)
    rw [Finset.sum_congr rfl hstep]
    rw [show Finset.range r = Finset.range ((r - 1) + 1) by congr 1; omega,
        Finset.sum_range_succ, if_neg (by omega), add_zero]
    have hpos : ∀ i ∈ Finset.range (r - 1),
        (if i < r - 1 then
          prod2 (finInsert i 2 (fun u => -u)
            (mul2 (finSlice i 2 xs 0) (finSlice i 2 xs 1)) xs) •
            shiftL2n M (2 * n - r) v
         else 0) =
        prod2 (finInsert i 2 (fun u => -u)
          (mul2 (finSlice i 2 xs 0) (finSlice i 2 xs 1)) xs) •
          shiftL2n M (2 * n - r) v := fun i hi => if_pos (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl hpos, ← Finset.sum_smul,
        sum_prod2_insert_m2 (by omega : 2 ≤ r) xs]
  rw [hdouble, hin]
  have hd0 : prod2 (finDrop 0 xs) = prod2 xs := by
    congr 1; exact funext fun i => by simp [finDrop]
  have ht1 : finTake 1 xs ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by
    simp [finTake, show (0 : ℕ) < r by omega]
  have ht1' : finTake 1 xs 0 = xs ⟨0, by omega⟩ := ht1
  have hd1 : prod2 (finDrop 1 xs) = prod2Ex 0 xs :=
    prod2_finSlice_one (by omega : 1 ≤ r) xs
  have htm1 : prod2 (fun i => -finTake (r - 1) xs i) =
      (-1 : ℂ) ^ (r - 1) * prod2Ex (r - 1) xs := by
    rw [prod2_neg, prod2_finTake_pred (by omega : 1 ≤ r) xs]
  have hdm1 : finDrop (r - 1) xs ⟨0, by omega⟩ = xs ⟨r - 1, by omega⟩ := by
    simp [finDrop, show r - 1 < r by omega]
  have htr : prod2 (fun i => -finTake r xs i) = (-1 : ℂ) ^ r * prod2 xs := by
    rw [prod2_neg]; congr 2; exact funext fun i => by simp [finTake, i.isLt]
  have htot0 := prod2_eq_mul_prod2Ex (⟨0, by omega⟩ : Fin r) xs
  have htotm1 := prod2_eq_mul_prod2Ex (⟨r - 1, by omega⟩ : Fin r) xs
  have hp_dm1 : prod2 (finDrop (r - 1) xs) = (xs ⟨r - 1, by omega⟩).2 := by
    unfold prod2
    rw [Finset.prod_eq_single ⟨0, by omega⟩]
    · exact congrArg Prod.snd hdm1
    · intro j _ hj; exfalso; apply hj; ext; dsimp; omega
    · intro h; exfalso; exact h (Finset.mem_univ _)
  ext k a b
  simp only [leftOp, show r ≠ 0 by omega, show r ≠ 1 by omega,
    show r - 0 ≠ 0 by omega, show r - 0 ≠ 1 by omega,
    show r - 1 ≠ 0 by omega, show r - 1 ≠ 1 by omega,
    show r - (r - 1) = 1 by omega, show r - r = 0 by omega,
    show (1 : ℕ) ≠ 0 by omega, show (0 : ℕ) ≠ 1 by omega,
    show ¬(1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ 2 * n - 1) by omega,
    show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
    show 1 ≤ r ∧ r ≤ 2 * n - 1 by omega,
    show 1 ≤ r - 0 ∧ r - 0 ≤ 2 * n - 1 by omega,
    show 1 ≤ r - 1 ∧ r - 1 ≤ 2 * n - 1 by omega,
    and_self, ↓reduceIte, ↓reduceDIte, zero_add, add_zero,
    hd0, ht1, ht1', hd1, htm1, hdm1, htr, hp_dm1, Prod.fst_neg, Prod.snd_neg, prod2_one]
  simp only [bar_add_apply, bar_smul_apply, bar_zero_apply,
    shiftL2_apply, mulLE_apply, shiftL2n_apply, term1,
    show (0 : ℕ) < r by omega, show r - 1 < r by omega, Nat.sub_zero]
  have hq1 : 2 * n - 1 - (r - 1) = 2 * n - r := by omega
  have hp : (-1 : ℂ) ^ r = -((-1 : ℂ) ^ (r - 1)) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
  · by_cases hk : k.val + (2 * n - r) ≤ M
    · have hk1 : k.val + (2 * n - 1 - r) ≤ M := by omega
      have hq3 : k.val + (2 * n - 1 - r) + 1 = k.val + (2 * n - r) := by omega
      simp only [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        and_false, ↓reduceDIte, ↓reduceIte, and_true, hq1, hk, hk1, hq3,
        mul_zero, dite_eq_ite, ite_self]
      rw [hp]
      linear_combination -((-1 : ℂ) ^ (r - 1) * v ⟨k.val + (2 * n - r), by omega⟩ 0 b) *
        htotm1
    · have hk2 : ¬(k.val + (2 * n - 1 - r) + 1 ≤ M) := by omega
      simp only [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        and_false, ↓reduceDIte, ↓reduceIte, and_true, hq1, hk, hk2,
        mul_zero, dite_eq_ite, ite_self]
      ring
  · by_cases hk : k.val + (2 * n - r) ≤ M
    · have hk1 : k.val + 1 ≤ M := by omega
      have hq3 : k.val + 1 + (2 * n - 1 - r) = k.val + (2 * n - r) := by omega
      simp only [show (1 : Fin 2) ≠ 0 by decide,
        and_false, ↓reduceDIte, ↓reduceIte, and_true, hq1, hk, hk1, hq3]
      linear_combination (v ⟨k.val + (2 * n - r), by omega⟩ 1 b) * htot0
    · have hk2 : ¬(k.val + 1 + (2 * n - 1 - r) ≤ M) := by omega
      simp only [show (1 : Fin 2) ≠ 0 by decide,
        and_false, ↓reduceDIte, ↓reduceIte, and_true, hq1, hk, hk2]
      by_cases hk1 : k.val + 1 ≤ M
      · simp only [hk1, ↓reduceDIte]; ring
      · simp only [hk1, ↓reduceDIte]; ring

private lemma leftOp_axiom_2n {n M : ℕ} (hn : 1 < n) (hM : M ≤ 2 * n - 2)
    (xs : Fin (2 * n) → ℂ × ℂ) (v : BarCar M) :
    (∑ r1 ∈ Finset.range (2 * n + 1),
        leftOp n M r1 (fun i => -finTake r1 xs i) (leftOp n M (2 * n - r1) (finDrop r1 xs) v)) +
    (∑ i ∈ Finset.range (2 * n), ∑ j ∈ Finset.Icc 1 (2 * n - i),
        leftOp n M (2 * n - j + 1)
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
    0 := by
  have hdouble : (∑ r1 ∈ Finset.range (2 * n + 1),
      leftOp n M r1 (fun i => -finTake r1 xs i)
        (leftOp n M (2 * n - r1) (finDrop r1 xs) v)) =
      leftOp n M 1 (fun i => -finTake 1 xs i)
        (leftOp n M (2 * n - 1) (finDrop 1 xs) v) +
      leftOp n M (2 * n - 1) (fun i => -finTake (2 * n - 1) xs i)
        (leftOp n M (2 * n - (2 * n - 1)) (finDrop (2 * n - 1) xs) v) := by
    have h1m : 1 ∈ Finset.range (2 * n + 1) := by rw [Finset.mem_range]; omega
    have h2m : 2 * n - 1 ∈ (Finset.range (2 * n + 1)).erase 1 := by
      rw [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.add_sum_erase _ _ h1m, ← Finset.add_sum_erase _ _ h2m]
    have hz : ∑ r1 ∈ ((Finset.range (2 * n + 1)).erase 1).erase (2 * n - 1),
        leftOp n M r1 (fun i => -finTake r1 xs i)
          (leftOp n M (2 * n - r1) (finDrop r1 xs) v) = 0 := by
      refine Finset.sum_eq_zero fun r1 hr1 => ?_
      simp only [Finset.mem_erase, Finset.mem_range] at hr1
      by_cases h0 : r1 = 0
      · subst h0
        rw [leftOp_zero_of_gt hn M (2 * n - 0) (by omega)]
        simp [leftOp]
      · by_cases h2n : r1 = 2 * n
        · subst h2n; rw [leftOp_zero_of_gt hn M (2 * n) le_rfl]
        · have hA : r1 ≠ 1 := hr1.2.1
          have hB : 2 * n - r1 ≠ 0 := by omega
          have hC : 2 * n - r1 ≠ 1 := by omega
          have hL : 1 ≤ r1 ∧ r1 ≤ 2 * n - 1 := by omega
          have hR : 1 ≤ 2 * n - r1 ∧ 2 * n - r1 ≤ 2 * n - 1 := by omega
          simp only [leftOp, h0, hA, hB, hC, hL, hR, and_self, ↓reduceIte, ↓reduceDIte,
            zero_add, map_smul, shiftL2n_comp, smul_zero]
    rw [hz, add_zero]
  have hin : (∑ i ∈ Finset.range (2 * n), ∑ j ∈ Finset.Icc 1 (2 * n - i),
      leftOp n M (2 * n - j + 1)
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
      (term1 0 xs + term1 (2 * n - 1) xs) • shiftL2n M 0 v +
      (prod2 xs • v) := by
    have hstep : ∀ i ∈ Finset.range (2 * n),
        (∑ j ∈ Finset.Icc 1 (2 * n - i),
          leftOp n M (2 * n - j + 1)
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
        (if i < 2 * n - 1 then
          prod2 (finInsert i 2 (fun u => -u)
            (mul2 (finSlice i 2 xs 0) (finSlice i 2 xs 1)) xs) • shiftL2n M 0 v
         else 0) +
        (if i = 0 then prod2 xs • v else 0) := by
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [if_pos (by omega), if_pos rfl]
        have h2m : 2 ∈ Finset.Icc 1 (2 * n - 0) := by rw [Finset.mem_Icc]; omega
        have h2nm : 2 * n ∈ (Finset.Icc 1 (2 * n - 0)).erase 2 := by
          rw [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [← Finset.add_sum_erase _ _ h2m, ← Finset.add_sum_erase _ _ h2nm]
        have hz : ∑ j ∈ ((Finset.Icc 1 (2 * n - 0)).erase 2).erase (2 * n),
            leftOp n M (2 * n - j + 1)
              (finInsert 0 j (fun u => -u) (stdM n j (finSlice 0 j xs)) xs) v = 0 :=
          Finset.sum_eq_zero fun j hj => by
            simp only [Finset.mem_erase] at hj
            exact leftOp_inner_zero xs v 0 (by simp; omega) j hj.2.2 hj.2.1 hj.1
        rw [hz, add_zero]
        congr 1
        · simp only [leftOp, show 2 * n - 2 + 1 ≠ 0 by omega,
            show 2 * n - 2 + 1 ≠ 1 by omega,
            show 1 ≤ 2 * n - 2 + 1 ∧ 2 * n - 2 + 1 ≤ 2 * n - 1 by omega,
            and_self, ↓reduceIte, ↓reduceDIte, zero_add, stdM_two]
          rw [show 2 * n - 1 - (2 * n - 2 + 1) = 0 by omega]
        · simp only [leftOp, show 2 * n - 2 * n + 1 = 1 by omega,
            show (1 : ℕ) ≠ 0 by omega,
            show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
            and_self, ↓reduceIte, ↓reduceDIte, zero_add, stdM_two_mul hn]
          have hfi : finInsert 0 (2 * n) (fun u => -u)
              (prod2 (finSlice 0 (2 * n) xs), 0) xs ⟨0, by omega⟩ =
              (prod2 xs, 0) := by
            simp only [finInsert, show ¬(0 < 0) by omega, ↓reduceIte]
            congr 1; unfold prod2 finSlice; congr 1; ext t; simp [t.isLt]
          have hp0 : prod2 (finInsert 0 (2 * n) (fun u => -u)
              (prod2 (finSlice 0 (2 * n) xs), 0) xs) = 0 :=
            prod2_insert_zero_snd 0 (2 * n) (by omega) (by omega) _ xs
          rw [hfi, hp0, zero_smul, zero_smul, add_zero, add_zero]
      · rw [if_neg hi0, add_zero]
        by_cases hlt : i < 2 * n - 1
        · rw [if_pos hlt]
          rw [Finset.sum_eq_single 2]
          · simp only [leftOp, show 2 * n - 2 + 1 ≠ 0 by omega,
              show 2 * n - 2 + 1 ≠ 1 by omega,
              show 1 ≤ 2 * n - 2 + 1 ∧ 2 * n - 2 + 1 ≤ 2 * n - 1 by omega,
              and_self, ↓reduceIte, ↓reduceDIte, zero_add, stdM_two]
            rw [show 2 * n - 1 - (2 * n - 2 + 1) = 0 by omega]
          · intro j hj hj2
            exact leftOp_inner_zero xs v i (Finset.mem_range.mpr hi) j hj hj2
              (by rw [Finset.mem_Icc] at hj; omega)
          · intro h2; exfalso; apply h2; rw [Finset.mem_Icc]; omega
        · rw [if_neg hlt]
          refine Finset.sum_eq_zero fun j hj => ?_
          exact leftOp_inner_zero xs v i (Finset.mem_range.mpr hi) j hj
            (by rw [Finset.mem_Icc] at hj; omega)
            (by rw [Finset.mem_Icc] at hj; omega)
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    congr 1
    · rw [show Finset.range (2 * n) = Finset.range ((2 * n - 1) + 1) by congr 1; omega,
          Finset.sum_range_succ, if_neg (by omega), add_zero]
      have hpos : ∀ i ∈ Finset.range (2 * n - 1),
          (if i < 2 * n - 1 then
            prod2 (finInsert i 2 (fun u => -u)
              (mul2 (finSlice i 2 xs 0) (finSlice i 2 xs 1)) xs) • shiftL2n M 0 v
           else 0) =
          prod2 (finInsert i 2 (fun u => -u)
            (mul2 (finSlice i 2 xs 0) (finSlice i 2 xs 1)) xs) • shiftL2n M 0 v :=
        fun i hi => if_pos (Finset.mem_range.mp hi)
      rw [Finset.sum_congr rfl hpos, ← Finset.sum_smul,
          sum_prod2_insert_m2 (by omega : 2 ≤ 2 * n) xs]
      have hodd : (-1 : ℂ) ^ (2 * n - 1) = -1 := by
        rw [pow_neg_one_parity (2 * n - 1) 1 (by omega)]; norm_num
      rw [hodd]; congr 1; ring
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [hi]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
  rw [hdouble, hin]
  have ht1 : finTake 1 xs ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by
    simp [finTake, show (0 : ℕ) < 2 * n by omega]
  have ht1' : finTake 1 xs 0 = xs ⟨0, by omega⟩ := ht1
  have hd1 : prod2 (finDrop 1 xs) = prod2Ex 0 xs :=
    prod2_finSlice_one (by omega : 1 ≤ 2 * n) xs
  have htm1 : prod2 (fun i => -finTake (2 * n - 1) xs i) = -prod2Ex (2 * n - 1) xs := by
    rw [prod2_neg, prod2_finTake_pred (by omega : 1 ≤ 2 * n) xs,
        pow_neg_one_parity (2 * n - 1) 1 (by omega)]
    ring
  have hdm1 : finDrop (2 * n - 1) xs ⟨0, by omega⟩ = xs ⟨2 * n - 1, by omega⟩ := by
    simp [finDrop, show 2 * n - 1 < 2 * n by omega]
  have hp_dm1 : prod2 (finDrop (2 * n - 1) xs) = (xs ⟨2 * n - 1, by omega⟩).2 := by
    unfold prod2
    rw [Finset.prod_eq_single ⟨0, by omega⟩]
    · exact congrArg Prod.snd hdm1
    · intro j _ hj; exfalso; apply hj; ext; dsimp; omega
    · intro h; exfalso; exact h (Finset.mem_univ _)
  have htot0 := prod2_eq_mul_prod2Ex (⟨0, by omega⟩ : Fin (2 * n)) xs
  have htotm1 := prod2_eq_mul_prod2Ex (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) xs
  ext k a b
  simp only [leftOp, show 2 * n - 1 ≠ 0 by omega, show 2 * n - 1 ≠ 1 by omega,
    show 2 * n - (2 * n - 1) = 1 by omega,
    show (1 : ℕ) ≠ 0 by omega,
    show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
    show 1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 by omega,
    Nat.sub_self, and_self, ↓reduceIte, ↓reduceDIte, zero_add,
    ht1, ht1', hd1, htm1, hdm1, hp_dm1, Prod.fst_neg, Prod.snd_neg, prod2_one]
  simp only [bar_add_apply, bar_smul_apply, bar_zero_apply,
    mulLE_apply, shiftL2n_apply, term1,
    show (0 : ℕ) < 2 * n by omega, show 2 * n - 1 < 2 * n by omega,
    add_zero, show k.val ≤ M by omega]
  rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
  · simp only [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      and_false, ↓reduceIte, and_true, ↓reduceDIte, mul_zero, dite_eq_ite, ite_self]
    linear_combination (v k 0 b) * htotm1
  · simp only [show (1 : Fin 2) ≠ 0 by decide,
      and_false, and_self, ↓reduceDIte, ↓reduceIte]
    linear_combination (v k 1 b) * htot0

private lemma leftOp_axiom_gt {n M : ℕ} (hn : 1 < n) (_hM : M ≤ 2 * n - 2)
    (r : ℕ) (hr_mid : ¬(r ≤ 2 * n - 1)) (hr2n : r ≠ 2 * n)
    (xs : Fin r → ℂ × ℂ) (v : BarCar M) :
    (∑ r1 ∈ Finset.range (r + 1),
        leftOp n M r1 (fun i => -finTake r1 xs i) (leftOp n M (r - r1) (finDrop r1 xs) v)) +
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        leftOp n M (r - j + 1) (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
    0 := by
  have hgt : 2 * n < r := by omega
  have hdouble : (∑ r1 ∈ Finset.range (r + 1),
      leftOp n M r1 (fun i => -finTake r1 xs i)
        (leftOp n M (r - r1) (finDrop r1 xs) v)) = 0 := by
    refine Finset.sum_eq_zero fun r1 hr1 => ?_
    rw [Finset.mem_range] at hr1
    by_cases h1 : 2 * n ≤ r1
    · rw [leftOp_zero_of_gt hn M r1 h1]
    · by_cases h2 : 2 * n ≤ r - r1
      · rw [leftOp_zero_of_gt hn M (r - r1) h2]
        simp [leftOp]
      · have hA : r1 ≠ 0 := by omega
        have hB : r1 ≠ 1 := by omega
        have hC : r - r1 ≠ 0 := by omega
        have hD : r - r1 ≠ 1 := by omega
        have hL : 1 ≤ r1 ∧ r1 ≤ 2 * n - 1 := by omega
        have hR : 1 ≤ r - r1 ∧ r - r1 ≤ 2 * n - 1 := by omega
        simp only [leftOp, hA, hB, hC, hD, hL, hR, and_self, ↓reduceIte, ↓reduceDIte,
          zero_add, map_smul, shiftL2n_comp, smul_zero]
  have hin : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
      leftOp n M (r - j + 1)
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
    by_cases hj2 : j = 2
    · rw [leftOp_zero_of_gt hn M (r - j + 1) (by omega)]
    · by_cases hj2n : j = 2 * n
      · subst hj2n
        rw [stdM_two_mul hn]
        have hne0 : r - 2 * n + 1 ≠ 0 := by omega
        have hne1 : r - 2 * n + 1 ≠ 1 := by omega
        simp only [leftOp, hne0, hne1, ↓reduceIte, ↓reduceDIte, zero_add]
        split_ifs
        · rw [prod2_insert_zero_snd i (2 * n) (by omega) (by omega), zero_smul]
        · rfl
      · exact leftOp_inner_zero xs v i (Finset.mem_range.mpr hi) j (Finset.mem_Icc.mpr hj) hj2 hj2n
  rw [hdouble, hin, add_zero]


lemma leftOp_axiom {n M : ℕ} (hn : 1 < n) (hM : M ≤ 2 * n - 2)
    (r : ℕ) (xs : Fin r → ℂ × ℂ) (v : BarCar M) :
    (∑ r1 ∈ Finset.range (r + 1),
        leftOp n M r1 (fun i => -finTake r1 xs i) (leftOp n M (r - r1) (finDrop r1 xs) v)) +
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        leftOp n M (r - j + 1) (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v) =
    0 := by
  by_cases hr0 : r = 0
  · subst hr0; simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    simp [leftOp, shiftL2_comp]
  · by_cases hr1 : r = 1
    · subst hr1; exact leftOp_axiom_one hn hM xs v
    · by_cases hr2 : r = 2
      · subst hr2; exact leftOp_axiom_two hn hM xs v
      · by_cases hr_mid : r ≤ 2 * n - 1
        · exact leftOp_axiom_mid hn hM r hr0 hr1 hr2 hr_mid xs v
        · by_cases hr2n : r = 2 * n
          · subst hr2n; exact leftOp_axiom_2n hn hM xs v
          · exact leftOp_axiom_gt hn hM r hr_mid hr2n xs v

/-- Pure right `A_∞`-module axiom on `BarCar M` for `M ≤ 2 * n - 2` (exact mirror of left). -/
lemma rightOp_axiom {n M : ℕ} (hn : 1 < n) (hM : M ≤ 2 * n - 2)
    (s : ℕ) (v : BarCar M) (ys : Fin s → ℂ × ℂ) :
    (∑ s1 ∈ Finset.range (s + 1),
        rightOp n M (s - s1) (rightOp n M s1 v (finTake s1 ys)) (finDrop s1 ys)) +
    (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        rightOp n M (s - j + 1) (-(barParity M v))
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)) =
    0 := by
  -- Reduce `rightOp` to `leftOp` via matrix transpose, input reversal, and `barParity`:
  -- `rightOp n M s v ys = tr (leftOp n M s (rev ys) (barParity M (tr v)))`.
  let tr : BarCar M → BarCar M := fun w k a b => w k b a
  let rev : ∀ {k : ℕ}, (Fin k → ℂ × ℂ) → (Fin k → ℂ × ℂ) :=
    fun {k} y j => y ⟨k - 1 - j.val, by omega⟩
  have hprod2_rev : ∀ {k : ℕ} (y : Fin k → ℂ × ℂ), prod2 (rev y) = prod2 y := by
    intro k y; unfold prod2 rev
    refine Finset.prod_bij (fun (j : Fin k) _ => ⟨k - 1 - j.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro j _; exact ⟨⟨k - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro _ _; rfl
  have hright_eq : ∀ (t : ℕ) (w : BarCar M) (y : Fin t → ℂ × ℂ),
      rightOp n M t w y = tr (leftOp n M t (rev y) (barParity M (tr w))) := by
    intro t w y
    ext k a b
    simp only [rightOp, leftOp, tr, hprod2_rev, bar_add_apply]
    congr 1
    · congr 1
      · by_cases ht0 : t = 0
        · subst ht0
          simp only [↓reduceIte, shiftR2_apply, shiftL2_apply, barParity_apply]
        · simp only [ht0, ↓reduceIte, bar_zero_apply]
      · by_cases ht1 : t = 1
        · subst ht1
          simp only [↓reduceDIte, rev, show 1 - 1 - 0 = 0 by omega, bar_add_apply, bar_smul_apply,
            mulR1_apply, mulRE_apply, mulLE_apply, barParity_apply]
        · simp only [ht1, ↓reduceDIte, bar_zero_apply]
    · by_cases h : 1 ≤ t ∧ t ≤ 2 * n - 1
      · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftR2n_apply, shiftL2n_apply,
          barParity_apply]
      · simp only [h, ↓reduceIte, bar_zero_apply]
  have htr_inv : ∀ (w : BarCar M), tr (tr w) = w := fun _ => rfl
  have hleft_cast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (z₁ : Fin k₁ → ℂ × ℂ) (z₂ : Fin k₂ → ℂ × ℂ)
      (w : BarCar M), (∀ j : Fin k₁, z₁ j = z₂ ⟨j.val, hk ▸ j.isLt⟩) →
      leftOp n M k₁ z₁ w = leftOp n M k₂ z₂ w := by
    intro k₁ k₂ hk z₁ z₂ w h; subst hk; rw [funext h]
  have hleft_parity : ∀ (t : ℕ) (y : Fin t → ℂ × ℂ) (w : BarCar M),
      barParity M (leftOp n M t y w) = (-1 : ℂ) ^ (t + 1) • leftOp n M t y (barParity M w) := by
    intro t y w
    ext k a b
    simp only [leftOp, barParity_apply, bar_add_apply, bar_smul_apply]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by omega, ↓reduceDIte,
        show ¬(1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ 2 * n - 1) by omega, bar_zero_apply,
        shiftL2_apply, barParity_apply, add_zero]
      by_cases h : k.val + 1 ≤ M ∧ a = 1
      · simp only [h, and_self, ↓reduceDIte, pow_succ]; ring
      · simp only [h, ↓reduceDIte, mul_zero]
    · by_cases ht1 : t = 1
      · subst ht1
        simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ↓reduceDIte,
          show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega, and_self,
          bar_add_apply, bar_smul_apply, bar_zero_apply, mulLE_apply, shiftL2n_apply,
          barParity_apply, zero_add, show (1 : ℕ) + 1 = 2 by omega]
        have hev : (-1 : ℂ) ^ (2 * n - 2) = 1 := by
          rw [pow_neg_one_parity (2 * n - 2) 0 (by omega)]; norm_num
        have hq : 2 * n - 1 - 1 = 2 * n - 2 := by omega
        by_cases ha : a = 1
        · simp only [ha, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, and_false, ↓reduceDIte]; ring
        · by_cases hk : k.val + (2 * n - 2) ≤ M ∧ a = 0
          · simp only [hq, hk, and_self, ↓reduceDIte,
              show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, pow_add, hev, mul_one]; ring
          · simp only [ha, ↓reduceIte, hq, hk, ↓reduceDIte]; ring
      · simp only [ht0, ht1, ↓reduceIte, ↓reduceDIte, bar_zero_apply, zero_add]
        by_cases h : 1 ≤ t ∧ t ≤ 2 * n - 1
        · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftL2n_apply, barParity_apply]
          by_cases hk : k.val + (2 * n - 1 - t) ≤ M ∧ a = 0
          · simp only [hk, and_self, ↓reduceDIte]
            have hp : (-1 : ℂ) ^ (2 * n - 1 - t) = (-1 : ℂ) ^ (t + 1) :=
              pow_neg_one_parity _ _ (by omega)
            have hsq : (-1 : ℂ) ^ (t + 1) * (-1 : ℂ) ^ (t + 1) = 1 := by
              rw [← pow_add, show t + 1 + (t + 1) = 2 * (t + 1) by omega, pow_mul]; norm_num
            rw [pow_add (-1 : ℂ) k.val (2 * n - 1 - t), hp]
            linear_combination
              -((-1 : ℂ) ^ k.val * prod2 y * w ⟨k.val + (2 * n - 1 - t), by omega⟩ 1 b) * hsq
          · simp only [hk, ↓reduceDIte, mul_zero]
        · simp only [h, ↓reduceIte, bar_zero_apply, mul_zero]
  -- Now apply `leftOp_axiom` to `rev ys` and `tr v`, then hit with `tr ∘ barParity`!
  have hL := leftOp_axiom hn hM s (rev ys) (tr v)
  have htr_zero : ∀ w : BarCar M, w = 0 → tr w = 0 := fun w hw => by subst hw; rfl
  have hbp_inv : ∀ w : BarCar M, barParity M (barParity M w) = w := by
    intro w; ext k a b; simp only [barParity_apply]
    rw [← mul_assoc, ← pow_add, show k.val + k.val = 2 * k.val by omega, pow_mul]; norm_num
  have hsum1 :
      (∑ s1 ∈ Finset.range (s + 1),
          rightOp n M (s - s1) (rightOp n M s1 v (finTake s1 ys)) (finDrop s1 ys)) =
      (-1 : ℂ) ^ (s + 1) • tr (∑ r1 ∈ Finset.range (s + 1),
          leftOp n M r1 (fun i => -finTake r1 (rev ys) i)
            (leftOp n M (s - r1) (finDrop r1 (rev ys)) (tr v))) := by
    have htr_sum : ∀ (S : Finset ℕ) (g : ℕ → BarCar M),
        tr (∑ x ∈ S, g x) = ∑ x ∈ S, tr (g x) := by
      intro S g; ext k a b; simp [tr, Finset.sum_apply]
    rw [htr_sum, Finset.smul_sum]
    refine Finset.sum_bij (fun s1 _ => s - s1) ?_ ?_ ?_ ?_
    · intro s1 hs1; rw [Finset.mem_range] at hs1 ⊢; omega
    · intro s1 hs1 s2 hs2 h; rw [Finset.mem_range] at hs1 hs2; omega
    · intro r1 hr1
      rw [Finset.mem_range] at hr1
      exact ⟨s - r1, by rw [Finset.mem_range]; omega, by omega⟩
    · intro s1 hs1
      rw [Finset.mem_range] at hs1
      have hss1 : s - (s - s1) = s1 := by omega
      have hrev_drop : rev (finDrop s1 ys) = finTake (s - s1) (rev ys) := by
        funext j
        simp only [rev, finDrop, finTake, show s1 + (s - s1 - 1 - j.val) < s by omega,
          show j.val < s by omega, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      have hinner_eq : leftOp n M s1 (rev (finTake s1 ys)) (tr v) =
          leftOp n M (s - (s - s1)) (finDrop (s - s1) (rev ys)) (tr v) := by
        refine hleft_cast hss1.symm _ _ _ fun j => ?_
        simp only [rev, finTake, finDrop, show s1 - 1 - j.val < s by omega,
          show s - s1 + j.val < s by omega, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      rw [hright_eq, hright_eq, htr_inv, hleft_parity, hbp_inv, leftOp_smul, leftOp_neg,
          hrev_drop, hinner_eq]
      change (-1 : ℂ) ^ (s1 + 1) • tr _ = (-1 : ℂ) ^ (s + 1) • ((-1 : ℂ) ^ (s - s1) • tr _)
      rw [smul_smul]
      congr 1
      have hpar : (-1 : ℂ) ^ (s + 1) * (-1 : ℂ) ^ (s - s1) = (-1 : ℂ) ^ (s1 + 1) := by
        rw [← pow_add]
        exact pow_neg_one_parity _ _ (by omega)
      exact hpar.symm
  have hsum2 :
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
          rightOp n M (s - j + 1) (-(barParity M v))
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)) =
      (-1 : ℂ) ^ (s + 1) • tr (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
          leftOp n M (s - j + 1)
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j (rev ys))) (rev ys)) (tr v)) := by
    have htr_sum : ∀ (S : Finset ℕ) (g : ℕ → BarCar M),
        tr (∑ x ∈ S, g x) = ∑ x ∈ S, tr (g x) := by
      intro S g; ext k a b; simp [tr, Finset.sum_apply]
    have htr_smul : ∀ (c : ℂ) (w : BarCar M), tr (c • w) = c • tr w := fun _ _ => rfl
    rw [htr_sum, Finset.smul_sum]
    have hswap : ∀ {f : ℕ → ℕ → BarCar M},
        (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i), f i j) =
        ∑ j ∈ Finset.Icc 1 s, ∑ i ∈ Finset.range (s + 1 - j), f i j := by
      intro f
      have h1 : ∀ i ∈ Finset.range s,
          (∑ j ∈ Finset.Icc 1 (s - i), f i j) =
          ∑ j ∈ Finset.Icc 1 s, if i + j ≤ s then f i j else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      have h2 : ∀ j ∈ Finset.Icc 1 s,
          (∑ i ∈ Finset.range (s + 1 - j), f i j) =
          ∑ i ∈ Finset.range s, if i + j ≤ s then f i j else 0 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j hj => (h2 j hj).symm
    have hLHS :
        (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
          rightOp n M (s - j + 1) (-(barParity M v))
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)) =
        ∑ j ∈ Finset.Icc 1 s, ∑ i ∈ Finset.range (s + 1 - j),
          rightOp n M (s - j + 1) (-(barParity M v))
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) := hswap
    have hRHS :
        (∑ i ∈ Finset.range s, (-1 : ℂ) ^ (s + 1) • tr (∑ j ∈ Finset.Icc 1 (s - i),
          leftOp n M (s - j + 1)
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j (rev ys))) (rev ys)) (tr v))) =
        ∑ j ∈ Finset.Icc 1 s, ∑ i ∈ Finset.range (s + 1 - j),
          (-1 : ℂ) ^ (s + 1) • tr (leftOp n M (s - j + 1)
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j (rev ys))) (rev ys)) (tr v)) := by
      have hc : ∀ i ∈ Finset.range s,
          (-1 : ℂ) ^ (s + 1) • tr (∑ j ∈ Finset.Icc 1 (s - i),
            leftOp n M (s - j + 1)
              (finInsert i j (fun u => -u) (stdM n j (finSlice i j (rev ys))) (rev ys)) (tr v)) =
          ∑ j ∈ Finset.Icc 1 (s - i), (-1 : ℂ) ^ (s + 1) • tr (leftOp n M (s - j + 1)
              (finInsert i j (fun u => -u) (stdM n j (finSlice i j (rev ys))) (rev ys))
              (tr v)) := by
        intro i _; rw [htr_sum, Finset.smul_sum]
      rw [Finset.sum_congr rfl hc]
      exact hswap
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    refine Finset.sum_bij (fun i _ => s - i - j) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_range] at hi₁ hi₂; omega
    · intro i' hi'; rw [Finset.mem_range] at hi'
      exact ⟨s - i' - j, by rw [Finset.mem_range]; omega, by omega⟩
    · intro i hi
      rw [Finset.mem_range] at hi
      have hstdM_rev : ∀ (k : ℕ) (z : Fin k → ℂ × ℂ), stdM n k (rev z) = stdM n k z := by
        intro k z
        by_cases h2 : k = 2
        · subst h2; rw [stdM_two, stdM_two]; ext <;> simp [mul2, rev] <;> ring
        · by_cases h2n : k = 2 * n
          · subst h2n; rw [stdM_two_mul hn, stdM_two_mul hn, hprod2_rev]
          · rw [stdM_apply_ne h2 h2n, stdM_apply_ne h2 h2n]
      have hslice_rev : rev (finSlice i j ys) = finSlice (s - i - j) j (rev ys) := by
        funext t
        simp only [rev, finSlice, show i + (j - 1 - t.val) < s by omega,
          show s - i - j + t.val < s by omega, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      have hmid_eq : stdM n j (finSlice i j ys) = stdM n j (finSlice (s - i - j) j (rev ys)) := by
        rw [← hstdM_rev j (finSlice i j ys), hslice_rev]
      have harg_eq : barParity M (tr (-(barParity M v))) = -tr v := by
        ext k a b
        simp only [barParity_apply, tr, Pi.neg_apply]
        have hsq : (-1 : ℂ) ^ k.val * (-1 : ℂ) ^ k.val = 1 := by
          rw [← pow_add, show k.val + k.val = 2 * k.val by omega, pow_mul]; norm_num
        linear_combination (v k b a) * (-hsq)
      rw [hmid_eq, hright_eq, harg_eq]
      by_cases hje : j = 2 ∨ j = 2 * n
      · have hrev_ins :
            rev (finInsert i j (fun u => -u)
              (stdM n j (finSlice (s - i - j) j (rev ys))) ys) =
            fun t => -(Function.update
              (finInsert (s - i - j) j (fun u => -u)
                (stdM n j (finSlice (s - i - j) j (rev ys))) (rev ys))
              ⟨s - i - j, by omega⟩ (-(stdM n j (finSlice (s - i - j) j (rev ys)))) t) := by
          funext t
          by_cases ht1 : t.val < s - i - j
          · have h1 : ¬(s - j - t.val < i) := by omega
            have h2 : s - j - t.val ≠ i := by omega
            have h3 : s - j - t.val - 1 + j < s := by omega
            have h4 : t.val < s := by omega
            have hne : t ≠ ⟨s - i - j, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp only [rev, finInsert, Function.update_of_ne hne, Nat.add_sub_cancel,
              ht1, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, neg_neg]
            congr 1; ext; dsimp; omega
          · by_cases ht2 : t.val = s - i - j
            · have hteq : t = ⟨s - i - j, by omega⟩ := Fin.ext ht2
              rw [hteq]
              have h2 : s - j - (s - i - j) = i := by omega
              simp only [rev, finInsert, Function.update_self, Nat.add_sub_cancel,
                h2, ↓reduceIte, lt_irrefl, neg_neg]
            · have h1 : s - j - t.val < i := by omega
              have h2 : s - j - t.val < s := by omega
              have h3 : t.val - 1 + j < s := by omega
              have hne : t ≠ ⟨s - i - j, by omega⟩ := fun h => ht2 (congrArg Fin.val h)
              simp only [rev, finInsert, Function.update_of_ne hne, Nat.add_sub_cancel,
                ht1, ht2, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
              congr 2; ext; dsimp; omega
        -- Use multilinearity of `leftOp` in coordinate `s - i - j` and `leftOp_neg`!
        have hmult_neg : ∀ (k : ℕ) (z : Fin k → ℂ × ℂ) (idx : Fin k) (w : BarCar M),
            leftOp n M k (Function.update z idx (-(z idx))) w = -(leftOp n M k z w) := by
          intro k z idx w
          have h1 := (truncBarMu n M k 0).map_update_smul z idx (-1 : ℂ) (z idx)
          have h2 := congrArg (fun F => F w ![]) h1
          have hupd : Function.update z idx (z idx) = z := Function.update_eq_self idx z
          have hneg : Function.update z idx ((-1 : ℂ) • z idx) =
              Function.update z idx (-(z idx)) := by congr 1; simp
          rw [hupd, hneg] at h2
          by_cases hk0 : k = 0
          · subst hk0; exact absurd idx.isLt (by omega)
          · simp only [truncBarMu_apply, ↓reduceIte, hk0, add_zero, LinearMap.smul_apply,
              neg_one_smul, neg_apply] at h2
            exact h2
        have hself : Function.update
            (finInsert (s - i - j) j (fun u => -u)
              (stdM n j (finSlice (s - i - j) j (rev ys))) (rev ys))
            ⟨s - i - j, by omega⟩
            (-(stdM n j (finSlice (s - i - j) j (rev ys)))) =
            Function.update
              (finInsert (s - i - j) j (fun u => -u)
                (stdM n j (finSlice (s - i - j) j (rev ys))) (rev ys))
              ⟨s - i - j, by omega⟩
              (-((finInsert (s - i - j) j (fun u => -u)
                (stdM n j (finSlice (s - i - j) j (rev ys))) (rev ys)) ⟨s - i - j, by omega⟩)) := by
          congr 1; simp [finInsert]
        have hneg_tr : -tr v = (-1 : ℂ) • tr v := (neg_one_smul ℂ (tr v)).symm
        rw [hrev_ins, hneg_tr, leftOp_smul, leftOp_neg, hself, hmult_neg]
        simp only [neg_one_smul, smul_neg, neg_neg]
        change (-1 : ℂ) ^ (s - j + 1) • tr _ = (-1 : ℂ) ^ (s + 1) • tr _
        congr 1
        refine pow_neg_one_parity _ _ ?_
        rcases hje with rfl | rfl <;> omega
      · have hj2 : j ≠ 2 := fun h => hje (Or.inl h)
        have hj2n : j ≠ 2 * n := fun h => hje (Or.inr h)
        rw [stdM_apply_ne hj2 hj2n]
        have hzero : ∀ (z : Fin (s - j + 1) → ℂ × ℂ) (idx : Fin (s - j + 1)) (w : BarCar M),
            z idx = 0 → leftOp n M (s - j + 1) z w = 0 := by
          intro z idx w hz
          have h0 := (truncBarMu n M (s - j + 1) 0).map_coord_zero idx hz
          have h1 := congrArg (fun F => F w ![]) h0
          have hne0 : s - j + 1 ≠ 0 := by omega
          simpa [truncBarMu_apply, hne0] using h1
        have hz1 : leftOp n M (s - j + 1)
            (rev (finInsert i j (fun u => -u) 0 ys)) (-(tr v)) = 0 :=
          hzero _ ⟨s - i - j, by omega⟩ _ (by
            simp only [rev, finInsert, Nat.add_sub_cancel,
              show s - j - (s - i - j) = i by omega, ↓reduceIte, lt_irrefl])
        have hz2 : leftOp n M (s - j + 1)
            (finInsert (s - i - j) j (fun u => -u) 0 (rev ys)) (tr v) = 0 :=
          hzero _ ⟨s - i - j, by omega⟩ _ (by simp [finInsert])
        rw [hz1, hz2]; ext k a b; simp [tr]
  rw [hsum1, hsum2, ← smul_add]
  have htr_add : ∀ w₁ w₂ : BarCar M, tr w₁ + tr w₂ = tr (w₁ + w₂) := fun _ _ => rfl
  rw [htr_add, hL]
  ext k a b; simp [tr]

/-- The truncated reduced bar `A_∞`-bimodule `B_{≤ M}` over `stdAn n hn` (for `M ≤ 2 * n - 2`). -/
abbrev truncBar (n : ℕ) (hn : 1 < n) (M : ℕ) (hM : M ≤ 2 * n - 2) :
    AInfBimodule (stdAn n hn) where
  Carrier := BarCar M
  parity := barParity M
  parity_inv v := by
    ext k a b
    simp only [barParity, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_assoc, ← pow_add, show k.val + k.val = 2 * k.val by omega, pow_mul]; norm_num
  mu := truncBarMu n M
  mu_parity r s xs v ys := by
    simp only [truncBarMu_apply, LinearMap.id_apply]
    have hL : ∀ w, barParity M (leftOp n M r xs w) =
        (-1 : ℂ) ^ (r + 1) • leftOp n M r xs (barParity M w) := by
      intro w; ext k a b
      simp only [leftOp, barParity_apply, bar_add_apply, bar_smul_apply]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by omega, ↓reduceDIte,
          show ¬(1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ 2 * n - 1) by omega, bar_zero_apply,
          shiftL2_apply, barParity_apply, add_zero]
        by_cases h : k.val + 1 ≤ M ∧ a = 1
        · simp only [h, and_self, ↓reduceDIte, pow_succ]; ring
        · simp only [h, ↓reduceDIte, mul_zero]
      · by_cases hr1 : r = 1
        · subst hr1
          simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ↓reduceDIte,
            show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega, and_self,
            bar_add_apply, bar_smul_apply, bar_zero_apply, mulLE_apply, shiftL2n_apply,
            barParity_apply, zero_add, show (1 : ℕ) + 1 = 2 by omega]
          have hev : (-1 : ℂ) ^ (2 * n - 2) = 1 := by
            rw [pow_neg_one_parity (2 * n - 2) 0 (by omega)]; norm_num
          have hq : 2 * n - 1 - 1 = 2 * n - 2 := by omega
          by_cases ha : a = 1
          · simp only [ha, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, and_false, ↓reduceDIte]; ring
          · by_cases hk : k.val + (2 * n - 2) ≤ M ∧ a = 0
            · simp only [hq, hk, and_self, ↓reduceDIte,
                show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, pow_add, hev, mul_one]; ring
            · simp only [ha, ↓reduceIte, hq, hk, ↓reduceDIte]; ring
        · simp only [hr0, hr1, ↓reduceIte, ↓reduceDIte, bar_zero_apply, zero_add]
          by_cases h : 1 ≤ r ∧ r ≤ 2 * n - 1
          · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftL2n_apply, barParity_apply]
            by_cases hk : k.val + (2 * n - 1 - r) ≤ M ∧ a = 0
            · simp only [hk, and_self, ↓reduceDIte]
              have hp : (-1 : ℂ) ^ (2 * n - 1 - r) = (-1 : ℂ) ^ (r + 1) :=
                pow_neg_one_parity _ _ (by omega)
              have hsq : (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (r + 1) = 1 := by
                rw [← pow_add, show r + 1 + (r + 1) = 2 * (r + 1) by omega, pow_mul]; norm_num
              rw [pow_add (-1 : ℂ) k.val (2 * n - 1 - r), hp]
              linear_combination
                -((-1 : ℂ) ^ k.val * prod2 xs * w ⟨k.val + (2 * n - 1 - r), by omega⟩ 1 b) * hsq
            · simp only [hk, ↓reduceDIte, mul_zero]
          · simp only [h, ↓reduceIte, bar_zero_apply, mul_zero]
    have hR : ∀ w, barParity M (rightOp n M s w ys) =
        (-1 : ℂ) ^ (s + 1) • rightOp n M s (barParity M w) ys := by
      intro w; ext k a b
      simp only [rightOp, barParity_apply, bar_add_apply, bar_smul_apply]
      by_cases hs0 : s = 0
      · subst hs0
        simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by omega, ↓reduceDIte,
          show ¬(1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ 2 * n - 1) by omega, bar_zero_apply,
          shiftR2_apply, barParity_apply, add_zero]
        by_cases h : k.val + 1 ≤ M ∧ b = 1
        · simp only [h, and_self, ↓reduceDIte, pow_succ]; ring
        · simp only [h, ↓reduceDIte, mul_zero]
      · by_cases hs1 : s = 1
        · subst hs1
          simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, ↓reduceDIte,
            show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega, and_self,
            bar_add_apply, bar_smul_apply, bar_zero_apply, mulR1_apply, mulRE_apply,
            shiftR2n_apply, barParity_apply, zero_add, show (1 : ℕ) + 1 = 2 by omega]
          have hev : (-1 : ℂ) ^ (2 * n - 2) = 1 := by
            rw [pow_neg_one_parity (2 * n - 2) 0 (by omega)]; norm_num
          have hq : 2 * n - 1 - 1 = 2 * n - 2 := by omega
          by_cases hb : b = 1
          · simp only [hb, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, and_false, ↓reduceDIte]; ring
          · by_cases hk : k.val + (2 * n - 2) ≤ M ∧ b = 0
            · simp only [hq, hk, and_self, ↓reduceDIte,
                show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, pow_add, hev, mul_one]; ring
            · simp only [hb, ↓reduceIte, hq, hk, ↓reduceDIte]; ring
        · simp only [hs0, hs1, ↓reduceIte, ↓reduceDIte, bar_zero_apply, zero_add]
          by_cases h : 1 ≤ s ∧ s ≤ 2 * n - 1
          · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftR2n_apply, barParity_apply]
            by_cases hk : k.val + (2 * n - 1 - s) ≤ M ∧ b = 0
            · simp only [hk, and_self, ↓reduceDIte]
              have hp : (-1 : ℂ) ^ (2 * n - 1 - s) = (-1 : ℂ) ^ (s + 1) :=
                pow_neg_one_parity _ _ (by omega)
              have hsq : (-1 : ℂ) ^ k.val * (-1 : ℂ) ^ k.val = 1 := by
                rw [← pow_add, show k.val + k.val = 2 * k.val by omega, pow_mul]; norm_num
              have hsq2 : (-1 : ℂ) ^ (k.val + (2 * n - 1 - s)) *
                  (-1 : ℂ) ^ (k.val + (2 * n - 1 - s)) = 1 := by
                rw [← pow_add, show k.val + (2 * n - 1 - s) + (k.val + (2 * n - 1 - s)) =
                  2 * (k.val + (2 * n - 1 - s)) by omega, pow_mul]; norm_num
              rw [show (-1 : ℂ) ^ k.val * (prod2 ys * ((-1 : ℂ) ^ (k.val + (2 * n - 1 - s)) *
                  w ⟨k.val + (2 * n - 1 - s), by omega⟩ a 1)) =
                ((-1 : ℂ) ^ k.val * (-1 : ℂ) ^ k.val) * (-1 : ℂ) ^ (2 * n - 1 - s) *
                  (prod2 ys * w ⟨k.val + (2 * n - 1 - s), by omega⟩ a 1) by
                  rw [pow_add (-1 : ℂ) k.val (2 * n - 1 - s)]; ring,
                show (-1 : ℂ) ^ (s + 1) * (prod2 ys * ((-1 : ℂ) ^ (k.val + (2 * n - 1 - s)) *
                  ((-1 : ℂ) ^ (k.val + (2 * n - 1 - s)) *
                    w ⟨k.val + (2 * n - 1 - s), by omega⟩ a 1))) =
                (-1 : ℂ) ^ (s + 1) * ((-1 : ℂ) ^ (k.val + (2 * n - 1 - s)) *
                  (-1 : ℂ) ^ (k.val + (2 * n - 1 - s))) *
                  (prod2 ys * w ⟨k.val + (2 * n - 1 - s), by omega⟩ a 1) by ring,
                hsq, hsq2, hp]
              ring
            · simp only [hk, ↓reduceDIte, mul_zero]
          · simp only [h, ↓reduceIte, bar_zero_apply, mul_zero]
    rw [map_add, smul_add]
    congr 1
    · by_cases hs : s = 0
      · subst hs; simp [hL]
      · simp [hs]
    · by_cases hr : r = 0
      · subst hr; simp [hR]
      · simp [hr]
  bimod_axiom r s xs v ys := by
    have hrp : ∀ u : ℂ × ℂ, (stdAn n hn).rparity u = -u := fun _ => rfl
    have hrpfun : ⇑(stdAn n hn).rparity = fun u : ℂ × ℂ => -u := rfl
    simp only [truncBarMu_apply, hrp, hrpfun]
    by_cases hr0 : r = 0
    · subst hr0
      by_cases hs0 : s = 0
      · subst hs0
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ↓reduceIte,
          Finset.range_zero, Finset.sum_empty, add_zero]
        have hL0 := leftOp_axiom hn hM 0 xs v
        have hR0 := rightOp_axiom hn hM 0 v ys
        have hC0 := leftOp_rightOp_anticomm n M 0 0 xs v ys
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
          Finset.range_zero, Finset.sum_empty, add_zero] at hL0 hR0
        have hft : (fun i : Fin 0 => -finTake 0 xs i) = xs := funext fun i => Fin.elim0 i
        have hfd : finDrop 0 xs = xs := funext fun i => Fin.elim0 i
        have hft' : finTake 0 ys = ys := funext fun i => Fin.elim0 i
        have hfd' : finDrop 0 ys = ys := funext fun i => Fin.elim0 i
        have hneg : (fun i : Fin 0 => -xs i) = xs := funext fun i => Fin.elim0 i
        rw [hft, hfd] at hL0 ⊢
        rw [hft', hfd'] at hR0 ⊢
        rw [hneg] at hC0
        rw [leftOp_add, rightOp_add]
        calc
          leftOp n M 0 xs (leftOp n M 0 xs v) + leftOp n M 0 xs (rightOp n M 0 v ys) +
              (rightOp n M 0 (leftOp n M 0 xs v) ys + rightOp n M 0 (rightOp n M 0 v ys) ys)
              = leftOp n M 0 xs (leftOp n M 0 xs v) +
                (leftOp n M 0 xs (rightOp n M 0 v ys) + rightOp n M 0 (leftOp n M 0 xs v) ys) +
                rightOp n M 0 (rightOp n M 0 v ys) ys := by abel
          _ = 0 := by rw [hL0, hC0, hR0]; simp
      · -- `r = 0, s > 0`
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ↓reduceIte,
          Finset.range_zero, Finset.sum_empty, add_zero]
        have hft0 : (fun i : Fin 0 => -finTake 0 xs i) = xs := funext fun i => Fin.elim0 i
        have hfd0 : finDrop 0 xs = xs := funext fun i => Fin.elim0 i
        have hstep : ∀ s1 ∈ Finset.range (s + 1),
            ((if s - s1 = 0 then leftOp n M 0 (fun i => -finTake 0 xs i)
                ((if s1 = 0 then leftOp n M 0 (finDrop 0 xs) v else 0) +
                  rightOp n M s1 v (finTake s1 ys)) else 0) +
              rightOp n M (s - s1)
                ((if s1 = 0 then leftOp n M 0 (finDrop 0 xs) v else 0) +
                  rightOp n M s1 v (finTake s1 ys)) (finDrop s1 ys)) =
            rightOp n M (s - s1) (rightOp n M s1 v (finTake s1 ys)) (finDrop s1 ys) +
            (if s1 = s then leftOp n M 0 xs (rightOp n M s v ys) else 0) +
            (if s1 = 0 then rightOp n M s (leftOp n M 0 xs v) ys else 0) := by
          intro s1 hs1
          rw [Finset.mem_range] at hs1
          rw [hft0, hfd0]
          by_cases hss : s1 = s
          · rw [hss]
            have htake : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
            simp [hs0, htake, add_comm]
          · by_cases hs10 : s1 = 0
            · rw [hs10]
              have hdrop : finDrop 0 ys = ys := funext fun i => by simp [finDrop]
              simp [hs0, Ne.symm hs0, hdrop, rightOp_add, add_comm]
            · have hsub : s - s1 ≠ 0 := by omega
              simp [hss, hs10, hsub]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have h1 : (∑ s1 ∈ Finset.range (s + 1),
            if s1 = s then leftOp n M 0 xs (rightOp n M s v ys) else 0) =
            leftOp n M 0 xs (rightOp n M s v ys) := by
          rw [Finset.sum_eq_single s]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self s))
        have h2 : (∑ s1 ∈ Finset.range (s + 1),
            if s1 = 0 then rightOp n M s (leftOp n M 0 xs v) ys else 0) =
            rightOp n M s (leftOp n M 0 xs v) ys := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos s))
        have hC := leftOp_rightOp_anticomm n M 0 s xs v ys
        have hneg : (fun i : Fin 0 => -xs i) = xs := funext fun i => Fin.elim0 i
        rw [hneg] at hC
        have hR := rightOp_axiom hn hM s v ys
        have hinner : (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
            ((if s - j + 1 = 0 then
                leftOp n M 0 (fun t => -xs t) (-(barParity M v)) else 0) +
              rightOp n M (s - j + 1) (-(barParity M v))
                (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys))) =
            ∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
              rightOp n M (s - j + 1) (-(barParity M v))
                (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp
        rw [h1, h2, hinner]
        calc
          ((∑ s1 ∈ Finset.range (s + 1),
              rightOp n M (s - s1) (rightOp n M s1 v (finTake s1 ys)) (finDrop s1 ys)) +
            leftOp n M 0 xs (rightOp n M s v ys) +
            rightOp n M s (leftOp n M 0 xs v) ys) +
          (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
            rightOp n M (s - j + 1) (-(barParity M v))
              (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys))
              = ((∑ s1 ∈ Finset.range (s + 1),
                  rightOp n M (s - s1) (rightOp n M s1 v (finTake s1 ys)) (finDrop s1 ys)) +
                (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
                  rightOp n M (s - j + 1) (-(barParity M v))
                    (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys))) +
                (leftOp n M 0 xs (rightOp n M s v ys) +
                  rightOp n M s (leftOp n M 0 xs v) ys) := by abel
          _ = 0 := by rw [hR, hC, add_zero]
    · by_cases hs0 : s = 0
      · -- `r > 0, s = 0`
        subst hs0
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ↓reduceIte,
          Finset.range_zero, Finset.sum_empty, add_zero]
        have hft0 : finTake 0 ys = ys := funext fun i => Fin.elim0 i
        have hfd0 : finDrop 0 ys = ys := funext fun i => Fin.elim0 i
        have hstep : ∀ r1 ∈ Finset.range (r + 1),
            (leftOp n M r1 (fun i => -finTake r1 xs i)
              (leftOp n M (r - r1) (finDrop r1 xs) v +
                if r - r1 = 0 then rightOp n M 0 v (finTake 0 ys) else 0) +
              if r1 = 0 then
                rightOp n M 0 (leftOp n M (r - r1) (finDrop r1 xs) v +
                  if r - r1 = 0 then rightOp n M 0 v (finTake 0 ys) else 0) (finDrop 0 ys)
              else 0) =
            leftOp n M r1 (fun i => -finTake r1 xs i) (leftOp n M (r - r1) (finDrop r1 xs) v) +
            (if r1 = r then leftOp n M r (fun i => -xs i) (rightOp n M 0 v ys) else 0) +
            (if r1 = 0 then rightOp n M 0 (leftOp n M r xs v) ys else 0) := by
          intro r1 hr1
          rw [Finset.mem_range] at hr1
          rw [hft0, hfd0]
          by_cases hrr : r1 = r
          · rw [hrr]
            have htake : finTake r xs = xs := funext fun i => by simp [finTake, i.isLt]
            simp [hr0, htake, leftOp_add]
          · by_cases hr10 : r1 = 0
            · rw [hr10]
              have hdrop : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
              simp [hr0, Ne.symm hr0, hdrop]
            · have hsub : r - r1 ≠ 0 := by omega
              simp [hrr, hr10, hsub]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have h1 : (∑ r1 ∈ Finset.range (r + 1),
            if r1 = r then leftOp n M r (fun i => -xs i) (rightOp n M 0 v ys) else 0) =
            leftOp n M r (fun i => -xs i) (rightOp n M 0 v ys) := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self r))
        have h2 : (∑ r1 ∈ Finset.range (r + 1),
            if r1 = 0 then rightOp n M 0 (leftOp n M r xs v) ys else 0) =
            rightOp n M 0 (leftOp n M r xs v) ys := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos r))
        have hC := leftOp_rightOp_anticomm n M r 0 xs v ys
        have hL := leftOp_axiom hn hM r xs v
        have hinner : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
            (leftOp n M (r - j + 1)
              (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v +
              if r - j + 1 = 0 then rightOp n M 0 v ys else 0)) =
            ∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
              leftOp n M (r - j + 1)
                (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp
        rw [h1, h2, hinner]
        calc
          ((∑ r1 ∈ Finset.range (r + 1),
              leftOp n M r1 (fun i => -finTake r1 xs i) (leftOp n M (r - r1) (finDrop r1 xs) v)) +
            leftOp n M r (fun i => -xs i) (rightOp n M 0 v ys) +
            rightOp n M 0 (leftOp n M r xs v) ys) +
          (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
            leftOp n M (r - j + 1)
              (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v)
              = ((∑ r1 ∈ Finset.range (r + 1),
                  leftOp n M r1 (fun i => -finTake r1 xs i)
                    (leftOp n M (r - r1) (finDrop r1 xs) v)) +
                (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
                  leftOp n M (r - j + 1)
                    (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v)) +
                (leftOp n M r (fun i => -xs i) (rightOp n M 0 v ys) +
                  rightOp n M 0 (leftOp n M r xs v) ys) := by abel
          _ = 0 := by rw [hL, hC, add_zero]
      · -- `r > 0, s > 0`: only `(r1 = r, s1 = s)` and `(r1 = 0, s1 = 0)` survive!
        have hin1 : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
            ((if s = 0 then
                leftOp n M (r - j + 1)
                  (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v
              else 0) +
             (if r - j + 1 = 0 then rightOp n M s v ys else 0))) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hs0]
        have hin2 : (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
            ((if s - j + 1 = 0 then leftOp n M r (fun t => -xs t) (-(barParity M v)) else 0) +
             (if r = 0 then rightOp n M (s - j + 1) (-(barParity M v))
                (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) else 0))) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hr0]
        rw [hin1, hin2, add_zero, add_zero]
        have hstep : ∀ r1 ∈ Finset.range (r + 1),
            (∑ s1 ∈ Finset.range (s + 1),
              ((if s - s1 = 0 then
                  leftOp n M r1 (fun i => -finTake r1 xs i)
                    ((if s1 = 0 then leftOp n M (r - r1) (finDrop r1 xs) v else 0) +
                     (if r - r1 = 0 then rightOp n M s1 v (finTake s1 ys) else 0))
                else 0) +
               (if r1 = 0 then
                  rightOp n M (s - s1)
                    ((if s1 = 0 then leftOp n M (r - r1) (finDrop r1 xs) v else 0) +
                     (if r - r1 = 0 then rightOp n M s1 v (finTake s1 ys) else 0))
                    (finDrop s1 ys)
                else 0))) =
            (if r1 = r then leftOp n M r (fun i => -xs i) (rightOp n M s v ys) else 0) +
            (if r1 = 0 then rightOp n M s (leftOp n M r xs v) ys else 0) := by
          intro r1 hr1
          rw [Finset.mem_range] at hr1
          by_cases hrr : r1 = r
          · rw [hrr, if_pos rfl, if_neg hr0, add_zero, Finset.sum_eq_single s]
            · have htx : finTake r xs = xs := funext fun i => by simp [finTake, i.isLt]
              have hty : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
              simp [hr0, hs0, htx, hty]
            · intro s1 hs1 hne
              rw [Finset.mem_range] at hs1
              simp [hr0, show s - s1 ≠ 0 by omega]
            · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self s))
          · by_cases hr10 : r1 = 0
            · rw [hr10, if_neg (Ne.symm hr0), if_pos rfl, zero_add, Finset.sum_eq_single 0]
              · have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
                have hdy : finDrop 0 ys = ys := funext fun i => by simp [finDrop]
                simp [hr0, hs0, hdx, hdy]
              · intro s1 hs1 hne
                rw [Finset.mem_range] at hs1
                simp [hr0, hne,
                  show rightOp n M (s - s1) 0 (finDrop s1 ys) = 0 from by unfold rightOp; simp,
                  show leftOp n M 0 (fun i => -finTake 0 xs i) 0 = 0 from by unfold leftOp; simp]
              · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos s))
            · rw [if_neg hrr, if_neg hr10, add_zero]
              refine Finset.sum_eq_zero fun s1 hs1 => ?_
              rw [Finset.mem_range] at hs1
              have hsub : r - r1 ≠ 0 := by omega
              by_cases hss : s - s1 = 0
              · have hs10 : s1 ≠ 0 := by omega
                simp [hr10, hsub, hss, hs10, leftOp]
              · simp [hr10, hss]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
        have h1 : (∑ r1 ∈ Finset.range (r + 1),
            if r1 = r then leftOp n M r (fun i => -xs i) (rightOp n M s v ys) else 0) =
            leftOp n M r (fun i => -xs i) (rightOp n M s v ys) := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self r))
        have h2 : (∑ r1 ∈ Finset.range (r + 1),
            if r1 = 0 then rightOp n M s (leftOp n M r xs v) ys else 0) =
            rightOp n M s (leftOp n M r xs v) ys := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.succ_pos r))
        rw [h1, h2]
        exact leftOp_rightOp_anticomm n M r s xs v ys

/-- `truncBar n hn 0` realizes the free `A_∞`-bimodule `A ⊗_ℂ A`. -/
lemma isFreeBimodule_truncBar_zero (n : ℕ) (hn : 1 < n) :
    IsFreeBimodule (stdAn n hn) (truncBar n hn 0 (Nat.zero_le _)) := by
  let e0 : Mat2 ≃ₗ[ℂ] BarCar 0 :=
    { toFun := fun v _ => v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => v 0
      left_inv := fun _ => rfl
      right_inv := fun v => by ext k a b; have hk : k = 0 := Fin.ext (by omega); subst hk; rfl }
  refine ⟨tensorEquivMat2.trans e0, ?_, ?_⟩
  · intro x y
    ext k a b
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    simp [barParity, e0]
  · intro r s xs x y ys
    ext k a b
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    simp only [truncBarMu_apply, bar_add_apply]
    have hL : (if s = 0 then leftOp n 0 r xs (e0 (tensorEquivMat2 (x ⊗ₜ[ℂ] y))) else 0) 0 a b =
        (if s = 0 then coord2 (stdM n (r + 1) (finSnoc xs x)) a * coord2 y b else 0) := by
      by_cases hs : s = 0
      · subst hs
        simp only [↓reduceIte, leftOp, bar_add_apply]
        have h0 :
            (if r = 0 then shiftL2 0 (e0 (tensorEquivMat2 (x ⊗ₜ[ℂ] y))) else 0) 0 a b = 0 := by
          by_cases hr0 : r = 0
          · subst hr0; simp only [↓reduceIte, shiftL2_apply]; rw [dif_neg (by omega)]
          · simp only [hr0, ↓reduceIte, bar_zero_apply]
        rw [h0, zero_add]
        by_cases hr1 : r = 1
        · subst hr1
          rw [stdM_eq_two (by omega)]
          have hsn0 : finSnoc xs x ⟨0, by omega⟩ = xs 0 := by simp [finSnoc]
          have hsn1 : finSnoc xs x ⟨1, by omega⟩ = x := by simp [finSnoc]
          rw [hsn0, hsn1]
          have hbad : ¬((0 : Fin 1).val + (2 * n - 1 - 1) ≤ 0 ∧ a = 0) := by omega
          simp only [↓reduceDIte, show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
            and_self, ↓reduceIte, bar_add_apply, bar_smul_apply, mulLE_apply, shiftL2n_apply,
            hbad, mul_zero, add_zero, e0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            tensorEquivMat2_tmul]
          fin_cases a <;> fin_cases b <;> simp [coord2, mul2] <;> ring
        · by_cases hr2n : r = 2 * n - 1
          · subst hr2n
            rw [stdM_eq_two_mul hn (by omega)]
            have hsn : prod2 (finSnoc xs x) = prod2 xs * x.2 := by
              unfold prod2
              let last : Fin (2 * n - 1 + 1) := ⟨2 * n - 1, by omega⟩
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
              have hl : (finSnoc xs x last).2 = x.2 := by simp [finSnoc, last]
              rw [hl, mul_comm]
              congr 1
              refine Finset.prod_bij (fun (j : Fin (2 * n - 1 + 1)) hj => ⟨j.val, by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
                  last] at hj
                omega⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro j₁ _ j₂ _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext this
              · intro i _
                refine ⟨⟨i.val, by omega⟩, ?_, by ext; rfl⟩
                simp [last, Fin.ext_iff, show i.val ≠ 2 * n - 1 by omega]
              · intro j hj
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
                  last] at hj
                simp [finSnoc, show j.val < 2 * n - 1 by omega]
            rw [hsn]
            simp only [show 2 * n - 1 ≠ 1 by omega, ↓reduceDIte, bar_zero_apply, zero_add,
              show 1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 by omega, and_self, ↓reduceIte,
              bar_smul_apply, shiftL2n_apply, Nat.sub_self, e0, LinearEquiv.coe_mk,
              LinearMap.coe_mk, AddHom.coe_mk, tensorEquivMat2_tmul]
            rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
            · simp [coord2]; ring
            · simp [coord2]
          · have hne2 : r + 1 ≠ 2 := by omega
            have hne2n : r + 1 ≠ 2 * n := by omega
            rw [stdM_apply_ne hne2 hne2n]
            simp only [hr1, ↓reduceDIte, bar_zero_apply, zero_add]
            by_cases hr : 1 ≤ r ∧ r ≤ 2 * n - 1
            · simp only [hr, and_self, ↓reduceIte, bar_smul_apply, shiftL2n_apply]
              rw [dif_neg (by simp; omega)]
              simp [coord2]
            · simp [hr, coord2]
      · simp [hs]
    have hR : (if r = 0 then rightOp n 0 s (e0 (tensorEquivMat2 (x ⊗ₜ[ℂ] y))) ys else 0) 0 a b =
        (if r = 0 then coord2 x a * coord2 (stdM n (s + 1) (finCons y ys)) b else 0) := by
      by_cases hr : r = 0
      · subst hr
        simp only [↓reduceIte, rightOp, bar_add_apply]
        have h0 :
            (if s = 0 then shiftR2 0 (e0 (tensorEquivMat2 (x ⊗ₜ[ℂ] y))) else 0) 0 a b = 0 := by
          by_cases hs0 : s = 0
          · subst hs0; simp only [↓reduceIte, shiftR2_apply]; rw [dif_neg (by omega)]
          · simp only [hs0, ↓reduceIte, bar_zero_apply]
        rw [h0, zero_add]
        by_cases hs1 : s = 1
        · subst hs1
          rw [stdM_eq_two (by omega)]
          have hc0 : finCons y ys ⟨0, by omega⟩ = y := by simp [finCons]
          have hc1 : finCons y ys ⟨1, by omega⟩ = ys 0 := by simp [finCons]
          rw [hc0, hc1]
          simp only [↓reduceDIte, show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
            and_self, ↓reduceIte, bar_add_apply, bar_smul_apply, mulR1_apply, mulRE_apply,
            shiftR2n_apply, Fin.val_zero, pow_zero, one_mul,
            e0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tensorEquivMat2_tmul]
          rw [dif_neg (by simp; omega)]
          fin_cases a <;> fin_cases b <;> simp [coord2, mul2] <;> ring
        · by_cases hs2n : s = 2 * n - 1
          · subst hs2n
            rw [stdM_eq_two_mul hn (by omega)]
            have hcn : prod2 (finCons y ys) = y.2 * prod2 ys := by
              unfold prod2
              let first : Fin (2 * n - 1 + 1) := ⟨0, by omega⟩
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ first)]
              have hf : (finCons y ys first).2 = y.2 := by simp [finCons, first]
              rw [hf]
              congr 1
              refine Finset.prod_bij (fun (j : Fin (2 * n - 1 + 1)) hj => ⟨j.val - 1, by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
                  first] at hj
                omega⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro j₁ hj₁ j₂ hj₂ h
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
                  first] at hj₁ hj₂
                have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
              · intro i _
                refine ⟨⟨i.val + 1, by omega⟩, ?_, Fin.ext (Nat.add_sub_cancel i.val 1)⟩
                simp [first, Fin.ext_iff]
              · intro j hj
                simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff,
                  first] at hj
                have hj0 : j ≠ 0 := fun h => hj (congrArg Fin.val h)
                simp [finCons, hj0, show j.val - 1 < 2 * n - 1 by omega]
            rw [hcn]
            simp only [show 2 * n - 1 ≠ 1 by omega, ↓reduceDIte, bar_zero_apply, zero_add,
              show 1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 by omega, and_self, ↓reduceIte,
              bar_smul_apply, shiftR2n_apply, Nat.sub_self, Fin.val_zero, pow_zero, one_mul,
              e0, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, tensorEquivMat2_tmul]
            rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
            · simp [coord2]; ring
            · simp [coord2]
          · have hne2 : s + 1 ≠ 2 := by omega
            have hne2n : s + 1 ≠ 2 * n := by omega
            rw [stdM_apply_ne hne2 hne2n]
            simp only [hs1, ↓reduceDIte, bar_zero_apply, zero_add]
            by_cases hs : 1 ≤ s ∧ s ≤ 2 * n - 1
            · simp only [hs, and_self, ↓reduceIte, bar_smul_apply, shiftR2n_apply]
              rw [dif_neg (by simp; omega)]
              simp [coord2]
            · simp [hs, coord2]
      · simp [hr]
    simp only [LinearEquiv.trans_apply] at hL hR ⊢
    rw [hL, hR]
    change _ =
      ((if s = 0 then e0 (tensorEquivMat2 (stdM n (r + 1) (finSnoc xs x) ⊗ₜ[ℂ] y)) else 0) +
      (if r = 0 then e0 (tensorEquivMat2 (x ⊗ₜ[ℂ] stdM n (s + 1) (finCons y ys))) else 0)) 0 a b
    by_cases hs : s = 0 <;> by_cases hr : r = 0 <;> simp [hs, hr, e0, bar_add_apply]

/-- The `d`-fold shift of the free bimodule on `Mat2`: `parity = (-1)^d`, left `+1`,
right `(-1)^d`. -/
def shiftedFreeMu (n d r s : ℕ) :
    MultilinearMap ℂ (fun _ : Fin r => ℂ × ℂ)
      (Mat2 →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => ℂ × ℂ) Mat2) :=
  let mulLE0 : Mat2 →ₗ[ℂ] Mat2 :=
    { toFun := fun v a b => if a = 1 then v 0 b else 0
      map_add' := fun _ _ => by ext a b; by_cases h : a = 1 <;> simp [h]
      map_smul' := fun _ _ => by ext a b; by_cases h : a = 1 <;> simp [h] }
  let shiftL2n0 : Mat2 →ₗ[ℂ] Mat2 :=
    { toFun := fun v a b => if a = 0 then v 1 b else 0
      map_add' := fun _ _ => by ext a b; by_cases h : a = 0 <;> simp [h]
      map_smul' := fun _ _ => by ext a b; by_cases h : a = 0 <;> simp [h] }
  let mulR10 : Mat2 →ₗ[ℂ] Mat2 := (-1 : ℂ) ^ d • LinearMap.id
  let mulRE0 : Mat2 →ₗ[ℂ] Mat2 :=
    { toFun := fun v a b => if b = 1 then (-1 : ℂ) ^ d * v a 0 else 0
      map_add' := fun _ _ => by ext a b; by_cases h : b = 1 <;> simp [h, mul_add]
      map_smul' := fun _ _ => by
        ext a b; by_cases h : b = 1
        · simp [h]; ring
        · simp [h] }
  let shiftR2n0 : Mat2 →ₗ[ℂ] Mat2 :=
    { toFun := fun v a b => if b = 0 then (-1 : ℂ) ^ d * v a 1 else 0
      map_add' := fun _ _ => by ext a b; by_cases h : b = 0 <;> simp [h, mul_add]
      map_smul' := fun _ _ => by
        ext a b; by_cases h : b = 0
        · simp [h]; ring
        · simp [h] }
  (if s = 0 then
    mkLeft1Map r s LinearMap.id mulLE0 +
    (if r = 2 * n - 1 then mkProdMap r s shiftL2n0 else 0)
   else 0) +
  (if r = 0 then
    mkRight1Map r s mulR10 mulRE0 +
    (if s = 2 * n - 1 then mkProdMap r s shiftR2n0 else 0)
   else 0)

/-- The `d`-fold shifted free `A_∞`-bimodule `(A ⊗_ℂ A)[d]` over `stdAn n hn`. -/
abbrev shiftedFree (n : ℕ) (hn : 1 < n) (d : ℕ) : AInfBimodule (stdAn n hn) where
  Carrier := Mat2
  parity := (-1 : ℂ) ^ d • LinearMap.id
  parity_inv v := by
    ext a b
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, show d + d = 2 * d by omega, pow_mul]; norm_num
  mu := shiftedFreeMu n d
  mu_parity r s xs v ys := by
    ext a b
    simp only [shiftedFreeMu, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul, add_apply, LinearMap.add_apply, Pi.add_apply]
    by_cases hs : s = 0 <;> by_cases hr : r = 0
    · subst hs; subst hr
      simp [show (0 : ℕ) ≠ 2 * n - 1 by omega, mkLeft1Map_apply, mkRight1Map_apply]
    · subst hs
      by_cases hr1 : r = 1
      · subst hr1
        simp only [↓reduceIte, hr, Pi.add_apply, zero_apply,
          LinearMap.zero_apply, Pi.zero_apply, mkLeft1Map_apply, and_self, ↓reduceDIte,
          show (1 : ℕ) ≠ 2 * n - 1 by omega, add_zero, LinearMap.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, show 1 + 0 + 1 = 2 by omega]
        by_cases ha : a = 1 <;> simp [ha] <;> ring
      · by_cases hr2n : r = 2 * n - 1
        · subst hr2n
          have hev : (-1 : ℂ) ^ (2 * n - 1 + 0 + 1) = 1 := by
            rw [pow_neg_one_parity _ 0 (by omega)]; norm_num
          simp only [↓reduceIte, hr, hr1, add_apply, LinearMap.add_apply,
            Pi.add_apply, zero_apply, LinearMap.zero_apply, Pi.zero_apply, mkLeft1Map_apply,
            mkProdMap_apply, add_zero, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.smul_apply, smul_eq_mul, hev, one_mul]
          by_cases ha : a = 0
          · simp [ha]; ring
          · simp [ha]
        · simp [hr, hr1, hr2n, mkLeft1Map_apply]
    · subst hr
      by_cases hs1 : s = 1
      · subst hs1
        simp only [↓reduceIte, hs, Pi.add_apply, zero_apply,
          LinearMap.zero_apply, Pi.zero_apply, mkRight1Map_apply, and_self, ↓reduceDIte,
          show (1 : ℕ) ≠ 2 * n - 1 by omega, zero_add, add_zero, LinearMap.smul_apply,
          LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          show 0 + 1 + 1 = 2 by omega]
        by_cases hb : b = 1 <;> simp [hb] <;> ring
      · by_cases hs2n : s = 2 * n - 1
        · subst hs2n
          have hev : (-1 : ℂ) ^ (2 * n - 1 + 1) = 1 := by
            rw [pow_neg_one_parity _ 0 (by omega)]; norm_num
          simp only [↓reduceIte, hs, hs1, and_false, ↓reduceDIte, add_apply, LinearMap.add_apply,
            Pi.add_apply, zero_apply, LinearMap.zero_apply, Pi.zero_apply, mkRight1Map_apply,
            mkProdMap_apply, zero_add, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.smul_apply, smul_eq_mul, hev, one_mul]
          by_cases hb : b = 0
          · simp [hb]; ring
          · simp [hb]
        · simp [hs, hs1, hs2n, mkRight1Map_apply]
    · simp [hs, hr]
  bimod_axiom r s xs v ys := by
    -- Inherit directly from `(truncBar n hn 0).bimod_axiom` via `(-1)^d` scaling on the right!
    -- Specifically, `shiftedFree n hn d` equals `truncBar n hn 0` for `d` even, and
    -- `(truncBar n hn 0)[1]` for `d` odd!
    let e0 : BarCar 0 ≃ₗ[ℂ] Mat2 :=
      { toFun := fun w => w 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w _ => w
        left_inv := fun w => by ext k a b; have hk : k = 0 := Fin.ext (by omega); subst hk; rfl
        right_inv := fun _ => rfl }
    have he0 : ∀ (w : BarCar 0), e0 w = w 0 := fun _ => rfl
    have he0s : ∀ (w : Mat2) (k : Fin 1), e0.symm w k = w := fun _ _ => rfl
    have hmu_eq : ∀ (r' s' : ℕ) (xs' : Fin r' → ℂ × ℂ) (w : Mat2) (ys' : Fin s' → ℂ × ℂ),
        shiftedFreeMu n d r' s' xs' w ys' =
        (-1 : ℂ) ^ d • e0 (truncBarMu n 0 r' s'
          (fun i => (-1 : ℂ) ^ d • xs' i) (e0.symm w) ys') := by
      intro r' s' xs' w ys'
      ext a b
      have hprod_smul : ∀ (k : ℕ) (z : Fin k → ℂ × ℂ),
          prod2 (fun i => (-1 : ℂ) ^ d • z i) = ((-1 : ℂ) ^ d) ^ k * prod2 z := by
        intro k z; unfold prod2
        calc
          ∏ i : Fin k, (((-1 : ℂ) ^ d • z i).2)
              = ∏ i : Fin k, ((-1 : ℂ) ^ d * (z i).2) := by congr 1
          _ = (∏ _i : Fin k, (-1 : ℂ) ^ d) * ∏ i : Fin k, (z i).2 := Finset.prod_mul_distrib
          _ = ((-1 : ℂ) ^ d) ^ k * ∏ i : Fin k, (z i).2 := by simp
      have hsq : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
        rw [← pow_add, show d + d = 2 * d by omega, pow_mul]; norm_num
      simp only [shiftedFreeMu, truncBarMu_apply, he0, add_apply, LinearMap.add_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hs' : s' = 0 <;> by_cases hr' : r' = 0
      · subst hs'; subst hr'
        simp only [↓reduceIte, show (0 : ℕ) ≠ 2 * n - 1 by omega, add_apply, LinearMap.add_apply,
          Pi.add_apply, zero_apply, LinearMap.zero_apply, mat2_zero_apply, mkLeft1Map_apply,
          mkRight1Map_apply, leftOp, rightOp, bar_add_apply, bar_zero_apply,
          shiftL2_apply, shiftR2_apply, show (0 : ℕ) ≠ 1 by omega, ↓reduceDIte,
          show ¬(1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ 2 * n - 1) by omega, false_and, and_false]
        rw [dif_neg (by simp), dif_neg (by simp)]; ring
      · subst hs'
        simp only [↓reduceIte, hr', add_apply, LinearMap.add_apply, Pi.add_apply, zero_apply,
          LinearMap.zero_apply, mat2_zero_apply, bar_zero_apply, add_zero, leftOp, bar_add_apply]
        by_cases hr1 : r' = 1
        · subst hr1
          have hz0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
          simp only [↓reduceIte, ↓reduceDIte, mkLeft1Map_apply, and_self, hz0,
            show (1 : ℕ) ≠ 2 * n - 1 by omega, show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
            bar_add_apply, bar_smul_apply, mulLE_apply, shiftL2n_apply, he0s,
            zero_apply, LinearMap.zero_apply, mat2_zero_apply, zero_add, add_zero,
            LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
          rw [dif_neg (by simp; omega)]
          linear_combination -((xs' 0).1 * w a b + (xs' 0).2 * (if a = 1 then w 0 b else 0)) * hsq
        · by_cases hr2n : r' = 2 * n - 1
          · subst hr2n
            have hodd : ((-1 : ℂ) ^ d) ^ (2 * n - 1) = (-1 : ℂ) ^ d := by
              rw [← pow_mul]
              exact pow_neg_one_parity (d * (2 * n - 1)) d (by
                have : d * (2 * n - 1) + d = 2 * (d * n) := by
                  have h1 : 2 * n - 1 + 1 = 2 * n := by omega
                  calc d * (2 * n - 1) + d = d * (2 * n - 1 + 1) := by ring
                    _ = d * (2 * n) := by rw [h1]
                    _ = 2 * (d * n) := by ring
                omega)
            simp only [hr1, ↓reduceIte, ↓reduceDIte, mkLeft1Map_apply, false_and,
              show 1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 by omega, and_self,
              bar_zero_apply, bar_smul_apply, shiftL2n_apply, he0s, Nat.sub_self,
              mkProdMap_apply, prod2_zero, mul_one, hprod_smul, hodd, mat2_zero_apply,
              LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, zero_add]
            by_cases ha : a = 0
            · simp only [ha, ↓reduceIte, Fin.val_zero, le_refl, and_self, ↓reduceDIte]
              linear_combination -(prod2 xs' * w 1 b) * hsq
            · simp [ha]
          · simp only [hr1, hr2n, ↓reduceIte, ↓reduceDIte, mkLeft1Map_apply, false_and,
              zero_apply, LinearMap.zero_apply, mat2_zero_apply, bar_zero_apply, zero_add, add_zero]
            by_cases h : 1 ≤ r' ∧ r' ≤ 2 * n - 1
            · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftL2n_apply]
              rw [dif_neg (by simp; omega)]; ring
            · simp only [h, ↓reduceIte, bar_zero_apply, mul_zero]
      · subst hr'
        simp only [↓reduceIte, hs', add_apply, LinearMap.add_apply, Pi.add_apply, zero_apply,
          LinearMap.zero_apply, mat2_zero_apply, bar_zero_apply, zero_add, rightOp, bar_add_apply]
        by_cases hs1 : s' = 1
        · subst hs1
          simp only [↓reduceIte, ↓reduceDIte, mkRight1Map_apply, and_self,
            show (1 : ℕ) ≠ 2 * n - 1 by omega, show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
            bar_add_apply, bar_smul_apply, mulR1_apply, mulRE_apply,
            shiftR2n_apply, he0s, zero_apply, LinearMap.zero_apply, mat2_zero_apply,
            zero_add, add_zero, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_zero, pow_zero,
            one_mul]
          rw [dif_neg (by simp; omega)]
          by_cases hb : b = 1 <;> simp [hb] <;> ring
        · by_cases hs2n : s' = 2 * n - 1
          · subst hs2n
            simp only [hs1, ↓reduceIte, ↓reduceDIte, mkRight1Map_apply, and_false,
              show 1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 by omega, and_self,
              bar_zero_apply, bar_smul_apply, shiftR2n_apply, he0s, Nat.sub_self,
              mkProdMap_apply, prod2_zero, one_mul, Fin.val_zero, pow_zero, mat2_zero_apply,
              LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, zero_add]
            by_cases hb : b = 0
            · simp [hb]; ring
            · simp [hb]
          · simp only [hs1, hs2n, ↓reduceIte, ↓reduceDIte, mkRight1Map_apply, and_false,
              zero_apply, LinearMap.zero_apply, mat2_zero_apply, bar_zero_apply, zero_add, add_zero]
            by_cases h : 1 ≤ s' ∧ s' ≤ 2 * n - 1
            · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftR2n_apply]
              rw [dif_neg (by simp; omega)]; ring
            · simp only [h, ↓reduceIte, bar_zero_apply, mul_zero]
      · simp only [hs', hr', ↓reduceIte, zero_apply, LinearMap.zero_apply, mat2_zero_apply,
          bar_zero_apply, add_zero, mul_zero]
    have htb := (truncBar n hn 0 (Nat.zero_le _)).bimod_axiom r s
      (fun i => (-1 : ℂ) ^ d • xs i) (e0.symm v) ys
    have hrp : ∀ u : ℂ × ℂ, (stdAn n hn).rparity u = -u := fun _ => rfl
    have hrpfun : ⇑(stdAn n hn).rparity = fun u : ℂ × ℂ => -u := rfl
    have hsq : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
      rw [← pow_add, show d + d = 2 * d by omega, pow_mul]; norm_num
    have htr : e0 (0 : BarCar 0) = 0 := map_zero e0
    rw [← htr, ← htb, map_add, map_add, map_sum, map_sum, map_sum]
    simp only [map_sum, hmu_eq, hrp, hrpfun]
    have h1 : ∀ r1 ∈ Finset.range (r + 1), ∀ s1 ∈ Finset.range (s + 1),
        (-1 : ℂ) ^ d • e0 (truncBarMu n 0 r1 (s - s1)
          (fun i => (-1 : ℂ) ^ d • (-finTake r1 xs i))
          (e0.symm ((-1 : ℂ) ^ d • e0 (truncBarMu n 0 (r - r1) s1
            (fun i => (-1 : ℂ) ^ d • finDrop r1 xs i) (e0.symm v) (finTake s1 ys))))
          (finDrop s1 ys)) =
        e0 (truncBarMu n 0 r1 (s - s1)
          (fun i => -finTake r1 (fun t => (-1 : ℂ) ^ d • xs t) i)
          (truncBarMu n 0 (r - r1) s1
            (finDrop r1 (fun t => (-1 : ℂ) ^ d • xs t)) (e0.symm v) (finTake s1 ys))
          (finDrop s1 ys)) := by
      intro r1 _ s1 _
      have hft : (fun i => (-1 : ℂ) ^ d • (-finTake r1 xs i)) =
          fun i => -finTake r1 (fun t => (-1 : ℂ) ^ d • xs t) i := by
        funext i; simp only [finTake]; split_ifs <;> simp
      have hfd : (fun i => (-1 : ℂ) ^ d • finDrop r1 xs i) =
          finDrop r1 (fun t => (-1 : ℂ) ^ d • xs t) := by
        funext i; simp only [finDrop]; split_ifs <;> simp
      rw [map_smul, e0.symm_apply_apply, map_smul, smul_apply, map_smul, smul_smul,
          hsq, one_smul, hft, hfd]
    have h2 : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Icc 1 (r - i),
        (-1 : ℂ) ^ d • e0 (truncBarMu n 0 (r - j + 1) s
          (fun t => (-1 : ℂ) ^ d •
            finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs t)
          (e0.symm v) ys) =
        e0 (truncBarMu n 0 (r - j + 1) s
          (finInsert i j (fun u => -u)
            (stdM n j (finSlice i j (fun t => (-1 : ℂ) ^ d • xs t)))
            (fun t => (-1 : ℂ) ^ d • xs t))
          (e0.symm v) ys) := by
      intro i hi j hj
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      by_cases hje : j = 2 ∨ j = 2 * n
      · have hsm : stdM n j (finSlice i j (fun t => (-1 : ℂ) ^ d • xs t)) =
            stdM n j (finSlice i j xs) := by
          have heq : finSlice i j (fun t => (-1 : ℂ) ^ d • xs t) =
              fun t => (-1 : ℂ) ^ d • finSlice i j xs t := by
            funext t; simp only [finSlice]; split_ifs <;> simp
          rw [heq]
          rcases hje with rfl | rfl
          · rw [stdM_two, stdM_two]
            ext
            · simp only [mul2, Prod.smul_fst, smul_eq_mul]
              linear_combination ((finSlice i 2 xs 0).1 * (finSlice i 2 xs 1).1) * hsq
            · simp only [mul2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              linear_combination ((finSlice i 2 xs 0).1 * (finSlice i 2 xs 1).2 +
                (finSlice i 2 xs 0).2 * (finSlice i 2 xs 1).1) * hsq
          · rw [stdM_two_mul hn, stdM_two_mul hn]
            ext
            · unfold prod2
              calc
                ∏ t : Fin (2 * n), (((-1 : ℂ) ^ d • finSlice i (2 * n) xs t).2)
                    = ∏ t : Fin (2 * n), ((-1 : ℂ) ^ d * (finSlice i (2 * n) xs t).2) := by rfl
                _ = ((-1 : ℂ) ^ d) ^ (2 * n) * ∏ t : Fin (2 * n), (finSlice i (2 * n) xs t).2 := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                      Fintype.card_fin]
                _ = ∏ t : Fin (2 * n), (finSlice i (2 * n) xs t).2 := by
                    rw [← pow_mul, show d * (2 * n) = 2 * (d * n) by ring, pow_mul]; norm_num
            · rfl
        rw [hsm]
        have hins : (fun t => (-1 : ℂ) ^ d •
            finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs t) =
            Function.update
              (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs))
                (fun t => (-1 : ℂ) ^ d • xs t))
              ⟨i, by omega⟩
              ((-1 : ℂ) ^ d • (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs))
                (fun t => (-1 : ℂ) ^ d • xs t) ⟨i, by omega⟩)) := by
          funext t
          by_cases hti : t = ⟨i, by omega⟩
          · subst hti; simp [finInsert]
          · rw [Function.update_of_ne hti]
            have hne : t.val ≠ i := fun h => hti (Fin.ext h)
            simp only [finInsert, hne, ↓reduceIte]
            split_ifs <;> simp
        rw [hins, (truncBarMu n 0 (r - j + 1) s).map_update_smul,
            Function.update_eq_self, LinearMap.smul_apply, smul_apply,
            map_smul, smul_smul, hsq, one_smul]
      · have hj2 : j ≠ 2 := fun h => hje (Or.inl h)
        have hj2n : j ≠ 2 * n := fun h => hje (Or.inr h)
        rw [stdM_apply_ne hj2 hj2n, stdM_apply_ne hj2 hj2n]
        have hz1_0 : (fun t => (-1 : ℂ) ^ d •
            finInsert i j (fun u => -u) (0 : ℂ × ℂ) xs t) ⟨i, by omega⟩ = 0 := by simp [finInsert]
        have hz2_0 : finInsert i j (fun u => -u) (0 : ℂ × ℂ)
            (fun t => (-1 : ℂ) ^ d • xs t) ⟨i, by omega⟩ = 0 := by simp [finInsert]
        have hz1 := (truncBarMu n 0 (r - j + 1) s).map_coord_zero
          (m := fun t => (-1 : ℂ) ^ d • finInsert i j (fun u => -u) (0 : ℂ × ℂ) xs t)
          ⟨i, by omega⟩ hz1_0
        have hz2 := (truncBarMu n 0 (r - j + 1) s).map_coord_zero
          (m := finInsert i j (fun u => -u) (0 : ℂ × ℂ) (fun t => (-1 : ℂ) ^ d • xs t))
          ⟨i, by omega⟩ hz2_0
        rw [hz1, hz2]; simp
    have h3 : ∀ i ∈ Finset.range s, ∀ j ∈ Finset.Icc 1 (s - i),
        (-1 : ℂ) ^ d • e0 (truncBarMu n 0 r (s - j + 1)
          (fun t => (-1 : ℂ) ^ d • (-xs t))
          (e0.symm (-((-1 : ℂ) ^ d • v)))
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)) =
        e0 (truncBarMu n 0 r (s - j + 1)
          (fun t => -((-1 : ℂ) ^ d • xs t))
          (-(barParity 0 (e0.symm v)))
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)) := by
      intro i _ j _
      have hbp0 : barParity 0 (e0.symm v) = e0.symm v := by
        ext k a b; have hk : k = 0 := Fin.ext (by omega); subst hk; simp [barParity]
      have hxs : (fun t => (-1 : ℂ) ^ d • (-xs t)) = fun t => -((-1 : ℂ) ^ d • xs t) := by
        funext t; simp
      rw [hbp0, map_neg, map_smul, map_neg, map_smul, neg_apply, smul_apply,
          map_neg, map_smul, smul_neg, smul_smul, hsq, one_smul, hxs,
          map_neg, neg_apply, map_neg]
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [Finset.sum_congr rfl fun r1 hr1 => Finset.sum_congr rfl fun s1 hs1 => h1 r1 hr1 s1 hs1,
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h2 i hi j hj,
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h3 i hi j hj]

lemma isPerfect_shiftedFree (n : ℕ) (hn : 1 < n) (d : ℕ) :
    IsPerfect (stdAn n hn) (shiftedFree n hn d) := by
  induction d with
  | zero =>
    let e0 : Mat2 ≃ₗ[ℂ] BarCar 0 :=
      { toFun := fun v _ => v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => v 0
        left_inv := fun _ => rfl
        right_inv := fun v => by ext k a b; have hk : k = 0 := Fin.ext (by omega); subst hk; rfl }
    refine isPerfect_of_strictIsoBimod e0 ?_ ?_ (IsPerfect.free (isFreeBimodule_truncBar_zero n hn))
    · intro v; ext k a b; have hk : k = 0 := Fin.ext (by omega); subst hk; simp [barParity, e0]
    · intro r s xs v ys
      ext k a b
      have hk : k = 0 := Fin.ext (by omega); subst hk
      have he0 : ∀ (w : Mat2) (j : Fin 1), e0 w j = w := fun _ _ => rfl
      change truncBarMu n 0 r s xs (e0 v) ys 0 a b = shiftedFreeMu n 0 r s xs v ys a b
      simp only [shiftedFreeMu, truncBarMu_apply, add_apply, LinearMap.add_apply,
        Pi.add_apply, bar_add_apply]
      by_cases hs : s = 0 <;> by_cases hr : r = 0
      · subst hs; subst hr
        simp only [↓reduceIte, show (0 : ℕ) ≠ 2 * n - 1 by omega, add_apply, LinearMap.add_apply,
          Pi.add_apply, zero_apply, LinearMap.zero_apply, mat2_zero_apply, mkLeft1Map_apply,
          mkRight1Map_apply, leftOp, rightOp, bar_add_apply, bar_zero_apply,
          shiftL2_apply, shiftR2_apply, show (0 : ℕ) ≠ 1 by omega, ↓reduceDIte,
          show ¬(1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ 2 * n - 1) by omega, false_and, and_false]
        rw [dif_neg (by simp), dif_neg (by simp)]; ring
      · subst hs
        simp only [↓reduceIte, hr, add_apply, LinearMap.add_apply, Pi.add_apply, zero_apply,
          LinearMap.zero_apply, mat2_zero_apply, bar_zero_apply, add_zero, leftOp, bar_add_apply]
        by_cases hr1 : r = 1
        · subst hr1
          have hz0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
          simp only [↓reduceIte, ↓reduceDIte, mkLeft1Map_apply, and_self, hz0,
            show (1 : ℕ) ≠ 2 * n - 1 by omega, show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
            bar_add_apply, bar_smul_apply, mulLE_apply, shiftL2n_apply, he0,
            zero_apply, LinearMap.zero_apply, mat2_zero_apply, zero_add,
            LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [dif_neg (by simp; omega)]; ring
        · by_cases hr2n : r = 2 * n - 1
          · subst hr2n
            simp only [hr1, ↓reduceIte, ↓reduceDIte, mkLeft1Map_apply, false_and,
              show 1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 by omega, and_self,
              bar_zero_apply, bar_smul_apply, shiftL2n_apply, he0, Nat.sub_self,
              mkProdMap_apply, prod2_zero, mul_one, LinearMap.coe_mk, AddHom.coe_mk,
              Pi.smul_apply, smul_eq_mul, mat2_zero_apply, zero_add, Fin.val_zero, zero_le]
            by_cases ha : a = 0 <;> simp [ha]
          · simp only [hr1, hr2n, ↓reduceIte, ↓reduceDIte, mkLeft1Map_apply, false_and,
              zero_apply, LinearMap.zero_apply, mat2_zero_apply, bar_zero_apply, zero_add, add_zero]
            by_cases h : 1 ≤ r ∧ r ≤ 2 * n - 1
            · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftL2n_apply]
              rw [dif_neg (by simp; omega)]; ring
            · simp only [h, ↓reduceIte, bar_zero_apply]
      · subst hr
        simp only [↓reduceIte, hs, add_apply, LinearMap.add_apply, Pi.add_apply, zero_apply,
          LinearMap.zero_apply, mat2_zero_apply, bar_zero_apply, zero_add, rightOp, bar_add_apply]
        by_cases hs1 : s = 1
        · subst hs1
          have hz0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
          simp only [↓reduceIte, ↓reduceDIte, mkRight1Map_apply, and_self, hz0,
            show (1 : ℕ) ≠ 2 * n - 1 by omega, show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
            bar_add_apply, bar_smul_apply, mulR1_apply, mulRE_apply,
            shiftR2n_apply, he0, zero_apply, LinearMap.zero_apply, mat2_zero_apply,
            zero_add, LinearMap.id_apply, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.val_zero, pow_zero,
            one_mul, one_smul]
          rw [dif_neg (by simp; omega)]; ring
        · by_cases hs2n : s = 2 * n - 1
          · subst hs2n
            simp only [hs1, ↓reduceIte, ↓reduceDIte, mkRight1Map_apply, and_false,
              show 1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 by omega, and_self,
              bar_zero_apply, bar_smul_apply, shiftR2n_apply, he0, Nat.sub_self,
              mkProdMap_apply, prod2_zero, one_mul, Fin.val_zero, pow_zero, zero_le,
              mat2_zero_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
              zero_add]
            by_cases hb : b = 0 <;> simp [hb]
          · simp only [hs1, hs2n, ↓reduceIte, ↓reduceDIte, mkRight1Map_apply, and_false,
              zero_apply, LinearMap.zero_apply, mat2_zero_apply, bar_zero_apply, zero_add]
            by_cases h : 1 ≤ s ∧ s ≤ 2 * n - 1
            · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftR2n_apply]
              rw [dif_neg (by simp; omega)]; ring
            · simp only [h, ↓reduceIte, bar_zero_apply]
      · simp only [hs, hr, ↓reduceIte, zero_apply, LinearMap.zero_apply, mat2_zero_apply,
          bar_zero_apply, add_zero]
  | succ d ih =>
    refine IsPerfect.shift ih ⟨LinearEquiv.refl ℂ Mat2, ?_, ?_⟩
    · intro v; ext a b; simp [pow_succ]
    · intro r s xs v ys
      ext a b
      have hrp : ∀ u : ℂ × ℂ, (stdAn n hn).rparity u = -u := fun _ => rfl
      change shiftedFreeMu n (d + 1) r s xs v ys a b =
        -(shiftedFreeMu n d r s (fun i => -xs i) v ys) a b
      simp only [shiftedFreeMu, add_apply, LinearMap.add_apply, Pi.add_apply, mat2_neg_apply]
      by_cases hs : s = 0 <;> by_cases hr : r = 0
      · subst hs; subst hr
        simp [show (0 : ℕ) ≠ 2 * n - 1 by omega, mkLeft1Map_apply, mkRight1Map_apply]
      · subst hs
        by_cases hr1 : r = 1
        · subst hr1
          have hz0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
          simp only [↓reduceIte, hr, zero_apply, LinearMap.zero_apply, mat2_zero_apply, hz0,
            mkLeft1Map_apply, and_self, ↓reduceDIte, show (1 : ℕ) ≠ 2 * n - 1 by omega,
            add_zero, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_neg, Prod.snd_neg]
          ring
        · by_cases hr2n : r = 2 * n - 1
          · subst hr2n
            have hodd : (-1 : ℂ) ^ (2 * n - 1) = -1 := by
              rw [pow_neg_one_parity (2 * n - 1) 1 (by omega)]; norm_num
            simp only [↓reduceIte, hr, hr1, add_apply, LinearMap.add_apply, Pi.add_apply,
              zero_apply, LinearMap.zero_apply, mat2_zero_apply, mkLeft1Map_apply, false_and,
              ↓reduceDIte, mkProdMap_apply, prod2_neg, hodd, prod2_zero, mul_one, zero_add,
              LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
            ring
          · simp [hr, hr1, hr2n, mkLeft1Map_apply]
      · subst hr
        by_cases hs1 : s = 1
        · subst hs1
          simp only [↓reduceIte, hs, zero_apply, LinearMap.zero_apply, mat2_zero_apply,
            mkRight1Map_apply, and_self, ↓reduceDIte, show (1 : ℕ) ≠ 2 * n - 1 by omega,
            add_zero, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
          by_cases hb : b = 1
          · simp only [hb, ↓reduceIte]; ring
          · simp only [hb, ↓reduceIte]; ring
        · by_cases hs2n : s = 2 * n - 1
          · subst hs2n
            simp only [↓reduceIte, hs, hs1, add_apply, LinearMap.add_apply, Pi.add_apply,
              zero_apply, LinearMap.zero_apply, mat2_zero_apply, mkRight1Map_apply, and_false,
              ↓reduceDIte, mkProdMap_apply, prod2_zero, one_mul, zero_add,
              LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, pow_succ]
            by_cases hb : b = 0
            · simp [hb]
            · simp [hb]
          · simp [hs, hs1, hs2n, mkRight1Map_apply]
      · simp [hs, hr]

/-- Splitting `BarCar (M + 1)` into `(top : Mat2) × (rest : BarCar M)`. -/
def splitBarEquiv (M : ℕ) : (Mat2 × BarCar M) ≃ₗ[ℂ] BarCar (M + 1) where
  toFun p k := if h : k.val ≤ M then p.2 ⟨k.val, by omega⟩ else p.1
  map_add' _ _ := by ext k a b; by_cases h : k.val ≤ M <;> simp [h]
  map_smul' _ _ := by ext k a b; by_cases h : k.val ≤ M <;> simp [h]
  invFun v := (v ⟨M + 1, by omega⟩, fun k => v ⟨k.val, by omega⟩)
  left_inv p := by
    ext a b
    · simp [show ¬(M + 1 ≤ M) by omega]
    · simp [show a.val ≤ M by omega]
  right_inv v := by
    ext k a b
    by_cases h : k.val ≤ M
    · simp [h]
    · have hk : k = ⟨M + 1, by omega⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
      rw [hk]; simp [show ¬(M + 1 ≤ M) by omega]

/-- Inductive perfection of `truncBar n hn M` for every `M ≤ 2 * n - 2`. -/
private def projRestBar (M : ℕ) : BarCar (M + 1) →ₗ[ℂ] BarCar M where
  toFun v k := v ⟨k.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def injTopBar (M : ℕ) : Mat2 →ₗ[ℂ] BarCar (M + 1) where
  toFun t := splitBarEquiv M (t, 0)
  map_add' t₁ t₂ := by
    have : (t₁ + t₂, (0 : BarCar M)) = (t₁, 0) + (t₂, 0) := by simp
    rw [this, map_add]
  map_smul' c t := by
    have : (c • t, (0 : BarCar M)) = c • (t, (0 : BarCar M)) := by simp
    rw [this, map_smul]; rfl

private lemma injTopBar_top (M : ℕ) (t : Mat2) (a b : Fin 2) :
    injTopBar M t ⟨M + 1, by omega⟩ a b = t a b := by
  simp [injTopBar, splitBarEquiv]

private lemma injTopBar_top' (M : ℕ) (k : Fin (M + 2)) (hk : ¬ k.val ≤ M)
    (t : Mat2) (a b : Fin 2) :
    injTopBar M t k a b = t a b := by
  simp [injTopBar, splitBarEquiv, hk]

private lemma truncBar_top_part (n : ℕ) (hn : 1 < n) (M : ℕ) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (t : Mat2) (ys : Fin s → ℂ × ℂ) :
    truncBarMu n (M + 1) r s xs (injTopBar M t) ys ⟨M + 1, by omega⟩ =
    -(shiftedFreeMu n M r s (fun i => -xs i) t ys) := by
  ext a b
  simp only [truncBarMu_apply, shiftedFreeMu, bar_add_apply, add_apply, LinearMap.add_apply,
    Pi.add_apply, mat2_neg_apply]
  by_cases hs : s = 0 <;> by_cases hr : r = 0
  · subst hs; subst hr
    simp only [↓reduceIte, leftOp, rightOp, bar_add_apply, bar_zero_apply, shiftL2_apply,
      shiftR2_apply, show (0 : ℕ) ≠ 1 by omega, ↓reduceDIte,
      show ¬(1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ 2 * n - 1) by omega,
      show (0 : ℕ) ≠ 2 * n - 1 by omega, add_apply, LinearMap.add_apply, Pi.add_apply,
      mkLeft1Map_apply, mkRight1Map_apply, false_and, and_false,
      zero_apply, LinearMap.zero_apply, mat2_zero_apply]
    rw [dif_neg (by omega), dif_neg (by omega)]; ring
  · subst hs
    simp only [↓reduceIte, hr, leftOp, bar_add_apply, bar_zero_apply, add_zero,
      zero_apply, LinearMap.zero_apply, mat2_zero_apply, add_apply, LinearMap.add_apply,
      Pi.add_apply]
    by_cases hr1 : r = 1
    · subst hr1
      simp only [↓reduceIte, ↓reduceDIte, mkLeft1Map_apply, and_self,
        show (1 : ℕ) ≠ 2 * n - 1 by omega, show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
        bar_add_apply, bar_smul_apply, mulLE_apply, shiftL2n_apply,
        injTopBar_top M, zero_apply, LinearMap.zero_apply, mat2_zero_apply, zero_add, add_zero,
        LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Prod.fst_neg, Prod.snd_neg]
      rw [dif_neg (by omega)]; ring
    · by_cases hr2n : r = 2 * n - 1
      · subst hr2n
        have hodd : (-1 : ℂ) ^ (2 * n - 1) = -1 := by
          rw [pow_neg_one_parity (2 * n - 1) 1 (by omega)]; norm_num
        simp only [hr1, ↓reduceIte, ↓reduceDIte, mkLeft1Map_apply, false_and,
          show 1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 by omega, and_self,
          bar_zero_apply, bar_smul_apply, shiftL2n_apply, Nat.sub_self,
          mkProdMap_apply, prod2_neg, hodd, prod2_zero, mul_one, mat2_zero_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, zero_add, add_zero]
        have hle : M + 1 ≤ M + 1 := le_rfl
        by_cases ha : a = 0
        · simp only [ha, hle, and_self, ↓reduceDIte, ↓reduceIte, injTopBar_top M]; ring
        · simp [ha]
      · simp only [hr1, hr2n, ↓reduceIte, ↓reduceDIte, mkLeft1Map_apply, false_and,
          zero_apply, LinearMap.zero_apply, mat2_zero_apply, bar_zero_apply, zero_add, add_zero]
        by_cases h : 1 ≤ r ∧ r ≤ 2 * n - 1
        · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftL2n_apply]
          rw [dif_neg (by omega)]; ring
        · simp only [h, ↓reduceIte, bar_zero_apply, neg_zero]
  · subst hr
    simp only [↓reduceIte, hs, rightOp, bar_add_apply, bar_zero_apply, zero_add,
      zero_apply, LinearMap.zero_apply, mat2_zero_apply, add_apply, LinearMap.add_apply,
      Pi.add_apply]
    by_cases hs1 : s = 1
    · subst hs1
      simp only [↓reduceIte, ↓reduceDIte, mkRight1Map_apply, and_self,
        show (1 : ℕ) ≠ 2 * n - 1 by omega, show 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 * n - 1 by omega,
        bar_add_apply, bar_smul_apply, mulR1_apply, mulRE_apply,
        shiftR2n_apply, injTopBar_top M, zero_apply, LinearMap.zero_apply, mat2_zero_apply,
        add_zero, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      rw [dif_neg (by omega)]
      by_cases hb : b = 1
      · simp only [hb, ↓reduceIte]; ring
      · simp only [hb, ↓reduceIte]; ring
    · by_cases hs2n : s = 2 * n - 1
      · subst hs2n
        simp only [hs1, ↓reduceIte, ↓reduceDIte, mkRight1Map_apply, and_false,
          show 1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 1 by omega, and_self,
          bar_zero_apply, bar_smul_apply, shiftR2n_apply, Nat.sub_self, mat2_zero_apply,
          mkProdMap_apply, prod2_zero, one_mul, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, zero_add, add_zero, pow_succ]
        have hle : M + 1 ≤ M + 1 := le_rfl
        by_cases hb : b = 0
        · simp only [hb, hle, and_self, ↓reduceDIte, ↓reduceIte]
          rw [injTopBar_top' M _ (by dsimp only; omega)]; ring
        · simp [hb]
      · simp only [hs1, hs2n, ↓reduceIte, ↓reduceDIte, mkRight1Map_apply, and_false,
          zero_apply, LinearMap.zero_apply, mat2_zero_apply, bar_zero_apply, zero_add, add_zero]
        by_cases h : 1 ≤ s ∧ s ≤ 2 * n - 1
        · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftR2n_apply]
          rw [dif_neg (by omega)]; ring
        · simp only [h, ↓reduceIte, bar_zero_apply, neg_zero]
  · simp only [hs, hr, ↓reduceIte, zero_apply, LinearMap.zero_apply, mat2_zero_apply,
      bar_zero_apply, add_zero, neg_zero]

private lemma truncBar_rest_closed (n : ℕ) (_hn : 1 < n) (M : ℕ) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (w : BarCar M) (ys : Fin s → ℂ × ℂ) :
    truncBarMu n (M + 1) r s xs (splitBarEquiv M (0, w)) ys =
    splitBarEquiv M (0, truncBarMu n M r s xs w ys) := by
  ext k a b
  have he0u : ∀ (u : BarCar M) (j : Fin (M + 2)) (c d : Fin 2),
      splitBarEquiv M (0, u) j c d = if h : j.val ≤ M then u ⟨j.val, by omega⟩ c d else 0 := by
    intro u j c d
    by_cases hj : j.val ≤ M <;> simp [splitBarEquiv, hj]
  by_cases hk : k.val ≤ M
  · rw [he0u _ k a b, dif_pos hk]
    simp only [truncBarMu_apply, bar_add_apply]
    congr 1
    · by_cases hs : s = 0
      · subst hs
        simp only [↓reduceIte, leftOp, bar_add_apply]
        congr 1
        · congr 1
          · by_cases hr0 : r = 0
            · subst hr0
              simp only [↓reduceIte, shiftL2_apply]
              by_cases h1 : k.val + 1 ≤ M
              · simp [h1, show k.val + 1 ≤ M + 1 by omega, he0u]
              · simp [h1, show k.val + 1 ≤ M + 1 by omega, he0u]
            · simp only [hr0, ↓reduceIte, bar_zero_apply]
          · by_cases hr1 : r = 1
            · subst hr1
              simp only [↓reduceDIte, bar_add_apply, bar_smul_apply, mulLE_apply, he0u, hk]
            · simp only [hr1, ↓reduceDIte, bar_zero_apply]
        · by_cases h : 1 ≤ r ∧ r ≤ 2 * n - 1
          · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftL2n_apply]
            by_cases hq : k.val + (2 * n - 1 - r) ≤ M
            · simp [hq, show k.val + (2 * n - 1 - r) ≤ M + 1 by omega, he0u]
            · by_cases hq' : k.val + (2 * n - 1 - r) ≤ M + 1 <;> simp [hq, hq', he0u]
          · simp only [h, ↓reduceIte, bar_zero_apply]
      · simp only [hs, ↓reduceIte, bar_zero_apply]
    · by_cases hr : r = 0
      · subst hr
        simp only [↓reduceIte, rightOp, bar_add_apply]
        congr 1
        · congr 1
          · by_cases hs0 : s = 0
            · subst hs0
              simp only [↓reduceIte, shiftR2_apply]
              by_cases h1 : k.val + 1 ≤ M
              · simp [h1, show k.val + 1 ≤ M + 1 by omega, he0u]
              · simp [h1, show k.val + 1 ≤ M + 1 by omega, he0u]
            · simp only [hs0, ↓reduceIte, bar_zero_apply]
          · by_cases hs1 : s = 1
            · subst hs1
              simp only [↓reduceDIte, bar_add_apply, bar_smul_apply, mulR1_apply, mulRE_apply,
                he0u, hk]
            · simp only [hs1, ↓reduceDIte, bar_zero_apply]
        · by_cases h : 1 ≤ s ∧ s ≤ 2 * n - 1
          · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftR2n_apply]
            by_cases hq : k.val + (2 * n - 1 - s) ≤ M
            · simp [hq, show k.val + (2 * n - 1 - s) ≤ M + 1 by omega, he0u]
            · by_cases hq' : k.val + (2 * n - 1 - s) ≤ M + 1 <;> simp [hq, hq', he0u]
          · simp only [h, ↓reduceIte, bar_zero_apply]
      · simp only [hr, ↓reduceIte, bar_zero_apply]
  · have hke : k.val = M + 1 := by have := k.isLt; omega
    rw [he0u _ k a b, dif_neg hk]
    simp only [truncBarMu_apply, bar_add_apply]
    have hLHS :
        (if s = 0 then leftOp n (M + 1) r xs (splitBarEquiv M (0, w)) else 0) k a b = 0 := by
      by_cases hs : s = 0
      · subst hs
        simp only [↓reduceIte, leftOp, bar_add_apply]
        have t1 : (if r = 0 then shiftL2 (M + 1) (splitBarEquiv M (0, w)) else 0) k a b = 0 := by
          by_cases hr0 : r = 0
          · subst hr0; simp only [↓reduceIte, shiftL2_apply]; rw [dif_neg (by omega)]
          · simp only [hr0, ↓reduceIte, bar_zero_apply]
        have t2 : (if h : r = 1 then (xs ⟨0, by omega⟩).1 • splitBarEquiv M (0, w) +
            (xs ⟨0, by omega⟩).2 • mulLE (M + 1) (splitBarEquiv M (0, w)) else 0) k a b = 0 := by
          by_cases hr1 : r = 1
          · subst hr1; simp [bar_add_apply, bar_smul_apply, mulLE_apply, he0u, hk]
          · simp only [hr1, ↓reduceDIte, bar_zero_apply]
        have t3 : (if 1 ≤ r ∧ r ≤ 2 * n - 1 then
            prod2 xs • shiftL2n (M + 1) (2 * n - 1 - r) (splitBarEquiv M (0, w)) else 0)
            k a b = 0 := by
          by_cases h : 1 ≤ r ∧ r ≤ 2 * n - 1
          · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftL2n_apply, he0u]
            split_ifs <;> first | omega | simp
          · simp only [h, ↓reduceIte, bar_zero_apply]
        rw [t1, t2, t3]; ring
      · simp only [hs, ↓reduceIte, bar_zero_apply]
    have hRHS :
        (if r = 0 then rightOp n (M + 1) s (splitBarEquiv M (0, w)) ys else 0) k a b = 0 := by
      by_cases hr : r = 0
      · subst hr
        simp only [↓reduceIte, rightOp, bar_add_apply]
        have t1 : (if s = 0 then shiftR2 (M + 1) (splitBarEquiv M (0, w)) else 0) k a b = 0 := by
          by_cases hs0 : s = 0
          · subst hs0; simp only [↓reduceIte, shiftR2_apply]; rw [dif_neg (by omega)]
          · simp only [hs0, ↓reduceIte, bar_zero_apply]
        have t2 : (if h : s = 1 then (ys ⟨0, by omega⟩).1 • mulR1 (M + 1) (splitBarEquiv M (0, w)) +
            (ys ⟨0, by omega⟩).2 • mulRE (M + 1) (splitBarEquiv M (0, w)) else 0) k a b = 0 := by
          by_cases hs1 : s = 1
          · subst hs1
            simp [bar_add_apply, bar_smul_apply, mulR1_apply, mulRE_apply, he0u, hk]
          · simp only [hs1, ↓reduceDIte, bar_zero_apply]
        have t3 : (if 1 ≤ s ∧ s ≤ 2 * n - 1 then
            prod2 ys • shiftR2n (M + 1) (2 * n - 1 - s) (splitBarEquiv M (0, w)) else 0)
            k a b = 0 := by
          by_cases h : 1 ≤ s ∧ s ≤ 2 * n - 1
          · simp only [h, and_self, ↓reduceIte, bar_smul_apply, shiftR2n_apply, he0u]
            split_ifs <;> first | omega | simp
          · simp only [h, ↓reduceIte, bar_zero_apply]
        rw [t1, t2, t3]; ring
      · simp only [hr, ↓reduceIte, bar_zero_apply]
    rw [hLHS, hRHS, add_zero]


private def truncBarConeMap (n M r s : ℕ) :
    MultilinearMap ℂ (fun _ : Fin r => ℂ × ℂ)
      (Mat2 →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => ℂ × ℂ) (BarCar M)) :=
  { toFun := fun xs =>
      { toFun := fun t =>
          { toFun := fun ys =>
              projRestBar M (truncBarMu n (M + 1) r s (fun i => -xs i) (injTopBar M t) ys)
            map_update_add' := fun ys i u v => by
              simp [MultilinearMap.map_update_add, map_add]
            map_update_smul' := fun ys i c u => by
              simp [MultilinearMap.map_update_smul, map_smul] }
        map_add' := fun t₁ t₂ => by ext ys; simp [map_add]
        map_smul' := fun c t => by ext ys; simp [map_smul] }
    map_update_add' := fun xs i u v => by
      refine LinearMap.ext fun t => MultilinearMap.ext fun ys => ?_
      have hupd : (fun j => -(Function.update xs i (u + v) j)) =
          Function.update (fun j => -xs j) i (-u + -v) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; ext <;> simp <;> ring
        · simp [hj, Function.update]
      have hu : (fun j => -(Function.update xs i u j)) =
          Function.update (fun j => -xs j) i (-u) := by
        funext j; by_cases hj : j = i <;> simp [hj, Function.update]
      have hv : (fun j => -(Function.update xs i v j)) =
          Function.update (fun j => -xs j) i (-v) := by
        funext j; by_cases hj : j = i <;> simp [hj, Function.update]
      change projRestBar M (truncBarMu n (M + 1) r s
          (fun j => -Function.update xs i (u + v) j) (injTopBar M t) ys) =
        projRestBar M (truncBarMu n (M + 1) r s
          (fun j => -Function.update xs i u j) (injTopBar M t) ys) +
        projRestBar M (truncBarMu n (M + 1) r s
          (fun j => -Function.update xs i v j) (injTopBar M t) ys)
      rw [hupd, MultilinearMap.map_update_add, LinearMap.add_apply, add_apply, map_add, hu, hv]
    map_update_smul' := fun xs i c u => by
      refine LinearMap.ext fun t => MultilinearMap.ext fun ys => ?_
      have hupd : (fun j => -(Function.update xs i (c • u) j)) =
          Function.update (fun j => -xs j) i (c • (-u)) := by
        funext j; by_cases hj : j = i <;> simp [hj, Function.update]
      have hu : (fun j => -(Function.update xs i u j)) =
          Function.update (fun j => -xs j) i (-u) := by
        funext j; by_cases hj : j = i <;> simp [hj, Function.update]
      change projRestBar M (truncBarMu n (M + 1) r s
          (fun j => -Function.update xs i (c • u) j) (injTopBar M t) ys) =
        c • projRestBar M (truncBarMu n (M + 1) r s
          (fun j => -Function.update xs i u j) (injTopBar M t) ys)
      rw [hupd, MultilinearMap.map_update_smul, LinearMap.smul_apply, smul_apply, map_smul,
          hu] }

private def truncBarConeHom (n : ℕ) (hn : 1 < n) (M : ℕ) (hM : M + 1 ≤ 2 * n - 2)
    (hM' : M ≤ 2 * n - 2) :
    BimodHom (stdAn n hn) (shiftedFree n hn M) (truncBar n hn M hM') :=
  { map := truncBarConeMap n M
    map_parity := fun r s xs t ys => by
      have hp := (truncBar n hn (M + 1) hM).mu_parity r s (fun i => -xs i) (injTopBar M t) ys
      have hpar_top : barParity (M + 1) (injTopBar M t) = -injTopBar M ((-1 : ℂ) ^ M • t) := by
        ext k a b
        simp only [barParity_apply, injTopBar, splitBarEquiv, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
        by_cases hk : k.val ≤ M
        · simp [hk]
        · have hke : k.val = M + 1 := by have := k.isLt; omega
          simp [hke, pow_succ]
      have hproj_par : ∀ w : BarCar (M + 1), barParity M (projRestBar M w) =
          projRestBar M (barParity (M + 1) w) := fun _ => rfl
      change barParity M
          (projRestBar M (truncBarMu n (M + 1) r s (fun i => -xs i) (injTopBar M t) ys)) =
        (-1 : ℂ) ^ (r + s) •
          projRestBar M
            (truncBarMu n (M + 1) r s (fun i => -xs i) (injTopBar M ((-1 : ℂ) ^ M • t)) ys)
      rw [hproj_par, hp, hpar_top, map_neg, neg_apply, smul_neg, map_neg,
          map_smul, pow_succ]
      simp [neg_smul]
    closed := fun r s xs t ys => by
      -- `projRest` of `(truncBar (M + 1)).bimod_axiom` at `(fun i => -xs i, injTopBar M t, ys)`.
      have hax := (truncBar n hn (M + 1) hM).bimod_axiom r s (fun i => -xs i) (injTopBar M t) ys
      have hpr := congrArg (projRestBar M) hax
      rw [map_zero, map_add, map_add, map_sum, map_sum, map_sum] at hpr
      simp only [map_sum] at hpr
      have hdecomp : ∀ w : BarCar (M + 1),
          w = injTopBar M (w ⟨M + 1, by omega⟩) + splitBarEquiv M (0, projRestBar M w) := by
        intro w; ext k a b
        by_cases hk : k.val ≤ M
        · simp [injTopBar, projRestBar, splitBarEquiv, hk]
        · have hke : k = ⟨M + 1, by omega⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
          rw [hke]; simp [injTopBar, projRestBar, splitBarEquiv, show ¬(M + 1 ≤ M) by omega]
      have hrp : ∀ u : ℂ × ℂ, (stdAn n hn).rparity u = -u := fun _ => rfl
      have hrpfun : ⇑(stdAn n hn).rparity = fun u : ℂ × ℂ => -u := rfl
      have h1 : ∀ r1 ∈ Finset.range (r + 1), ∀ s1 ∈ Finset.range (s + 1),
          projRestBar M (truncBarMu n (M + 1) r1 (s - s1)
            (fun i => -(finTake r1 (fun u => -xs u) i))
            (truncBarMu n (M + 1) (r - r1) s1
              (finDrop r1 (fun u => -xs u)) (injTopBar M t) (finTake s1 ys))
            (finDrop s1 ys)) =
          truncBarMu n M r1 (s - s1) (finTake r1 xs)
            (truncBarConeMap n M (r - r1) s1 (finDrop r1 xs) t (finTake s1 ys)) (finDrop s1 ys) -
          truncBarConeMap n M r1 (s - s1) (fun i => -finTake r1 xs i)
            (shiftedFreeMu n M (r - r1) s1 (finDrop r1 xs) t (finTake s1 ys))
            (finDrop s1 ys) := by
        intro r1 _ s1 _
        have htk : (fun i => -(finTake r1 (fun u => -xs u) i)) = finTake r1 xs := by
          funext i; simp only [finTake]; split_ifs <;> simp
        have hdr : finDrop r1 (fun u => -xs u) = fun i => -(finDrop r1 xs i) := by
          funext i; simp only [finDrop]; split_ifs <;> simp
        rw [htk, hdr]
        set mid := truncBarMu n (M + 1) (r - r1) s1 (fun i => -finDrop r1 xs i)
          (injTopBar M t) (finTake s1 ys)
        conv_lhs => rw [hdecomp mid]
        rw [map_add, add_apply, map_add, truncBar_rest_closed n hn M]
        dsimp only [mid]
        rw [truncBar_top_part n hn M]
        have hpr_e : ∀ u : BarCar M, projRestBar M (splitBarEquiv M (0, u)) = u := by
          intro u; ext k a b; simp [projRestBar, splitBarEquiv, show k.val ≤ M by omega]
        rw [hpr_e, map_neg, map_neg, neg_apply, map_neg]
        have hneg2 : (fun i => -(-finTake r1 xs i)) = finTake r1 xs := by funext i; simp
        have hneg3 : (fun i => -(-finDrop r1 xs i)) = finDrop r1 xs := by funext i; simp
        simp only [truncBarConeMap, MultilinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          hneg2, hneg3]
        abel
      have h2 : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Icc 1 (r - i),
          projRestBar M (truncBarMu n (M + 1) (r - j + 1) s
            (finInsert i j (fun u => -u)
              (stdM n j (finSlice i j (fun u => -xs u))) (fun u => -xs u))
            (injTopBar M t) ys) =
          -(truncBarConeMap n M (r - j + 1) s
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) t ys) := by
        intro i hi j hj
        rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
        by_cases hje : j = 2 ∨ j = 2 * n
        · have hsm : stdM n j (finSlice i j (fun u => -xs u)) = stdM n j (finSlice i j xs) := by
            have hfl : finSlice i j (fun u => -xs u) = fun u => -(finSlice i j xs u) := by
              funext u; simp only [finSlice]; split_ifs <;> simp
            rw [hfl]
            rcases hje with rfl | rfl
            · rw [stdM_two, stdM_two]; ext <;> simp [mul2]
            · rw [stdM_two_mul hn, stdM_two_mul hn, prod2_neg,
                  pow_neg_one_parity (2 * n) 0 (by omega)]; simp
          rw [hsm]
          have hins :
              (fun u => -(finInsert i j (fun v => -v) (stdM n j (finSlice i j xs)) xs u)) =
              Function.update
                (finInsert i j (fun v => -v) (stdM n j (finSlice i j xs)) (fun u => -xs u))
                ⟨i, by omega⟩
                (-(finInsert i j (fun v => -v) (stdM n j (finSlice i j xs))
                  (fun u => -xs u) ⟨i, by omega⟩)) := by
            funext u
            by_cases hu : u = ⟨i, by omega⟩
            · subst hu; simp [finInsert]
            · rw [Function.update_of_ne hu]
              have hne : u.val ≠ i := fun h => hu (Fin.ext h)
              simp only [finInsert, hne, ↓reduceIte]
              split_ifs <;> simp
          simp only [truncBarConeMap, MultilinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hins]
          have hneg1 := (truncBarMu n (M + 1) (r - j + 1) s).map_update_smul
            (finInsert i j (fun v => -v) (stdM n j (finSlice i j xs)) (fun u => -xs u))
            ⟨i, by omega⟩ (-1 : ℂ)
            (finInsert i j (fun v => -v) (stdM n j (finSlice i j xs))
              (fun u => -xs u) ⟨i, by omega⟩)
          rw [Function.update_eq_self] at hneg1
          have hupd : Function.update
              (finInsert i j (fun v => -v) (stdM n j (finSlice i j xs)) (fun u => -xs u))
              ⟨i, by omega⟩
              ((-1 : ℂ) • finInsert i j (fun v => -v) (stdM n j (finSlice i j xs))
                (fun u => -xs u) ⟨i, by omega⟩) =
              Function.update
                (finInsert i j (fun v => -v) (stdM n j (finSlice i j xs)) (fun u => -xs u))
                ⟨i, by omega⟩
                (-(finInsert i j (fun v => -v) (stdM n j (finSlice i j xs))
                  (fun u => -xs u) ⟨i, by omega⟩)) := by congr 1; simp
          rw [← hupd, hneg1]; simp
        · have hj2 : j ≠ 2 := fun h => hje (Or.inl h)
          have hj2n : j ≠ 2 * n := fun h => hje (Or.inr h)
          simp only [stdM_apply_ne hj2 hj2n]
          have hz1_0 : finInsert i j (fun u => -u) (0 : ℂ × ℂ)
              (fun u => -xs u) ⟨i, by omega⟩ = 0 := by simp [finInsert]
          have hz2_0 : (fun u => -finInsert i j (fun v => -v) (0 : ℂ × ℂ) xs u)
              ⟨i, by omega⟩ = 0 := by simp [finInsert]
          have hz1 := (truncBarMu n (M + 1) (r - j + 1) s).map_coord_zero
            (m := finInsert i j (fun u => -u) (0 : ℂ × ℂ) (fun u => -xs u))
            ⟨i, by omega⟩ hz1_0
          have hz2 := (truncBarMu n (M + 1) (r - j + 1) s).map_coord_zero
            (m := fun u => -finInsert i j (fun v => -v) (0 : ℂ × ℂ) xs u)
            ⟨i, by omega⟩ hz2_0
          simp [truncBarConeMap, hz1, hz2]
      have h3 : ∀ i ∈ Finset.range s, ∀ j ∈ Finset.Icc 1 (s - i),
          projRestBar M (truncBarMu n (M + 1) r (s - j + 1) (fun u => -(-xs u))
            (-(barParity (M + 1) (injTopBar M t)))
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)) =
          -(truncBarConeMap n M r (s - j + 1) (fun u => -xs u) (-((-1 : ℂ) ^ M • t))
            (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)) := by
        intro i _ j _
        have hpar_top : -(barParity (M + 1) (injTopBar M t)) = injTopBar M ((-1 : ℂ) ^ M • t) := by
          ext k a b
          simp only [barParity_apply, injTopBar, splitBarEquiv, LinearEquiv.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
          by_cases hk : k.val ≤ M
          · simp [hk]
          · have hke : k.val = M + 1 := by have := k.isLt; omega
            simp [hke, pow_succ]
        rw [hpar_top]
        simp only [truncBarConeMap, MultilinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          map_neg, neg_apply, neg_neg]
      simp only [hrp, hrpfun, AInfBimodule.rparity, LinearMap.neg_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at hpr ⊢
      rw [Finset.sum_congr rfl fun r1 hr1 =>
            Finset.sum_congr rfl fun s1 hs1 => h1 r1 hr1 s1 hs1,
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h2 i hi j hj,
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h3 i hi j hj] at hpr
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hpr
      have heq : ∀ a b c d : BarCar M, a - b + -c + -d = a - b - c - d := fun _ _ _ _ => by abel
      rw [heq] at hpr
      exact hpr }

/-- Inductive perfection of `truncBar n hn M` for every `M ≤ 2 * n - 2`. -/
lemma isPerfect_truncBar (n : ℕ) (hn : 1 < n) (M : ℕ) (hM : M ≤ 2 * n - 2) :
    IsPerfect (stdAn n hn) (truncBar n hn M hM) := by
  induction M with
  | zero => exact IsPerfect.free (isFreeBimodule_truncBar_zero n hn)
  | succ M ih =>
    have hM' : M ≤ 2 * n - 2 := by omega
    refine IsPerfect.cone (truncBarConeHom n hn M hM hM')
      (isPerfect_shiftedFree n hn M) (ih hM') ⟨splitBarEquiv M, ?_, ?_⟩
    · intro t w
      ext k a b
      simp only [barParity_apply, splitBarEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply]
      by_cases hk : k.val ≤ M
      · simp [hk, barParity_apply]
      · have hke : k.val = M + 1 := by have := k.isLt; omega
        simp [hke, pow_succ]
    · intro r s xs t w ys
      have hdecomp : splitBarEquiv M (t, w) = injTopBar M t + splitBarEquiv M (0, w) := by
        ext k a b; by_cases hk : k.val ≤ M <;> simp [injTopBar, splitBarEquiv, hk]
      have hrp : ∀ u : ℂ × ℂ, (stdAn n hn).rparity u = -u := fun _ => rfl
      rw [hdecomp, map_add, add_apply, truncBar_rest_closed n hn M]
      ext k a b
      by_cases hk : k.val ≤ M
      · have hneg2 : (fun i => -(-xs i)) = xs := by funext i; simp
        simp only [hrp, truncBarConeHom, truncBarConeMap, projRestBar, splitBarEquiv,
          LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.coe_mk, bar_add_apply, hk, ↓reduceDIte,
          hneg2]
        ring
      · have hke : k = ⟨M + 1, by omega⟩ := Fin.ext (by dsimp only; have := k.isLt; omega)
        rw [hke]
        simp only [hrp, splitBarEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          bar_add_apply, show ¬(M + 1 ≤ M) by omega, ↓reduceDIte, mat2_zero_apply, add_zero]
        exact congrArg (fun m : Mat2 => m a b) (truncBar_top_part n hn M r s xs t ys)


/-! ### Section 5: Strict Retraction `stdDiag → truncBar (2n - 2) → stdDiag` and Main Theorem -/

lemma bar_sub_apply {M : ℕ} (u v : BarCar M) (k : Fin (M + 1)) (a b : Fin 2) :
    (u - v) k a b = u k a b - v k a b := rfl

lemma bar_sum_apply {M : ℕ} {ι : Type*} (S : Finset ι) (f : ι → BarCar M)
    (k : Fin (M + 1)) (a b : Fin 2) :
    (∑ i ∈ S, f i) k a b = ∑ i ∈ S, f i k a b := by
  simp only [Finset.sum_apply]

lemma prod2_drop1_mul {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℂ × ℂ) :
    (x ⟨0, by omega⟩).2 * prod2 (finDrop 1 x) = prod2 x := by
  have h := prod2_take_mul_drop 1 hk x
  rw [← h]; congr 1; rw [prod2_one]; simp [finTake, show 0 < k by omega]

lemma prod2_take_pred_mul {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℂ × ℂ) :
    prod2 (finTake (k - 1) x) * (x ⟨k - 1, by omega⟩).2 = prod2 x := by
  have h := prod2_take_mul_drop (k - 1) (by omega) x
  rw [← h]; congr 1
  unfold prod2 finDrop
  rw [Finset.prod_eq_single ⟨0, by omega⟩]
  · simp [show 0 < k by omega]
  · intro i _ hi; exfalso; exact hi (Fin.ext (by omega))
  · intro h0; exfalso; exact h0 (Finset.mem_univ _)

lemma finDrop_one_eq_finSlice {V : Type*} [Zero V] {k : ℕ} (x : Fin k → V) :
    finDrop 1 x = finSlice 1 (k - 1) x := rfl

lemma sum_prod2_insert_stdM_ite {n k : ℕ} (hn : 1 < n) (P : ℕ → Prop) [DecidablePred P]
    (x : Fin k → ℂ × ℂ) :
    (∑ i ∈ Finset.range k, ∑ j ∈ Finset.Icc 1 (k - i),
      if P j then prod2 (finInsert i j (fun v => -v) (stdM n j (finSlice i j x)) x) else 0) =
    if h : 1 ≤ k ∧ P 2 then
      (x ⟨0, by omega⟩).1 * prod2 (finDrop 1 x) -
      (-1 : ℂ) ^ (k - 1) * (x ⟨k - 1, by omega⟩).1 * prod2 (finTake (k - 1) x)
    else 0 := by
  have hne2 : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.Icc 1 (k - i), j ≠ 2 →
      prod2 (finInsert i j (fun v => -v) (stdM n j (finSlice i j x)) x) = 0 := by
    intro i hi j hj hj2
    rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
    by_cases hj2n : j = 2 * n
    · rw [stdM_eq_two_mul hn hj2n]
      exact prod2_insert_zero_snd i j (by omega) hj.1 _ x
    · rw [stdM_apply_ne hj2 hj2n]
      exact prod2_insert_zero_snd i j (by omega) hj.1 0 x
  by_cases hk2 : 2 ≤ k
  · by_cases hP : P 2
    · have h1k : 1 ≤ k ∧ P 2 := ⟨by omega, hP⟩
      rw [dif_pos h1k]
      have hinner : ∀ i ∈ Finset.range k,
          (∑ j ∈ Finset.Icc 1 (k - i),
            if P j then prod2 (finInsert i j (fun v => -v) (stdM n j (finSlice i j x)) x) else 0) =
          if i < k - 1 then
            prod2 (finInsert i 2 (fun v => -v)
              (mul2 (finSlice i 2 x 0) (finSlice i 2 x 1)) x)
          else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hilt : i < k - 1
        · rw [if_pos hilt, Finset.sum_eq_single 2]
          · rw [if_pos hP, stdM_two]
          · intro j hj hj2
            by_cases hPj : P j
            · rw [if_pos hPj, hne2 i (Finset.mem_range.mpr hi) j hj hj2]
            · rw [if_neg hPj]
          · intro h2m; exfalso; apply h2m; rw [Finset.mem_Icc]; omega
        · rw [if_neg hilt]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj2 : j ≠ 2 := by rw [Finset.mem_Icc] at hj; omega
          by_cases hPj : P j
          · rw [if_pos hPj, hne2 i (Finset.mem_range.mpr hi) j hj hj2]
          · rw [if_neg hPj]
      rw [Finset.sum_congr rfl hinner]
      have hsplit : Finset.range k = Finset.range (k - 1) ∪ {k - 1} := by
        have hk' : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk', Finset.range_add_one, Finset.insert_eq, Finset.union_comm]
      have hdisj : Disjoint (Finset.range (k - 1)) {k - 1} := by simp
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton,
          if_neg (by omega : ¬(k - 1 < k - 1)), add_zero]
      have hc : ∀ i ∈ Finset.range (k - 1),
          (if i < k - 1 then
            prod2 (finInsert i 2 (fun v => -v) (mul2 (finSlice i 2 x 0) (finSlice i 2 x 1)) x)
           else 0) =
          prod2 (finInsert i 2 (fun v => -v) (mul2 (finSlice i 2 x 0) (finSlice i 2 x 1)) x) :=
        fun i hi => if_pos (Finset.mem_range.mp hi)
      rw [Finset.sum_congr rfl hc, sum_prod2_insert_m2 hk2 x]
      simp only [term1, show 0 < k by omega, show k - 1 < k by omega, ↓reduceDIte]
      rw [finDrop_one_eq_finSlice, prod2_finSlice_one (by omega), prod2_finTake_pred (by omega)]
      ring
    · have hnot : ¬(1 ≤ k ∧ P 2) := fun h => hP h.2
      rw [dif_neg hnot]
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      by_cases hj2 : j = 2
      · subst hj2; rw [if_neg hP]
      · by_cases hPj : P j
        · rw [if_pos hPj, hne2 i hi j hj hj2]
        · rw [if_neg hPj]
  · have hzero : (∑ i ∈ Finset.range k, ∑ j ∈ Finset.Icc 1 (k - i),
        if P j then prod2 (finInsert i j (fun v => -v) (stdM n j (finSlice i j x)) x)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      have hj2 : j ≠ 2 := by omega
      by_cases hPj : P j
      · rw [if_pos hPj, hne2 i (Finset.mem_range.mpr hi) j (Finset.mem_Icc.mpr hj) hj2]
      · rw [if_neg hPj]
    rw [hzero]
    by_cases h : 1 ≤ k ∧ P 2
    · rw [dif_pos h]
      have hk1 : k = 1 := by omega
      subst hk1
      rw [prod2_zero, prod2_zero]
      simp
    · rw [dif_neg h]

lemma stdDiagMu_fst {n : ℕ} (_hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ) (ys : Fin s → ℂ × ℂ) :
    (stdDiagMu n r s xs m ys).1 =
      (if h : r = 1 ∧ s = 0 then (xs ⟨0, by omega⟩).1 * m.1 else 0) +
      (if h : r = 0 ∧ s = 1 then m.1 * (ys ⟨0, by omega⟩).1 else 0) +
      (if r + 1 + s = 2 * n then prod2 xs * prod2 ys * m.2 else 0) := by
  simp only [stdDiagMu, add_apply, LinearMap.add_apply, Prod.fst_add, mkLeft1Map_apply,
    mkRight1Map_apply]
  congr 1
  · congr 1
    · by_cases h : r = 1 ∧ s = 0
      · simp [h, mulEProd]
      · simp [h]
    · by_cases h : r = 0 ∧ s = 1
      · simp [h, mulEProd]; ring
      · simp [h]
  · by_cases h : r + 1 + s = 2 * n
    · simp [h, sndToFst]
    · simp [h]

lemma stdDiagMu_snd {n : ℕ} (_hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ) (ys : Fin s → ℂ × ℂ) :
    (stdDiagMu n r s xs m ys).2 =
      (if h : r = 1 ∧ s = 0 then
        (xs ⟨0, by omega⟩).1 * m.2 + (xs ⟨0, by omega⟩).2 * m.1 else 0) +
      (if h : r = 0 ∧ s = 1 then
        m.1 * (ys ⟨0, by omega⟩).2 + m.2 * (ys ⟨0, by omega⟩).1 else 0) := by
  simp only [stdDiagMu, add_apply, LinearMap.add_apply, Prod.snd_add, mkLeft1Map_apply,
    mkRight1Map_apply]
  have h3 : ((if r + 1 + s = 2 * n then mkProdMap r s sndToFst else 0) xs m ys).2 = 0 := by
    by_cases h : r + 1 + s = 2 * n <;> simp [h, sndToFst]
  rw [h3, add_zero]
  congr 1
  · by_cases h : r = 1 ∧ s = 0
    · simp [h, mulEProd]
    · simp [h]
  · by_cases h : r = 0 ∧ s = 1
    · simp [h, mulEProd]; ring
    · simp [h]

lemma leftOp_00 (n M r : ℕ) (xs : Fin r → ℂ × ℂ) (v : BarCar M) (k : Fin (M + 1)) :
    leftOp n M r xs v k 0 0 =
      (if h : r = 1 then (xs ⟨0, by omega⟩).1 * v k 0 0 else 0) +
      (if h : 1 ≤ r ∧ r ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - r) ≤ M then
        prod2 xs * v ⟨k.val + (2 * n - 1 - r), by omega⟩ 1 0 else 0) := by
  unfold leftOp
  simp only [bar_add_apply]
  have h0 : (if r = 0 then shiftL2 M v else 0) k 0 0 = 0 := by
    by_cases hr : r = 0
    · simp [hr, shiftL2_apply]
    · simp [hr]
  rw [h0, zero_add]
  congr 1
  · by_cases hr : r = 1
    · simp [hr, bar_add_apply, bar_smul_apply, mulLE_apply]
    · simp [hr]
  · by_cases h1 : 1 ≤ r ∧ r ≤ 2 * n - 1
    · by_cases h2 : k.val + (2 * n - 1 - r) ≤ M
      · simp [h1, h2, bar_smul_apply, shiftL2n_apply]
      · simp [h1, h2, bar_smul_apply, shiftL2n_apply]
    · have h12 : ¬(1 ≤ r ∧ r ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - r) ≤ M) := fun h =>
        h1 ⟨h.1, h.2.1⟩
      simp [h1, h12]

lemma leftOp_01 (n M r : ℕ) (xs : Fin r → ℂ × ℂ) (v : BarCar M) (k : Fin (M + 1)) :
    leftOp n M r xs v k 0 1 =
      (if h : r = 1 then (xs ⟨0, by omega⟩).1 * v k 0 1 else 0) +
      (if h : 1 ≤ r ∧ r ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - r) ≤ M then
        prod2 xs * v ⟨k.val + (2 * n - 1 - r), by omega⟩ 1 1 else 0) := by
  unfold leftOp
  simp only [bar_add_apply]
  have h0 : (if r = 0 then shiftL2 M v else 0) k 0 1 = 0 := by
    by_cases hr : r = 0
    · simp [hr, shiftL2_apply]
    · simp [hr]
  rw [h0, zero_add]
  congr 1
  · by_cases hr : r = 1
    · simp [hr, bar_add_apply, bar_smul_apply, mulLE_apply]
    · simp [hr]
  · by_cases h1 : 1 ≤ r ∧ r ≤ 2 * n - 1
    · by_cases h2 : k.val + (2 * n - 1 - r) ≤ M
      · simp [h1, h2, bar_smul_apply, shiftL2n_apply]
      · simp [h1, h2, bar_smul_apply, shiftL2n_apply]
    · have h12 : ¬(1 ≤ r ∧ r ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - r) ≤ M) := fun h =>
        h1 ⟨h.1, h.2.1⟩
      simp [h1, h12]

lemma leftOp_10 (n M r : ℕ) (xs : Fin r → ℂ × ℂ) (v : BarCar M) (k : Fin (M + 1)) :
    leftOp n M r xs v k 1 0 =
      (if h : r = 0 ∧ k.val + 1 ≤ M then v ⟨k.val + 1, by omega⟩ 0 0 else 0) +
      (if h : r = 1 then
        (xs ⟨0, by omega⟩).1 * v k 1 0 + (xs ⟨0, by omega⟩).2 * v k 0 0 else 0) := by
  unfold leftOp
  simp only [bar_add_apply]
  have h3 : (if 1 ≤ r ∧ r ≤ 2 * n - 1 then prod2 xs • shiftL2n M (2 * n - 1 - r) v else 0)
      k 1 0 = 0 := by
    by_cases h : 1 ≤ r ∧ r ≤ 2 * n - 1
    · simp [h, bar_smul_apply, shiftL2n_apply]
    · simp [h]
  rw [h3, add_zero]
  congr 1
  · by_cases hr : r = 0
    · by_cases hk : k.val + 1 ≤ M
      · simp [hr, hk, shiftL2_apply]
      · simp [hr, hk, shiftL2_apply]
    · simp [hr]
  · by_cases hr : r = 1
    · simp [hr, bar_add_apply, bar_smul_apply, mulLE_apply]
    · simp [hr]

lemma leftOp_11 (n M r : ℕ) (xs : Fin r → ℂ × ℂ) (v : BarCar M) (k : Fin (M + 1)) :
    leftOp n M r xs v k 1 1 =
      (if h : r = 0 ∧ k.val + 1 ≤ M then v ⟨k.val + 1, by omega⟩ 0 1 else 0) +
      (if h : r = 1 then
        (xs ⟨0, by omega⟩).1 * v k 1 1 + (xs ⟨0, by omega⟩).2 * v k 0 1 else 0) := by
  unfold leftOp
  simp only [bar_add_apply]
  have h3 : (if 1 ≤ r ∧ r ≤ 2 * n - 1 then prod2 xs • shiftL2n M (2 * n - 1 - r) v else 0)
      k 1 1 = 0 := by
    by_cases h : 1 ≤ r ∧ r ≤ 2 * n - 1
    · simp [h, bar_smul_apply, shiftL2n_apply]
    · simp [h]
  rw [h3, add_zero]
  congr 1
  · by_cases hr : r = 0
    · by_cases hk : k.val + 1 ≤ M
      · simp [hr, hk, shiftL2_apply]
      · simp [hr, hk, shiftL2_apply]
    · simp [hr]
  · by_cases hr : r = 1
    · simp [hr, bar_add_apply, bar_smul_apply, mulLE_apply]
    · simp [hr]

lemma rightOp_00 (n M s : ℕ) (v : BarCar M) (ys : Fin s → ℂ × ℂ) (k : Fin (M + 1)) :
    rightOp n M s v ys k 0 0 =
      (if h : s = 1 then (ys ⟨0, by omega⟩).1 * (-1 : ℂ) ^ k.val * v k 0 0 else 0) +
      (if h : 1 ≤ s ∧ s ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - s) ≤ M then
        prod2 ys * (-1 : ℂ) ^ (k.val + (2 * n - 1 - s)) *
          v ⟨k.val + (2 * n - 1 - s), by omega⟩ 0 1 else 0) := by
  unfold rightOp
  simp only [bar_add_apply]
  have h0 : (if s = 0 then shiftR2 M v else 0) k 0 0 = 0 := by
    by_cases hs : s = 0
    · simp [hs, shiftR2_apply]
    · simp [hs]
  rw [h0, zero_add]
  congr 1
  · by_cases hs : s = 1
    · simp [hs, bar_add_apply, bar_smul_apply, mulR1_apply, mulRE_apply]; ring
    · simp [hs]
  · by_cases h1 : 1 ≤ s ∧ s ≤ 2 * n - 1
    · by_cases h2 : k.val + (2 * n - 1 - s) ≤ M
      · simp [h1, h2, bar_smul_apply, shiftR2n_apply]; ring
      · simp [h1, h2, bar_smul_apply, shiftR2n_apply]
    · have h12 : ¬(1 ≤ s ∧ s ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - s) ≤ M) := fun h =>
        h1 ⟨h.1, h.2.1⟩
      simp [h1, h12]

lemma rightOp_10 (n M s : ℕ) (v : BarCar M) (ys : Fin s → ℂ × ℂ) (k : Fin (M + 1)) :
    rightOp n M s v ys k 1 0 =
      (if h : s = 1 then (ys ⟨0, by omega⟩).1 * (-1 : ℂ) ^ k.val * v k 1 0 else 0) +
      (if h : 1 ≤ s ∧ s ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - s) ≤ M then
        prod2 ys * (-1 : ℂ) ^ (k.val + (2 * n - 1 - s)) *
          v ⟨k.val + (2 * n - 1 - s), by omega⟩ 1 1 else 0) := by
  unfold rightOp
  simp only [bar_add_apply]
  have h0 : (if s = 0 then shiftR2 M v else 0) k 1 0 = 0 := by
    by_cases hs : s = 0
    · simp [hs, shiftR2_apply]
    · simp [hs]
  rw [h0, zero_add]
  congr 1
  · by_cases hs : s = 1
    · simp [hs, bar_add_apply, bar_smul_apply, mulR1_apply, mulRE_apply]; ring
    · simp [hs]
  · by_cases h1 : 1 ≤ s ∧ s ≤ 2 * n - 1
    · by_cases h2 : k.val + (2 * n - 1 - s) ≤ M
      · simp [h1, h2, bar_smul_apply, shiftR2n_apply]; ring
      · simp [h1, h2, bar_smul_apply, shiftR2n_apply]
    · have h12 : ¬(1 ≤ s ∧ s ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - s) ≤ M) := fun h =>
        h1 ⟨h.1, h.2.1⟩
      simp [h1, h12]

lemma rightOp_01 (n M s : ℕ) (v : BarCar M) (ys : Fin s → ℂ × ℂ) (k : Fin (M + 1)) :
    rightOp n M s v ys k 0 1 =
      (if h : s = 0 ∧ k.val + 1 ≤ M then
        (-1 : ℂ) ^ (k.val + 1) * v ⟨k.val + 1, by omega⟩ 0 0 else 0) +
      (if h : s = 1 then
        (ys ⟨0, by omega⟩).1 * (-1 : ℂ) ^ k.val * v k 0 1 +
        (ys ⟨0, by omega⟩).2 * (-1 : ℂ) ^ k.val * v k 0 0 else 0) := by
  unfold rightOp
  simp only [bar_add_apply]
  have h3 : (if 1 ≤ s ∧ s ≤ 2 * n - 1 then prod2 ys • shiftR2n M (2 * n - 1 - s) v else 0)
      k 0 1 = 0 := by
    by_cases h : 1 ≤ s ∧ s ≤ 2 * n - 1
    · simp [h, bar_smul_apply, shiftR2n_apply]
    · simp [h]
  rw [h3, add_zero]
  congr 1
  · by_cases hs : s = 0
    · by_cases hk : k.val + 1 ≤ M
      · simp [hs, hk, shiftR2_apply]
      · simp [hs, hk, shiftR2_apply]
    · simp [hs]
  · by_cases hs : s = 1
    · simp [hs, bar_add_apply, bar_smul_apply, mulR1_apply, mulRE_apply]; ring
    · simp [hs]

lemma rightOp_11 (n M s : ℕ) (v : BarCar M) (ys : Fin s → ℂ × ℂ) (k : Fin (M + 1)) :
    rightOp n M s v ys k 1 1 =
      (if h : s = 0 ∧ k.val + 1 ≤ M then
        (-1 : ℂ) ^ (k.val + 1) * v ⟨k.val + 1, by omega⟩ 1 0 else 0) +
      (if h : s = 1 then
        (ys ⟨0, by omega⟩).1 * (-1 : ℂ) ^ k.val * v k 1 1 +
        (ys ⟨0, by omega⟩).2 * (-1 : ℂ) ^ k.val * v k 1 0 else 0) := by
  unfold rightOp
  simp only [bar_add_apply]
  have h3 : (if 1 ≤ s ∧ s ≤ 2 * n - 1 then prod2 ys • shiftR2n M (2 * n - 1 - s) v else 0)
      k 1 1 = 0 := by
    by_cases h : 1 ≤ s ∧ s ≤ 2 * n - 1
    · simp [h, bar_smul_apply, shiftR2n_apply]
    · simp [h]
  rw [h3, add_zero]
  congr 1
  · by_cases hs : s = 0
    · by_cases hk : k.val + 1 ≤ M
      · simp [hs, hk, shiftR2_apply]
      · simp [hs, hk, shiftR2_apply]
    · simp [hs]
  · by_cases hs : s = 1
    · simp [hs, bar_add_apply, bar_smul_apply, mulR1_apply, mulRE_apply]; ring
    · simp [hs]

/-! #### The augmentation morphism `epsHom : truncBar (2n - 2) → stdDiag` -/

def eps0L (n : ℕ) : BarCar (2 * n - 2) →ₗ[ℂ] (ℂ × ℂ) where
  toFun v := (v 0 0 0, v 0 0 1 + v 0 1 0)
  map_add' _ _ := by ext; simp [bar_add_apply]; simp [bar_add_apply]; ring
  map_smul' _ _ := by ext; simp [bar_smul_apply]; simp [bar_smul_apply]; ring

def eps2nL (n r s : ℕ) (_h : r + s ≤ 2 * n - 2) : BarCar (2 * n - 2) →ₗ[ℂ] (ℂ × ℂ) where
  toFun v := ((-1 : ℂ) ^ s * v ⟨2 * n - 2 - (r + s), by omega⟩ 1 1, 0)
  map_add' _ _ := by ext <;> simp [bar_add_apply, mul_add]
  map_smul' _ _ := by ext; simp [bar_smul_apply]; ring; simp

def epsMap (n r s : ℕ) :
    MultilinearMap ℂ (fun _ : Fin r => ℂ × ℂ)
      (BarCar (2 * n - 2) →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => ℂ × ℂ) (ℂ × ℂ)) :=
  (if r = 0 ∧ s = 0 then mkProdMap r s (eps0L n) else 0) +
  (if h : r + s ≤ 2 * n - 2 then mkProdMap r s (eps2nL n r s h) else 0)

lemma epsMap_fst (n r s : ℕ) (xs : Fin r → ℂ × ℂ) (v : BarCar (2 * n - 2)) (ys : Fin s → ℂ × ℂ) :
    (epsMap n r s xs v ys).1 =
      (if r = 0 ∧ s = 0 then v 0 0 0 else 0) +
      (if _h : r + s ≤ 2 * n - 2 then
        (-1 : ℂ) ^ s * prod2 xs * prod2 ys * v ⟨2 * n - 2 - (r + s), by omega⟩ 1 1 else 0) := by
  simp only [epsMap, add_apply, LinearMap.add_apply, Prod.fst_add]
  congr 1
  · by_cases h : r = 0 ∧ s = 0
    · rcases h with ⟨rfl, rfl⟩; simp [eps0L, prod2_zero]
    · simp [h]
  · by_cases h : r + s ≤ 2 * n - 2
    · simp [h, eps2nL]; ring
    · simp [h]

lemma epsMap_snd (n r s : ℕ) (xs : Fin r → ℂ × ℂ) (v : BarCar (2 * n - 2)) (ys : Fin s → ℂ × ℂ) :
    (epsMap n r s xs v ys).2 =
      if r = 0 ∧ s = 0 then v 0 0 1 + v 0 1 0 else 0 := by
  simp only [epsMap, add_apply, LinearMap.add_apply, Prod.snd_add]
  have h2 : ((if h : r + s ≤ 2 * n - 2 then mkProdMap r s (eps2nL n r s h) else 0) xs v ys).2
      = 0 := by
    by_cases h : r + s ≤ 2 * n - 2 <;> simp [h, eps2nL]
  rw [h2, add_zero]
  by_cases h : r = 0 ∧ s = 0
  · rcases h with ⟨rfl, rfl⟩; simp [eps0L, prod2_zero]
  · simp [h]

private lemma eps_T1_fst {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (v : BarCar (2 * n - 2)) (ys : Fin s → ℂ × ℂ) :
      (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        (stdDiagMu n r1 (s - s1) (finTake r1 xs)
          (epsMap n (r - r1) s1 (finDrop r1 xs) v (finTake s1 ys)) (finDrop s1 ys)).1) =
      (if h : 1 ≤ r then (xs ⟨0, by omega⟩).1 *
        (epsMap n (r - 1) s (finDrop 1 xs) v ys).1 else 0) +
      (if h : 1 ≤ s then
        (epsMap n r (s - 1) xs v (finTake (s - 1) ys)).1 * (ys ⟨s - 1, by omega⟩).1 else 0) +
      (if r + s = 2 * n - 1 then prod2 xs * prod2 ys * (v 0 0 1 + v 0 1 0) else 0) := by
  simp only [stdDiagMu_fst hn, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases hr : 1 ≤ r
      · rw [dif_pos hr, Finset.sum_eq_single 1]
        · rw [Finset.sum_eq_single s]
          · have htake : (finTake 1 xs ⟨0, by omega⟩).1 = (xs ⟨0, by omega⟩).1 := by
              simp [finTake, show 0 < r by omega]
            have hts : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
            rw [dif_pos ⟨rfl, by omega⟩, htake, hts]
          · intro s1 hs1 hne; rw [Finset.mem_range] at hs1
            simp [show s - s1 ≠ 0 by omega]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self s))
        · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg hr]
        refine Finset.sum_eq_zero fun r1 hr1 => Finset.sum_eq_zero fun _ _ => ?_
        rw [Finset.mem_range] at hr1; simp [show r1 ≠ 1 by omega]
    · by_cases hs : 1 ≤ s
      · rw [dif_pos hs, Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single (s - 1)]
          · have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
            have hdy : (finDrop (s - 1) ys ⟨0, by omega⟩).1 =
                (ys ⟨s - 1, by omega⟩).1 := by
              simp [finDrop, show 0 < s by omega]
            simp [show s - (s - 1) = 1 by omega, hdx, hdy]
          · intro s1 hs1 hne; rw [Finset.mem_range] at hs1
            simp [show s - s1 ≠ 1 by omega]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
        · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
      · rw [dif_neg hs]
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun s1 hs1 => ?_
        rw [Finset.mem_range] at hs1; simp [show s - s1 ≠ 1 by omega]
  · have hterm3 : ∀ r1 ∈ Finset.range (r + 1), ∀ s1 ∈ Finset.range (s + 1),
        (if r1 + 1 + (s - s1) = 2 * n then
          prod2 (finTake r1 xs) * prod2 (finDrop s1 ys) *
            (epsMap n (r - r1) s1 (finDrop r1 xs) v (finTake s1 ys)).2 else 0) =
        if r1 = r ∧ s1 = 0 ∧ r + s = 2 * n - 1 then
          prod2 xs * prod2 ys * (v 0 0 1 + v 0 1 0) else 0 := by
      intro r1 hr1 s1 hs1
      rw [Finset.mem_range] at hr1 hs1
      rw [epsMap_snd]
      by_cases hcond : r1 = r ∧ s1 = 0 ∧ r + s = 2 * n - 1
      · rcases hcond with ⟨hr1eq, hs1eq, hrs⟩
        subst r1; subst s1
        have htx : finTake r xs = xs := funext fun i => by simp [finTake, i.isLt]
        have hdy : finDrop 0 ys = ys := funext fun i => by simp [finDrop]
        rw [if_pos (by omega : r + 1 + (s - 0) = 2 * n),
            if_pos (by omega : r - r = 0 ∧ (0 : ℕ) = 0), if_pos ⟨rfl, rfl, hrs⟩, htx, hdy]
      · rw [if_neg hcond]
        by_cases h1 : r1 + 1 + (s - s1) = 2 * n
        · rw [if_pos h1]
          have h2 : ¬(r - r1 = 0 ∧ s1 = 0) := by omega
          simp [h2]
        · rw [if_neg h1]
    rw [Finset.sum_congr rfl fun r1 hr1 => Finset.sum_congr rfl fun s1 hs1 =>
          hterm3 r1 hr1 s1 hs1]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro s1 _ hne; simp [hne]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos s))
    · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self r))


private lemma eps_T2L_fst {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (v : BarCar (2 * n - 2)) (ys : Fin s → ℂ × ℂ) :
      (∑ r1 ∈ Finset.range (r + 1),
        (epsMap n r1 s (fun i => -finTake r1 xs i)
          (leftOp n (2 * n - 2) (r - r1) (finDrop r1 xs) v) ys).1) =
      (if s = 0 then leftOp n (2 * n - 2) r xs v 0 0 0 else 0) +
      (if h : 1 ≤ r + s ∧ r + s ≤ 2 * n - 2 then
        (-1 : ℂ) ^ (r + s) * prod2 xs * prod2 ys *
          v ⟨2 * n - 1 - (r + s), by omega⟩ 0 1 else 0) +
      (if h : 1 ≤ r ∧ r + s ≤ 2 * n - 1 then
        (-1 : ℂ) ^ (r + s - 1) * prod2 (finTake (r - 1) xs) * prod2 ys *
          ((xs ⟨r - 1, by omega⟩).1 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 +
           (xs ⟨r - 1, by omega⟩).2 * v ⟨2 * n - 1 - (r + s), by omega⟩ 0 1) else 0) := by
  simp only [epsMap_fst, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  · rw [Finset.sum_eq_single 0]
    · have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
      simp [hdx]
    · intro r1 _ hne; simp [hne]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
  · have hterm : ∀ r1 ∈ Finset.range (r + 1),
        (if h : r1 + s ≤ 2 * n - 2 then
          (-1 : ℂ) ^ s * prod2 (fun i => -finTake r1 xs i) * prod2 ys *
            leftOp n (2 * n - 2) (r - r1) (finDrop r1 xs) v
              ⟨2 * n - 2 - (r1 + s), by omega⟩ 1 1 else 0) =
        (if h : r1 = r ∧ 1 ≤ r + s ∧ r + s ≤ 2 * n - 2 then
          (-1 : ℂ) ^ (r + s) * prod2 xs * prod2 ys *
            v ⟨2 * n - 1 - (r + s), by omega⟩ 0 1 else 0) +
        (if h : 1 ≤ r ∧ r1 = r - 1 ∧ r + s ≤ 2 * n - 1 then
          (-1 : ℂ) ^ (r + s - 1) * prod2 (finTake (r - 1) xs) * prod2 ys *
            ((xs ⟨r - 1, by omega⟩).1 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 +
             (xs ⟨r - 1, by omega⟩).2 * v ⟨2 * n - 1 - (r + s), by omega⟩ 0 1) else 0) := by
      intro r1 hr1
      rw [Finset.mem_range] at hr1
      by_cases hle : r1 + s ≤ 2 * n - 2
      · rw [dif_pos hle, leftOp_11, prod2_neg]
        by_cases hr1r : r1 = r
        · subst r1
          have htx : finTake r xs = xs := funext fun i => by simp [finTake, i.isLt]
          have hnot : ¬(1 ≤ r ∧ r = r - 1 ∧ r + s ≤ 2 * n - 1) := by omega
          rw [dif_neg hnot, add_zero, htx]
          by_cases hpos : 1 ≤ r + s
          · have hc1 : r = r ∧ 1 ≤ r + s ∧ r + s ≤ 2 * n - 2 := ⟨rfl, hpos, hle⟩
            have hk1 : r - r = 0 ∧ 2 * n - 2 - (r + s) + 1 ≤ 2 * n - 2 := by omega
            have hidx : (⟨2 * n - 2 - (r + s) + 1, by omega⟩ : Fin (2 * n - 2 + 1)) =
                ⟨2 * n - 1 - (r + s), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [dif_pos hc1, dif_pos hk1, dif_neg (by omega : r - r ≠ 1), add_zero]
            dsimp only; rw [hidx, pow_add]
            ring
          · have hc1 : ¬(r = r ∧ 1 ≤ r + s ∧ r + s ≤ 2 * n - 2) := by omega
            have hk1 : ¬(r - r = 0 ∧ 2 * n - 2 - (r + s) + 1 ≤ 2 * n - 2) := by omega
            rw [dif_neg hc1, dif_neg hk1, dif_neg (by omega : r - r ≠ 1), add_zero, mul_zero]
        · by_cases hr1p : 1 ≤ r ∧ r1 = r - 1
          · rcases hr1p with ⟨hrpos, rfl⟩
            have hc1 : ¬(r - 1 = r ∧ 1 ≤ r + s ∧ r + s ≤ 2 * n - 2) := by omega
            have hc2 : 1 ≤ r ∧ r - 1 = r - 1 ∧ r + s ≤ 2 * n - 1 := ⟨hrpos, rfl, by omega⟩
            have hidx : (⟨2 * n - 2 - (r - 1 + s), by omega⟩ : Fin (2 * n - 2 + 1)) =
                ⟨2 * n - 1 - (r + s), by omega⟩ := Fin.ext (by dsimp; omega)
            have hdrop : finDrop (r - 1) xs ⟨0, by omega⟩ = xs ⟨r - 1, by omega⟩ := by
              simp [finDrop, show 0 < r by omega]
            rw [dif_neg hc1, zero_add, dif_pos hc2,
                dif_neg (by omega : ¬(r - (r - 1) = 0 ∧ _)), zero_add,
                dif_pos (by omega : r - (r - 1) = 1), hidx, hdrop]
            rw [show r + s - 1 = s + (r - 1) by omega, pow_add]
            ring
          · have hc1 : ¬(r1 = r ∧ 1 ≤ r + s ∧ r + s ≤ 2 * n - 2) := fun h => hr1r h.1
            have hc2 : ¬(1 ≤ r ∧ r1 = r - 1 ∧ r + s ≤ 2 * n - 1) := fun h =>
              hr1p ⟨h.1, h.2.1⟩
            rw [dif_neg hc1, dif_neg hc2, add_zero,
                dif_neg (by omega : ¬(r - r1 = 0 ∧ _)),
                dif_neg (by omega : r - r1 ≠ 1), add_zero, mul_zero]
      · rw [dif_neg hle,
            dif_neg (by omega : ¬(r1 = r ∧ 1 ≤ r + s ∧ r + s ≤ 2 * n - 2)),
            dif_neg (by omega : ¬(1 ≤ r ∧ r1 = r - 1 ∧ r + s ≤ 2 * n - 1)), add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single r]
      · simp
      · intro r1 _ hne; simp [hne]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self r))
    · by_cases hr : 1 ≤ r
      · rw [Finset.sum_eq_single (r - 1)]
        · simp [hr]
        · intro r1 _ hne; simp [hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega : ¬(1 ≤ r ∧ r + s ≤ 2 * n - 1))]
        refine Finset.sum_eq_zero fun _ _ => ?_; simp [hr]


private lemma eps_T2R_fst {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (v : BarCar (2 * n - 2)) (ys : Fin s → ℂ × ℂ) :
      (∑ s1 ∈ Finset.range (s + 1),
        (epsMap n r (s - s1) (fun i => -xs i)
          (rightOp n (2 * n - 2) s1 v (finTake s1 ys)) (finDrop s1 ys)).1) =
      (if r = 0 then rightOp n (2 * n - 2) s v ys 0 0 0 else 0) +
      (if h : 1 ≤ r + s ∧ r + s ≤ 2 * n - 2 then
        -prod2 xs * prod2 ys * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0 else 0) +
      (if h : 1 ≤ s ∧ r + s ≤ 2 * n - 1 then
        prod2 xs * prod2 (finDrop 1 ys) *
          ((ys ⟨0, by omega⟩).1 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 +
           (ys ⟨0, by omega⟩).2 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0) else 0) := by
  simp only [epsMap_fst, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  · rw [Finset.sum_eq_single s]
    · have hts : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
      simp [hts]
    · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; simp [show s - s1 ≠ 0 by omega]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self s))
  · have hterm : ∀ s1 ∈ Finset.range (s + 1),
        (if h : r + (s - s1) ≤ 2 * n - 2 then
          (-1 : ℂ) ^ (s - s1) * prod2 (fun i => -xs i) * prod2 (finDrop s1 ys) *
            rightOp n (2 * n - 2) s1 v (finTake s1 ys)
              ⟨2 * n - 2 - (r + (s - s1)), by omega⟩ 1 1 else 0) =
        (if h : s1 = 0 ∧ 1 ≤ r + s ∧ r + s ≤ 2 * n - 2 then
          -prod2 xs * prod2 ys * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0 else 0) +
        (if h : 1 ≤ s ∧ s1 = 1 ∧ r + s ≤ 2 * n - 1 then
          prod2 xs * prod2 (finDrop 1 ys) *
            ((ys ⟨0, by omega⟩).1 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 +
             (ys ⟨0, by omega⟩).2 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0) else 0) := by
      intro s1 hs1
      rw [Finset.mem_range] at hs1
      by_cases hle : r + (s - s1) ≤ 2 * n - 2
      · rw [dif_pos hle, rightOp_11, prod2_neg]
        by_cases hs10 : s1 = 0
        · subst hs10
          have hdy : finDrop 0 ys = ys := funext fun i => by simp [finDrop]
          rw [dif_neg (by omega : ¬(1 ≤ s ∧ (0 : ℕ) = 1 ∧ r + s ≤ 2 * n - 1)), add_zero, hdy]
          by_cases hpos : 1 ≤ r + s
          · have hc1 : 0 = 0 ∧ 1 ≤ r + s ∧ r + s ≤ 2 * n - 2 := ⟨rfl, hpos, by omega⟩
            have hk1 : (0 : ℕ) = 0 ∧ 2 * n - 2 - (r + (s - 0)) + 1 ≤ 2 * n - 2 := by omega
            have hidx : (⟨2 * n - 2 - (r + (s - 0)) + 1, by omega⟩ : Fin (2 * n - 2 + 1)) =
                ⟨2 * n - 1 - (r + s), by omega⟩ := Fin.ext (by dsimp; omega)
            have hsign : (-1 : ℂ) ^ (s - 0) * (-1 : ℂ) ^ r *
                (-1 : ℂ) ^ (2 * n - 2 - (r + (s - 0)) + 1) = -1 := by
              rw [← pow_add, ← pow_add,
                  pow_neg_one_parity (s - 0 + r + (2 * n - 2 - (r + (s - 0)) + 1)) 1
                    (by omega)]
              norm_num
            rw [dif_pos hc1, dif_pos hk1, dif_neg (by omega : (0 : ℕ) ≠ 1), add_zero]
            dsimp only; rw [hidx]
            calc (-1 : ℂ) ^ (s - 0) * ((-1 : ℂ) ^ r * prod2 xs) * prod2 ys *
                  ((-1 : ℂ) ^ (2 * n - 2 - (r + (s - 0)) + 1) *
                    v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0)
                = ((-1 : ℂ) ^ (s - 0) * (-1 : ℂ) ^ r *
                    (-1 : ℂ) ^ (2 * n - 2 - (r + (s - 0)) + 1)) *
                  (prod2 xs * prod2 ys * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0) := by ring
              _ = _ := by rw [hsign]; ring
          · rw [dif_neg (by omega : ¬((0 : ℕ) = 0 ∧ 1 ≤ r + s ∧ r + s ≤ 2 * n - 2)),
                dif_neg (by omega : ¬((0 : ℕ) = 0 ∧ 2 * n - 2 - (r + (s - 0)) + 1 ≤ 2 * n - 2)),
                dif_neg (by omega : (0 : ℕ) ≠ 1), add_zero, mul_zero]
        · by_cases hs11 : s1 = 1
          · subst hs11
            have hspos : 1 ≤ s := by omega
            have hc2 : 1 ≤ s ∧ (1 : ℕ) = 1 ∧ r + s ≤ 2 * n - 1 := ⟨hspos, rfl, by omega⟩
            have hidx : (⟨2 * n - 2 - (r + (s - 1)), by omega⟩ : Fin (2 * n - 2 + 1)) =
                ⟨2 * n - 1 - (r + s), by omega⟩ := Fin.ext (by dsimp; omega)
            have htake : finTake 1 ys ⟨0, by omega⟩ = ys ⟨0, by omega⟩ := by
              simp [finTake, show 0 < s by omega]
            have hsign : (-1 : ℂ) ^ (s - 1) * (-1 : ℂ) ^ r *
                (-1 : ℂ) ^ (2 * n - 2 - (r + (s - 1))) = 1 := by
              rw [← pow_add, ← pow_add,
                  pow_neg_one_parity (s - 1 + r + (2 * n - 2 - (r + (s - 1)))) 0 (by omega)]
              norm_num
            rw [dif_neg (by omega : ¬((1 : ℕ) = 0 ∧ _)), zero_add, dif_pos hc2,
                dif_neg (by omega : ¬((1 : ℕ) = 0 ∧ _)), zero_add, dif_pos rfl]
            dsimp only; rw [hidx, htake]
            calc (-1 : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ r * prod2 xs) * prod2 (finDrop 1 ys) *
                  ((ys ⟨0, by omega⟩).1 * (-1 : ℂ) ^ (2 * n - 2 - (r + (s - 1))) *
                    v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 +
                   (ys ⟨0, by omega⟩).2 * (-1 : ℂ) ^ (2 * n - 2 - (r + (s - 1))) *
                    v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0)
                = ((-1 : ℂ) ^ (s - 1) * (-1 : ℂ) ^ r *
                    (-1 : ℂ) ^ (2 * n - 2 - (r + (s - 1)))) *
                  (prod2 xs * prod2 (finDrop 1 ys) *
                    ((ys ⟨0, by omega⟩).1 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 +
                     (ys ⟨0, by omega⟩).2 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0)) := by ring
              _ = _ := by rw [hsign, one_mul]
          · rw [dif_neg (by omega : ¬(s1 = 0 ∧ _)),
                dif_neg (by omega : ¬(1 ≤ s ∧ s1 = 1 ∧ _)), add_zero,
                dif_neg (by omega : ¬(s1 = 0 ∧ _)),
                dif_neg (by omega : s1 ≠ 1), add_zero, mul_zero]
      · rw [dif_neg hle,
            dif_neg (by omega : ¬(s1 = 0 ∧ 1 ≤ r + s ∧ r + s ≤ 2 * n - 2)),
            dif_neg (by omega : ¬(1 ≤ s ∧ s1 = 1 ∧ r + s ≤ 2 * n - 1)), add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro s1 _ hne; simp [hne]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos s))
    · by_cases hs : 1 ≤ s
      · rw [Finset.sum_eq_single 1]
        · simp [hs]
        · intro s1 _ hne; simp [hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega : ¬(1 ≤ s ∧ r + s ≤ 2 * n - 1))]
        refine Finset.sum_eq_zero fun _ _ => ?_; simp [hs]


private lemma eps_T3_fst {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (v : BarCar (2 * n - 2)) (ys : Fin s → ℂ × ℂ) :
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        (epsMap n (r - j + 1) s
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v ys).1) =
      if h : 1 ≤ r ∧ r + s ≤ 2 * n - 1 then
        (-1 : ℂ) ^ s * prod2 ys * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 *
          ((xs ⟨0, by omega⟩).1 * prod2 (finDrop 1 xs) -
           (-1 : ℂ) ^ (r - 1) * (xs ⟨r - 1, by omega⟩).1 * prod2 (finTake (r - 1) xs))
      else 0 := by
  have hstep : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Icc 1 (r - i),
      (epsMap n (r - j + 1) s
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v ys).1 =
      if h : r - j + 1 + s ≤ 2 * n - 2 then
        (-1 : ℂ) ^ s * prod2 ys *
          v ⟨2 * n - 2 - (r - j + 1 + s), by omega⟩ 1 1 *
          prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs)
      else 0 := by
    intro i _ j _
    rw [epsMap_fst, if_neg (by omega : ¬(r - j + 1 = 0 ∧ s = 0)), zero_add]
    by_cases h : r - j + 1 + s ≤ 2 * n - 2
    · rw [dif_pos h, dif_pos h]; ring
    · rw [dif_neg h, dif_neg h]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hstep i hi j hj]
  have hne2 : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Icc 1 (r - i), j ≠ 2 →
      prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) = 0 := by
    intro i hi j hj hj2
    rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
    by_cases hj2n : j = 2 * n
    · rw [stdM_eq_two_mul hn hj2n]; exact prod2_insert_zero_snd i j (by omega) hj.1 _ xs
    · rw [stdM_apply_ne hj2 hj2n]; exact prod2_insert_zero_snd i j (by omega) hj.1 0 xs
  by_cases h : 1 ≤ r ∧ r + s ≤ 2 * n - 1
  · rw [dif_pos h]
    have hpull : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Icc 1 (r - i),
        (if hh : r - j + 1 + s ≤ 2 * n - 2 then
          (-1 : ℂ) ^ s * prod2 ys * v ⟨2 * n - 2 - (r - j + 1 + s), by omega⟩ 1 1 *
            prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs)
         else 0) =
        ((-1 : ℂ) ^ s * prod2 ys * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1) *
        (if True then
          prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) else 0) := by
      intro i hi j hj
      by_cases hj2 : j = 2
      · subst hj2
        have hle : r - 2 + 1 + s ≤ 2 * n - 2 := by
          rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj; omega
        have hidx : (⟨2 * n - 2 - (r - 2 + 1 + s), by omega⟩ : Fin (2 * n - 2 + 1)) =
            ⟨2 * n - 1 - (r + s), by omega⟩ := by
          rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj; exact Fin.ext (by dsimp; omega)
        rw [dif_pos hle, if_pos trivial, hidx]
      · rw [hne2 i hi j hj hj2]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpull i hi j hj]
    simp only [← Finset.mul_sum]
    rw [sum_prod2_insert_stdM_ite hn (fun _ => True) xs, dif_pos ⟨h.1, trivial⟩]
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    by_cases hj2 : j = 2
    · subst hj2
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      rw [dif_neg (by omega : ¬(r - 2 + 1 + s ≤ 2 * n - 2))]
    · rw [hne2 i hi j hj hj2]; split_ifs <;> ring


private lemma eps_T4_fst {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (v : BarCar (2 * n - 2)) (ys : Fin s → ℂ × ℂ) :
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        (epsMap n r (s - j + 1) (fun t => -xs t) (-(barParity (2 * n - 2) v))
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)).1) =
      if h : 1 ≤ s ∧ r + s ≤ 2 * n - 1 then
        -prod2 xs * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 *
          ((ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) -
           (-1 : ℂ) ^ (s - 1) * (ys ⟨s - 1, by omega⟩).1 * prod2 (finTake (s - 1) ys))
      else 0 := by
  have hstep : ∀ i ∈ Finset.range s, ∀ j ∈ Finset.Icc 1 (s - i),
      (epsMap n r (s - j + 1) (fun t => -xs t) (-(barParity (2 * n - 2) v))
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)).1 =
      if h : r + (s - j + 1) ≤ 2 * n - 2 then
        (-prod2 xs * v ⟨2 * n - 2 - (r + (s - j + 1)), by omega⟩ 1 1) *
        prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)
      else 0 := by
    intro i _ j _
    rw [epsMap_fst, if_neg (by omega : ¬(r = 0 ∧ s - j + 1 = 0)), zero_add]
    by_cases h : r + (s - j + 1) ≤ 2 * n - 2
    · rw [dif_pos h, dif_pos h, prod2_neg, Pi.neg_apply, mat2_neg_apply, barParity_apply]
      dsimp only
      have hsign : (-1 : ℂ) ^ (s - j + 1) * (-1 : ℂ) ^ r *
          (-1 : ℂ) ^ (2 * n - 2 - (r + (s - j + 1))) = 1 := by
        rw [← pow_add, ← pow_add,
            pow_neg_one_parity (s - j + 1 + r + (2 * n - 2 - (r + (s - j + 1)))) 0
              (by omega)]
        norm_num
      calc (-1 : ℂ) ^ (s - j + 1) * ((-1 : ℂ) ^ r * prod2 xs) *
            prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) *
            -((-1 : ℂ) ^ (2 * n - 2 - (r + (s - j + 1))) *
              v ⟨2 * n - 2 - (r + (s - j + 1)), by omega⟩ 1 1)
          = -(((-1 : ℂ) ^ (s - j + 1) * (-1 : ℂ) ^ r *
              (-1 : ℂ) ^ (2 * n - 2 - (r + (s - j + 1)))) *
            (prod2 xs * v ⟨2 * n - 2 - (r + (s - j + 1)), by omega⟩ 1 1 *
              prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys))) := by ring
        _ = _ := by rw [hsign, one_mul]; ring
    · rw [dif_neg h, dif_neg h]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hstep i hi j hj]
  have hne2 : ∀ i ∈ Finset.range s, ∀ j ∈ Finset.Icc 1 (s - i), j ≠ 2 →
      prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) = 0 := by
    intro i hi j hj hj2
    rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
    by_cases hj2n : j = 2 * n
    · rw [stdM_eq_two_mul hn hj2n]; exact prod2_insert_zero_snd i j (by omega) hj.1 _ ys
    · rw [stdM_apply_ne hj2 hj2n]; exact prod2_insert_zero_snd i j (by omega) hj.1 0 ys
  by_cases h : 1 ≤ s ∧ r + s ≤ 2 * n - 1
  · rw [dif_pos h]
    have hpull : ∀ i ∈ Finset.range s, ∀ j ∈ Finset.Icc 1 (s - i),
        (if hh : r + (s - j + 1) ≤ 2 * n - 2 then
          (-prod2 xs * v ⟨2 * n - 2 - (r + (s - j + 1)), by omega⟩ 1 1) *
            prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)
         else 0) =
        (-prod2 xs * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1) *
        (if True then
          prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) else 0) := by
      intro i hi j hj
      by_cases hj2 : j = 2
      · subst hj2
        rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
        have hle : r + (s - 2 + 1) ≤ 2 * n - 2 := by omega
        have hidx : (⟨2 * n - 2 - (r + (s - 2 + 1)), by omega⟩ : Fin (2 * n - 2 + 1)) =
            ⟨2 * n - 1 - (r + s), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [dif_pos hle, if_pos trivial, hidx]
      · rw [hne2 i hi j hj hj2]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hpull i hi j hj]
    simp only [← Finset.mul_sum]
    rw [sum_prod2_insert_stdM_ite hn (fun _ => True) ys, dif_pos ⟨h.1, trivial⟩]
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    by_cases hj2 : j = 2
    · subst hj2
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      rw [dif_neg (by omega : ¬(r + (s - 2 + 1) ≤ 2 * n - 2))]
    · rw [hne2 i hi j hj hj2]; split_ifs <;> ring


private lemma eps_closed_fst {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (v : BarCar (2 * n - 2)) (ys : Fin s → ℂ × ℂ) :
    ((∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        stdDiagMu n r1 (s - s1) (finTake r1 xs)
          (epsMap n (r - r1) s1 (finDrop r1 xs) v (finTake s1 ys)) (finDrop s1 ys)) -
      ((∑ r1 ∈ Finset.range (r + 1),
        epsMap n r1 s (fun i => -finTake r1 xs i)
          (leftOp n (2 * n - 2) (r - r1) (finDrop r1 xs) v) ys) +
       (∑ s1 ∈ Finset.range (s + 1),
        epsMap n r (s - s1) (fun i => -xs i)
          (rightOp n (2 * n - 2) s1 v (finTake s1 ys)) (finDrop s1 ys))) -
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        epsMap n (r - j + 1) s
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v ys) -
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        epsMap n r (s - j + 1) (fun t => -xs t) (-(barParity (2 * n - 2) v))
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys))).1 = 0 := by
  simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_sum]
  rw [eps_T1_fst hn, eps_T2L_fst hn, eps_T2R_fst hn, eps_T3_fst hn, eps_T4_fst hn]
  -- Combine the 5 simplified expressions!
  by_cases hrs_gt : 2 * n ≤ r + s
  · have h1 : ¬(r + s = 2 * n - 1) := by omega
    have h2 : ¬(1 ≤ r + s ∧ r + s ≤ 2 * n - 2) := by omega
    have h3 : ¬(1 ≤ r ∧ r + s ≤ 2 * n - 1) := by omega
    have h4 : ¬(1 ≤ s ∧ r + s ≤ 2 * n - 1) := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, epsMap_fst]
    have he1 : (if h : 1 ≤ r then (xs ⟨0, by omega⟩).1 *
        ((if r - 1 = 0 ∧ s = 0 then v 0 0 0 else 0) +
         if h2 : r - 1 + s ≤ 2 * n - 2 then
           (-1 : ℂ) ^ s * prod2 (finDrop 1 xs) * prod2 ys *
             v ⟨2 * n - 2 - (r - 1 + s), by omega⟩ 1 1 else 0) else 0) = 0 := by
      split_ifs <;> first | omega | simp
    have he2 : (if h : 1 ≤ s then
        ((if r = 0 ∧ s - 1 = 0 then v 0 0 0 else 0) +
         if h2 : r + (s - 1) ≤ 2 * n - 2 then
           (-1 : ℂ) ^ (s - 1) * prod2 xs * prod2 (finTake (s - 1) ys) *
             v ⟨2 * n - 2 - (r + (s - 1)), by omega⟩ 1 1 else 0) *
        (ys ⟨s - 1, by omega⟩).1 else 0) = 0 := by
      split_ifs <;> first | omega | simp
    have hl0 : (if s = 0 then leftOp n (2 * n - 2) r xs v 0 0 0 else 0) = 0 := by
      by_cases hs : s = 0
      · subst hs; rw [if_pos rfl, leftOp_00]
        rw [dif_neg (by omega), dif_neg (by omega)]; ring
      · rw [if_neg hs]
    have hr0 : (if r = 0 then rightOp n (2 * n - 2) s v ys 0 0 0 else 0) = 0 := by
      by_cases hr : r = 0
      · subst hr; rw [if_pos rfl, rightOp_00]
        rw [dif_neg (by omega), dif_neg (by omega)]; ring
      · rw [if_neg hr]
    rw [he1, he2, hl0, hr0]; ring
  · by_cases hrs0 : r + s = 0
    · have hr0 : r = 0 := by omega
      have hs0 : s = 0 := by omega
      subst hr0; subst hs0
      simp [leftOp_00, rightOp_00, show (0 : ℕ) ≠ 2 * n - 1 by omega]
    · -- 1 ≤ r + s ≤ 2 * n - 1
      have hrs_le : r + s ≤ 2 * n - 1 := by omega
      have hrs_pos : 1 ≤ r + s := by omega
      -- Expand epsMap_fst in T1.1
      have he1 : (if h : 1 ≤ r then (xs ⟨0, by omega⟩).1 *
          (epsMap n (r - 1) s (finDrop 1 xs) v ys).1 else 0) =
          (if h : r = 1 ∧ s = 0 then (xs ⟨0, by omega⟩).1 * v 0 0 0 else 0) +
          (if h : 1 ≤ r then (xs ⟨0, by omega⟩).1 * (-1 : ℂ) ^ s * prod2 (finDrop 1 xs) *
            prod2 ys * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 else 0) := by
        by_cases hr : 1 ≤ r
        · rw [dif_pos hr, dif_pos hr, epsMap_fst,
              dif_pos (by omega : r - 1 + s ≤ 2 * n - 2)]
          have hidx : (⟨2 * n - 2 - (r - 1 + s), by omega⟩ : Fin (2 * n - 2 + 1)) =
              ⟨2 * n - 1 - (r + s), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          by_cases h10 : r = 1 ∧ s = 0
          · rw [dif_pos h10, if_pos (by omega : r - 1 = 0 ∧ s = 0)]; ring
          · rw [dif_neg h10, if_neg (by omega : ¬(r - 1 = 0 ∧ s = 0))]; ring
        · rw [dif_neg hr, dif_neg hr, dif_neg (by omega : ¬(r = 1 ∧ s = 0)), zero_add]
      have he2 : (if h : 1 ≤ s then
          (epsMap n r (s - 1) xs v (finTake (s - 1) ys)).1 * (ys ⟨s - 1, by omega⟩).1 else 0) =
          (if h : r = 0 ∧ s = 1 then v 0 0 0 * (ys ⟨0, by omega⟩).1 else 0) +
          (if h : 1 ≤ s then (-1 : ℂ) ^ (s - 1) * prod2 xs * prod2 (finTake (s - 1) ys) *
            (ys ⟨s - 1, by omega⟩).1 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 else 0) := by
        by_cases hs : 1 ≤ s
        · rw [dif_pos hs, dif_pos hs, epsMap_fst,
              dif_pos (by omega : r + (s - 1) ≤ 2 * n - 2)]
          have hidx : (⟨2 * n - 2 - (r + (s - 1)), by omega⟩ : Fin (2 * n - 2 + 1)) =
              ⟨2 * n - 1 - (r + s), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          by_cases h01 : r = 0 ∧ s = 1
          · rcases h01 with ⟨rfl, rfl⟩; simp; ring
          · rw [dif_neg h01, if_neg (by omega : ¬(r = 0 ∧ s - 1 = 0))]; ring
        · rw [dif_neg hs, dif_neg hs, dif_neg (by omega : ¬(r = 0 ∧ s = 1)), zero_add]
      have hl0 : (if s = 0 then leftOp n (2 * n - 2) r xs v 0 0 0 else 0) =
          (if h : r = 1 ∧ s = 0 then (xs ⟨0, by omega⟩).1 * v 0 0 0 else 0) +
          (if s = 0 then prod2 xs * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0 else 0) := by
        by_cases hs : s = 0
        · subst hs
          rw [if_pos rfl, if_pos rfl, leftOp_00]
          have hle : 1 ≤ r ∧ r ≤ 2 * n - 1 ∧ (0 : Fin (2 * n - 2 + 1)).val + (2 * n - 1 - r) ≤
              2 * n - 2 := by simp; omega
          have hidx : (⟨(0 : Fin (2 * n - 2 + 1)).val + (2 * n - 1 - r), by omega⟩ :
              Fin (2 * n - 2 + 1)) = ⟨2 * n - 1 - (r + 0), by omega⟩ := Fin.ext (by simp)
          rw [dif_pos hle, hidx]
          by_cases hr1 : r = 1
          · simp [hr1]
          · simp [hr1]
        · rw [if_neg hs, if_neg hs, dif_neg (by omega : ¬(r = 1 ∧ s = 0)), zero_add]
      have hr0 : (if r = 0 then rightOp n (2 * n - 2) s v ys 0 0 0 else 0) =
          (if h : r = 0 ∧ s = 1 then (ys ⟨0, by omega⟩).1 * v 0 0 0 else 0) +
          (if r = 0 then (-1 : ℂ) ^ (2 * n - 1 - s) * prod2 ys *
            v ⟨2 * n - 1 - (r + s), by omega⟩ 0 1 else 0) := by
        by_cases hr : r = 0
        · subst hr
          rw [if_pos rfl, if_pos rfl, rightOp_00]
          have hle : 1 ≤ s ∧ s ≤ 2 * n - 1 ∧ (0 : Fin (2 * n - 2 + 1)).val + (2 * n - 1 - s) ≤
              2 * n - 2 := by simp; omega
          have hidx : (⟨(0 : Fin (2 * n - 2 + 1)).val + (2 * n - 1 - s), by omega⟩ :
              Fin (2 * n - 2 + 1)) = ⟨2 * n - 1 - (0 + s), by omega⟩ := Fin.ext (by simp)
          rw [dif_pos hle, hidx]
          by_cases hs1 : s = 1
          · rw [dif_pos hs1, dif_pos ⟨rfl, hs1⟩]; simp only [Fin.val_zero, pow_zero, zero_add]; ring
          · rw [dif_neg hs1, dif_neg (by omega : ¬((0 : ℕ) = 0 ∧ s = 1))]
            simp only [Fin.val_zero, zero_add]; ring
        · rw [if_neg hr, if_neg hr, dif_neg (by omega : ¬(r = 0 ∧ s = 1)), zero_add]
      rw [he1, he2, hl0, hr0]
      clear he1 he2 hl0 hr0
      -- Now split on r = 0 vs r ≥ 1, s = 0 vs s ≥ 1, and r + s = 2n - 1 vs ≤ 2n - 2
      by_cases hr : 1 ≤ r <;> by_cases hs : 1 ≤ s
      · have hrne : r ≠ 0 := by omega
        have hsne : s ≠ 0 := by omega
        have hpx : prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).2 = prod2 xs :=
          prod2_take_pred_mul hr xs
        have hpy : (ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys) = prod2 ys :=
          prod2_drop1_mul hs ys
        have hp1 : (-1 : ℂ) ^ (r + s - 1) = (-1 : ℂ) ^ s * (-1 : ℂ) ^ (r - 1) := by
          rw [← pow_add, show s + (r - 1) = r + s - 1 by omega]
        have hp2 : (-1 : ℂ) ^ (r + s) = -((-1 : ℂ) ^ (r + s - 1)) := by
          conv_lhs => rw [show r + s = (r + s - 1) + 1 by omega, pow_succ]
          ring
        by_cases htop : r + s = 2 * n - 1
        · have hidx0 : (⟨2 * n - 1 - (2 * n - 1), by omega⟩ : Fin (2 * n - 2 + 1)) = 0 :=
            Fin.ext (by simp)
          have hp3 : (-1 : ℂ) ^ (r + s - 1) = 1 := by
            rw [pow_neg_one_parity (r + s - 1) 0 (by omega)]; norm_num
          have hle0 : 2 * n - 1 ≤ 2 * n - 1 := le_rfl
          have hnot0 : ¬(1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 2) := by omega
          simp only [htop, hidx0, hle0, hnot0, hr, hs, hrne, hsne, and_false, false_and,
            true_and, ↓reduceIte, ↓reduceDIte]
          rw [show (-1 : ℂ) ^ (2 * n - 1 - 1) = 1 from by
                rw [pow_neg_one_parity (2 * n - 1 - 1) 0 (by omega)]; norm_num,
              show 1 * prod2 (finTake (r - 1) xs) * prod2 ys *
                ((xs ⟨r - 1, by omega⟩).1 * v 0 1 1 + (xs ⟨r - 1, by omega⟩).2 * v 0 0 1) =
                prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).1 * prod2 ys * v 0 1 1 +
                (prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).2) * prod2 ys * v 0 0 1
                by ring, hpx,
              show prod2 xs * prod2 (finDrop 1 ys) *
                ((ys ⟨0, by omega⟩).1 * v 0 1 1 + (ys ⟨0, by omega⟩).2 * v 0 1 0) =
                prod2 xs * (ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) * v 0 1 1 +
                prod2 xs * ((ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys)) * v 0 1 0 by ring, hpy]
          have hp4 : (-1 : ℂ) ^ s * (-1 : ℂ) ^ (r - 1) = 1 := by rw [← hp1, hp3]
          calc _ = ((-1 : ℂ) ^ s * (-1 : ℂ) ^ (r - 1) - 1) *
                (prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).1 * prod2 ys * v 0 1 1) := by
                ring
            _ = 0 := by rw [hp4]; ring
        · have hmid : 1 ≤ r + s ∧ r + s ≤ 2 * n - 2 := by omega
          simp only [hr, hs, hrs_le, htop, hmid, hrne, hsne, and_false, false_and, true_and,
            ↓reduceIte, ↓reduceDIte]
          rw [show (-1 : ℂ) ^ (r + s - 1) * prod2 (finTake (r - 1) xs) * prod2 ys *
              ((xs ⟨r - 1, by omega⟩).1 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 +
               (xs ⟨r - 1, by omega⟩).2 * v ⟨2 * n - 1 - (r + s), by omega⟩ 0 1) =
              (-1 : ℂ) ^ (r + s - 1) * prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).1 *
                prod2 ys * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 +
              (-1 : ℂ) ^ (r + s - 1) * (prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).2) *
                prod2 ys * v ⟨2 * n - 1 - (r + s), by omega⟩ 0 1 by ring, hpx,
              show prod2 xs * prod2 (finDrop 1 ys) *
              ((ys ⟨0, by omega⟩).1 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 +
               (ys ⟨0, by omega⟩).2 * v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0) =
              prod2 xs * (ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) *
                v ⟨2 * n - 1 - (r + s), by omega⟩ 1 1 +
              prod2 xs * ((ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys)) *
                v ⟨2 * n - 1 - (r + s), by omega⟩ 1 0 by ring, hpy, hp2, hp1]
          ring
      · -- r ≥ 1, s = 0
        have hs0 : s = 0 := by omega
        subst hs0
        have hrne : r ≠ 0 := by omega
        have hpx : prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).2 = prod2 xs :=
          prod2_take_pred_mul hr xs
        have hp2 : (-1 : ℂ) ^ (r + 0) = -((-1 : ℂ) ^ (r + 0 - 1)) := by
          conv_lhs => rw [show r + 0 = (r + 0 - 1) + 1 by omega, pow_succ]
          ring
        by_cases htop : r + 0 = 2 * n - 1
        · have hidx0 : (⟨2 * n - 1 - (2 * n - 1), by omega⟩ : Fin (2 * n - 2 + 1)) = 0 :=
            Fin.ext (by simp)
          have hp3 : (-1 : ℂ) ^ (r - 1) = 1 := by
            rw [pow_neg_one_parity (r - 1) 0 (by omega)]; norm_num
          have hle0 : 2 * n - 1 ≤ 2 * n - 1 := le_rfl
          have hnot0 : ¬(1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 2) := by omega
          have hr1ne : r ≠ 1 := by omega
          simp only [htop, hidx0, hle0, hnot0, hr, hs, hrne, hr1ne, prod2_zero,
            false_and, and_true, ↓reduceIte, ↓reduceDIte, pow_zero, add_zero]
          rw [show (-1 : ℂ) ^ (2 * n - 1 - 1) = 1 from by
                rw [pow_neg_one_parity (2 * n - 1 - 1) 0 (by omega)]; norm_num,
              show 1 * prod2 (finTake (r - 1) xs) * 1 *
                ((xs ⟨r - 1, by omega⟩).1 * v 0 1 1 + (xs ⟨r - 1, by omega⟩).2 * v 0 0 1) =
                prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).1 * v 0 1 1 +
                (prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).2) * v 0 0 1 by ring,
              hpx, hp3]
          ring
        · have hmid : 1 ≤ r + 0 ∧ r + 0 ≤ 2 * n - 2 := by omega
          simp only [hr, hs, hrs_le, htop, hmid, hrne, prod2_zero, false_and,
            and_true, ↓reduceIte, ↓reduceDIte, pow_zero]
          rw [show (-1 : ℂ) ^ (r + 0 - 1) * prod2 (finTake (r - 1) xs) * 1 *
              ((xs ⟨r - 1, by omega⟩).1 * v ⟨2 * n - 1 - (r + 0), by omega⟩ 1 1 +
               (xs ⟨r - 1, by omega⟩).2 * v ⟨2 * n - 1 - (r + 0), by omega⟩ 0 1) =
              (-1 : ℂ) ^ (r + 0 - 1) * prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).1 *
                v ⟨2 * n - 1 - (r + 0), by omega⟩ 1 1 +
              (-1 : ℂ) ^ (r + 0 - 1) * (prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).2) *
                v ⟨2 * n - 1 - (r + 0), by omega⟩ 0 1 by ring, hpx, hp2]
          simp only [add_zero]
          by_cases hr1 : r = 1
          · simp only [hr1, ↓reduceDIte]; ring
          · simp only [hr1, ↓reduceDIte]; ring
      · -- r = 0, s ≥ 1
        have hr0 : r = 0 := by omega
        subst hr0
        have hsne : s ≠ 0 := by omega
        have hpy : (ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys) = prod2 ys :=
          prod2_drop1_mul hs ys
        have hp_s : (-1 : ℂ) ^ (2 * n - 1 - s) = -((-1 : ℂ) ^ s) := by
          rw [pow_neg_one_parity (2 * n - 1 - s) (s + 1) (by omega), pow_succ]; ring
        by_cases htop : 0 + s = 2 * n - 1
        · have hidx0 : (⟨2 * n - 1 - (2 * n - 1), by omega⟩ : Fin (2 * n - 2 + 1)) = 0 :=
            Fin.ext (by simp)
          have hp3 : (-1 : ℂ) ^ (2 * n - 1 - s) = 1 := by
            rw [show 2 * n - 1 - s = 0 by omega, pow_zero]
          have hle0 : 2 * n - 1 ≤ 2 * n - 1 := le_rfl
          have hnot0 : ¬(1 ≤ 2 * n - 1 ∧ 2 * n - 1 ≤ 2 * n - 2) := by omega
          have hs1ne : s ≠ 1 := by omega
          simp only [htop, hidx0, hle0, hnot0, hr, hs, hsne, hs1ne, prod2_zero,
            false_and, and_false, true_and, ↓reduceIte, ↓reduceDIte, hp3]
          rw [show 1 * prod2 (finDrop 1 ys) *
              ((ys ⟨0, by omega⟩).1 * v 0 1 1 + (ys ⟨0, by omega⟩).2 * v 0 1 0) =
              (ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) * v 0 1 1 +
              ((ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys)) * v 0 1 0 by ring, hpy]
          ring
        · have hs_le : s ≤ 2 * n - 1 := by omega
          have hs_mid : 1 ≤ s ∧ s ≤ 2 * n - 2 := by omega
          have hne_s : s ≠ 2 * n - 1 := by omega
          simp only [zero_add, hr, hs, hs_le, hs_mid, hne_s, hsne, prod2_zero,
            false_and, and_false, true_and, ↓reduceIte, ↓reduceDIte, hp_s]
          rw [show 1 * prod2 (finDrop 1 ys) *
              ((ys ⟨0, by omega⟩).1 * v ⟨2 * n - 1 - s, by omega⟩ 1 1 +
               (ys ⟨0, by omega⟩).2 * v ⟨2 * n - 1 - s, by omega⟩ 1 0) =
              (ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) *
                v ⟨2 * n - 1 - s, by omega⟩ 1 1 +
              ((ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys)) *
                v ⟨2 * n - 1 - s, by omega⟩ 1 0 by ring, hpy]
          by_cases hs1 : s = 1
          · simp only [hs1, ↓reduceDIte]; ring
          · simp only [hs1, ↓reduceDIte]; ring
      · omega

private lemma eps_closed_snd {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (v : BarCar (2 * n - 2)) (ys : Fin s → ℂ × ℂ) :
    ((∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        stdDiagMu n r1 (s - s1) (finTake r1 xs)
          (epsMap n (r - r1) s1 (finDrop r1 xs) v (finTake s1 ys)) (finDrop s1 ys)) -
      ((∑ r1 ∈ Finset.range (r + 1),
        epsMap n r1 s (fun i => -finTake r1 xs i)
          (leftOp n (2 * n - 2) (r - r1) (finDrop r1 xs) v) ys) +
       (∑ s1 ∈ Finset.range (s + 1),
        epsMap n r (s - s1) (fun i => -xs i)
          (rightOp n (2 * n - 2) s1 v (finTake s1 ys)) (finDrop s1 ys))) -
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        epsMap n (r - j + 1) s
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v ys) -
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        epsMap n r (s - j + 1) (fun t => -xs t) (-(barParity (2 * n - 2) v))
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys))).2 = 0 := by
  simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_sum]
  have hT3_2 : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
      (epsMap n (r - j + 1) s
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v ys).2) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [epsMap_snd]; simp
  have hT4_2 : (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
      (epsMap n r (s - j + 1) (fun t => -xs t) (-(barParity (2 * n - 2) v))
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)).2) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [epsMap_snd]; simp
  have hT2L_2 : (∑ r1 ∈ Finset.range (r + 1),
      (epsMap n r1 s (fun i => -finTake r1 xs i)
        (leftOp n (2 * n - 2) (r - r1) (finDrop r1 xs) v) ys).2) =
      if s = 0 then
        leftOp n (2 * n - 2) r xs v 0 0 1 + leftOp n (2 * n - 2) r xs v 0 1 0
      else 0 := by
    rw [Finset.sum_eq_single 0]
    · have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
      rw [epsMap_snd, hdx]; simp
    · intro r1 _ hne; rw [epsMap_snd]; simp [hne]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
  have hT2R_2 : (∑ s1 ∈ Finset.range (s + 1),
      (epsMap n r (s - s1) (fun i => -xs i)
        (rightOp n (2 * n - 2) s1 v (finTake s1 ys)) (finDrop s1 ys)).2) =
      if r = 0 then
        rightOp n (2 * n - 2) s v ys 0 0 1 + rightOp n (2 * n - 2) s v ys 0 1 0
      else 0 := by
    rw [Finset.sum_eq_single s]
    · have hts : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
      rw [epsMap_snd, hts]; simp
    · intro s1 hs1 hne; rw [Finset.mem_range] at hs1
      rw [epsMap_snd]; simp [show s - s1 ≠ 0 by omega]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self s))
  have hT1_2 : (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
      (stdDiagMu n r1 (s - s1) (finTake r1 xs)
        (epsMap n (r - r1) s1 (finDrop r1 xs) v (finTake s1 ys)) (finDrop s1 ys)).2) =
      (if h : 1 ≤ r then
        (xs ⟨0, by omega⟩).1 * (epsMap n (r - 1) s (finDrop 1 xs) v ys).2 +
        (xs ⟨0, by omega⟩).2 * (epsMap n (r - 1) s (finDrop 1 xs) v ys).1 else 0) +
      (if h : 1 ≤ s then
        (epsMap n r (s - 1) xs v (finTake (s - 1) ys)).1 * (ys ⟨s - 1, by omega⟩).2 +
        (epsMap n r (s - 1) xs v (finTake (s - 1) ys)).2 * (ys ⟨s - 1, by omega⟩).1 else 0) := by
    simp only [stdDiagMu_snd hn, Finset.sum_add_distrib]
    congr 1
    · by_cases hr : 1 ≤ r
      · rw [dif_pos hr, Finset.sum_eq_single 1]
        · rw [Finset.sum_eq_single s]
          · have htake : finTake 1 xs ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by
              simp [finTake, show 0 < r by omega]
            have hts : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
            rw [dif_pos ⟨rfl, by omega⟩, htake, hts]
          · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; simp [show s - s1 ≠ 0 by omega]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self s))
        · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg hr]
        refine Finset.sum_eq_zero fun r1 hr1 => Finset.sum_eq_zero fun _ _ => ?_
        rw [Finset.mem_range] at hr1; simp [show r1 ≠ 1 by omega]
    · by_cases hs : 1 ≤ s
      · rw [dif_pos hs, Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single (s - 1)]
          · have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
            have hdy : finDrop (s - 1) ys ⟨0, by omega⟩ = ys ⟨s - 1, by omega⟩ := by
              simp [finDrop, show 0 < s by omega]
            simp [show s - (s - 1) = 1 by omega, hdx, hdy]
          · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; simp [show s - s1 ≠ 1 by omega]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
        · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
      · rw [dif_neg hs]
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun s1 hs1 => ?_
        rw [Finset.mem_range] at hs1; simp [show s - s1 ≠ 1 by omega]
  rw [hT1_2, hT2L_2, hT2R_2, hT3_2, hT4_2, sub_zero, sub_zero]
  clear hT1_2 hT2L_2 hT2R_2 hT3_2 hT4_2
  by_cases hr : 1 ≤ r <;> by_cases hs : 1 ≤ s
  · have hrne : r ≠ 0 := by omega
    have hsne : s ≠ 0 := by omega
    simp only [hr, hs, hrne, hsne, ↓reduceIte, ↓reduceDIte, epsMap_fst, epsMap_snd,
      and_false, false_and]
    by_cases hle : r + s ≤ 2 * n - 1
    · have h1 : r - 1 + s ≤ 2 * n - 2 := by omega
      have h2 : r + (s - 1) ≤ 2 * n - 2 := by omega
      have hidx : (⟨2 * n - 2 - (r - 1 + s), by omega⟩ : Fin (2 * n - 2 + 1)) =
          ⟨2 * n - 2 - (r + (s - 1)), by omega⟩ := Fin.ext (by dsimp; omega)
      have hpx : (xs ⟨0, by omega⟩).2 * prod2 (finDrop 1 xs) = prod2 xs :=
        prod2_drop1_mul hr xs
      have hpy : prod2 (finTake (s - 1) ys) * (ys ⟨s - 1, by omega⟩).2 = prod2 ys :=
        prod2_take_pred_mul hs ys
      have hps : (-1 : ℂ) ^ s = -((-1 : ℂ) ^ (s - 1)) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
        ring
      rw [dif_pos h1, dif_pos h2, hidx]
      calc _ = (-1 : ℂ) ^ s * ((xs ⟨0, by omega⟩).2 * prod2 (finDrop 1 xs)) * prod2 ys *
            v ⟨2 * n - 2 - (r + (s - 1)), by omega⟩ 1 1 +
            (-1 : ℂ) ^ (s - 1) * prod2 xs *
              (prod2 (finTake (s - 1) ys) * (ys ⟨s - 1, by omega⟩).2) *
            v ⟨2 * n - 2 - (r + (s - 1)), by omega⟩ 1 1 := by ring
        _ = 0 := by rw [hpx, hpy, hps]; ring
    · rw [dif_neg (by omega : ¬(r - 1 + s ≤ 2 * n - 2)),
          dif_neg (by omega : ¬(r + (s - 1) ≤ 2 * n - 2))]; ring
  · -- r ≥ 1, s = 0
    have hs0 : s = 0 := by omega
    subst hs0
    have hrne : r ≠ 0 := by omega
    simp only [hr, hs, hrne, ↓reduceIte, ↓reduceDIte, epsMap_fst, epsMap_snd,
      leftOp_01, leftOp_10, prod2_zero, pow_zero, add_zero, Fin.val_zero, zero_add,
      and_true, true_and, false_and]
    by_cases hr1 : r = 1
    · subst hr1
      have hle : (1 : ℕ) ≤ 2 * n - 1 ∧ 2 * n - 1 - 1 ≤ 2 * n - 2 := by omega
      have hidx : (⟨2 * n - 1 - 1, by omega⟩ : Fin (2 * n - 2 + 1)) =
          ⟨2 * n - 2 - 0, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [Nat.sub_self, zero_le, hle, and_self, ↓reduceIte, ↓reduceDIte, hidx, prod2_one,
        prod2_zero, show (0 : Fin 1) = ⟨0, by omega⟩ from rfl]
      ring
    · by_cases hle : r ≤ 2 * n - 1
      · have h1 : r - 1 ≤ 2 * n - 2 := by omega
        have h2 : r ≤ 2 * n - 1 ∧ 2 * n - 1 - r ≤ 2 * n - 2 := by omega
        have hidx : (⟨2 * n - 1 - r, by omega⟩ : Fin (2 * n - 2 + 1)) =
            ⟨2 * n - 2 - (r - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have hpx : (xs ⟨0, by omega⟩).2 * prod2 (finDrop 1 xs) = prod2 xs :=
          prod2_drop1_mul hr xs
        rw [if_neg (by omega : r - 1 ≠ 0), if_neg (by omega : r - 1 ≠ 0), dif_pos h1,
            dif_neg hr1, dif_pos h2, dif_neg hr1, hidx]
        calc _ = ((xs ⟨0, by omega⟩).2 * prod2 (finDrop 1 xs) - prod2 xs) *
              v ⟨2 * n - 2 - (r - 1), by omega⟩ 1 1 := by ring
          _ = 0 := by rw [hpx]; ring
      · rw [if_neg (by omega : r - 1 ≠ 0), if_neg (by omega : r - 1 ≠ 0),
            dif_neg (by omega : ¬(r - 1 ≤ 2 * n - 2)), dif_neg hr1,
            dif_neg (by omega : ¬(r ≤ 2 * n - 1 ∧ 2 * n - 1 - r ≤ 2 * n - 2)),
            dif_neg hr1]; ring
  · -- r = 0, s ≥ 1
    have hr0 : r = 0 := by omega
    subst hr0
    have hsne : s ≠ 0 := by omega
    simp only [hr, hs, hsne, ↓reduceIte, ↓reduceDIte, epsMap_fst, epsMap_snd,
      rightOp_01, rightOp_10, prod2_zero, Fin.val_zero, zero_add, pow_zero, true_and, false_and]
    by_cases hs1 : s = 1
    · subst hs1
      have hle : (1 : ℕ) ≤ 2 * n - 1 ∧ 2 * n - 1 - 1 ≤ 2 * n - 2 := by omega
      have hidx : (⟨2 * n - 1 - 1, by omega⟩ : Fin (2 * n - 2 + 1)) =
          ⟨2 * n - 2 - 0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hpe : (-1 : ℂ) ^ (2 * n - 1 - 1) = 1 := by
        rw [pow_neg_one_parity (2 * n - 1 - 1) 0 (by omega)]; norm_num
      simp only [Nat.sub_self, zero_le, hle, and_self, ↓reduceIte, ↓reduceDIte, hidx, prod2_one,
        prod2_zero, show (0 : Fin 1) = ⟨0, by omega⟩ from rfl, hpe, pow_zero]
      ring
    · by_cases hle : s ≤ 2 * n - 1
      · have h1 : s - 1 ≤ 2 * n - 2 := by omega
        have h2 : s ≤ 2 * n - 1 ∧ 2 * n - 1 - s ≤ 2 * n - 2 := by omega
        have hidx : (⟨2 * n - 1 - s, by omega⟩ : Fin (2 * n - 2 + 1)) =
            ⟨2 * n - 2 - (s - 1), by omega⟩ := Fin.ext (by dsimp; omega)
        have hpy : prod2 (finTake (s - 1) ys) * (ys ⟨s - 1, by omega⟩).2 = prod2 ys :=
          prod2_take_pred_mul hs ys
        have hpe : (-1 : ℂ) ^ (2 * n - 1 - s) = (-1 : ℂ) ^ (s - 1) :=
          pow_neg_one_parity _ _ (by omega)
        rw [if_neg (by omega : s - 1 ≠ 0), if_neg (by omega : s - 1 ≠ 0), dif_pos h1,
            dif_neg hs1, dif_neg hs1, dif_pos h2, hidx, hpe]
        calc _ = (-1 : ℂ) ^ (s - 1) *
              (prod2 (finTake (s - 1) ys) * (ys ⟨s - 1, by omega⟩).2 - prod2 ys) *
              v ⟨2 * n - 2 - (s - 1), by omega⟩ 1 1 := by ring
          _ = 0 := by rw [hpy]; ring
      · rw [if_neg (by omega : s - 1 ≠ 0), if_neg (by omega : s - 1 ≠ 0),
            dif_neg (by omega : ¬(s - 1 ≤ 2 * n - 2)), dif_neg hs1, dif_neg hs1,
            dif_neg (by omega : ¬(s ≤ 2 * n - 1 ∧ 2 * n - 1 - s ≤ 2 * n - 2))]; ring
  · -- r = 0, s = 0
    have hr0 : r = 0 := by omega
    have hs0 : s = 0 := by omega
    subst hr0; subst hs0
    have hlt : 1 ≤ 2 * n - 2 := by omega
    simp [leftOp_01, leftOp_10, rightOp_01, rightOp_10, hlt]

def epsHom (n : ℕ) (hn : 1 < n) :
    BimodHom (stdAn n hn) (truncBar n hn (2 * n - 2) le_rfl) (stdDiag n hn) where
  map := epsMap n
  map_parity r s xs v ys := by
    change epsMap n r s xs v ys =
      (-1 : ℂ) ^ (r + s) • epsMap n r s xs (barParity (2 * n - 2) v) ys
    ext
    · simp only [Prod.smul_fst, smul_eq_mul, epsMap_fst, barParity_apply, Fin.val_zero, pow_zero,
        one_mul]
      rw [mul_add]
      congr 1
      · by_cases h : r = 0 ∧ s = 0
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp [h]
      · by_cases h : r + s ≤ 2 * n - 2
        · simp only [h, ↓reduceDIte]
          have hpar : (-1 : ℂ) ^ (r + s) * (-1 : ℂ) ^ (2 * n - 2 - (r + s)) = 1 := by
            rw [← pow_add, show r + s + (2 * n - 2 - (r + s)) = 2 * n - 2 by omega,
                pow_neg_one_parity (2 * n - 2) 0 (by omega)]; norm_num
          calc (-1 : ℂ) ^ s * prod2 xs * prod2 ys * v ⟨2 * n - 2 - (r + s), by omega⟩ 1 1
              = ((-1 : ℂ) ^ (r + s) * (-1 : ℂ) ^ (2 * n - 2 - (r + s))) *
                ((-1 : ℂ) ^ s * prod2 xs * prod2 ys * v ⟨2 * n - 2 - (r + s), by omega⟩ 1 1) := by
                rw [hpar, one_mul]
            _ = _ := by ring
        · simp [h]
    · simp only [Prod.smul_snd, smul_eq_mul, epsMap_snd, barParity_apply, Fin.val_zero, pow_zero,
        one_mul]
      by_cases h : r = 0 ∧ s = 0
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h]
  closed r s xs v ys := by
    change (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        stdDiagMu n r1 (s - s1) (finTake r1 xs)
          (epsMap n (r - r1) s1 (finDrop r1 xs) v (finTake s1 ys)) (finDrop s1 ys)) -
      (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        epsMap n r1 (s - s1) (fun i => -finTake r1 xs i)
          (truncBarMu n (2 * n - 2) (r - r1) s1 (finDrop r1 xs) v (finTake s1 ys))
          (finDrop s1 ys)) -
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        epsMap n (r - j + 1) s
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) v ys) -
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        epsMap n r (s - j + 1) (fun t => -xs t) (-(barParity (2 * n - 2) v))
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)) = 0
    -- Split T2 into T2L (leftOp, s1 = 0) + T2R (rightOp, r1 = r)
    have hT2_split :
        (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
          epsMap n r1 (s - s1) (fun i => -finTake r1 xs i)
            (truncBarMu n (2 * n - 2) (r - r1) s1 (finDrop r1 xs) v (finTake s1 ys))
            (finDrop s1 ys)) =
        (∑ r1 ∈ Finset.range (r + 1),
          epsMap n r1 s (fun i => -finTake r1 xs i)
            (leftOp n (2 * n - 2) (r - r1) (finDrop r1 xs) v) ys) +
        (∑ s1 ∈ Finset.range (s + 1),
          epsMap n r (s - s1) (fun i => -xs i)
            (rightOp n (2 * n - 2) s1 v (finTake s1 ys)) (finDrop s1 ys)) := by
      have hterm : ∀ r1 ∈ Finset.range (r + 1), ∀ s1 ∈ Finset.range (s + 1),
          epsMap n r1 (s - s1) (fun i => -finTake r1 xs i)
            (truncBarMu n (2 * n - 2) (r - r1) s1 (finDrop r1 xs) v (finTake s1 ys))
            (finDrop s1 ys) =
          (if s1 = 0 then epsMap n r1 (s - s1) (fun i => -finTake r1 xs i)
            (leftOp n (2 * n - 2) (r - r1) (finDrop r1 xs) v) (finDrop s1 ys) else 0) +
          (if r - r1 = 0 then epsMap n r1 (s - s1) (fun i => -finTake r1 xs i)
            (rightOp n (2 * n - 2) s1 v (finTake s1 ys)) (finDrop s1 ys) else 0) := by
        intro r1 _ s1 _
        rw [truncBarMu_apply, map_add, add_apply]
        congr 1
        · by_cases hs1 : s1 = 0 <;> simp [hs1]
        · by_cases hr1 : r - r1 = 0 <;> simp [hr1]
      rw [Finset.sum_congr rfl fun r1 hr1 => Finset.sum_congr rfl fun s1 hs1 =>
            hterm r1 hr1 s1 hs1]
      simp only [Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.sum_eq_single 0]
        · have hd : finDrop 0 ys = ys := funext fun i => by simp [finDrop]
          simp [hd]
        · intro s1 _ hs1; simp [hs1]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos s))
      · rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun s1 _ => ?_
          have ht : finTake r xs = xs := funext fun i => by simp [finTake, i.isLt]
          simp [ht]
        · intro r1 hr1 hne
          rw [Finset.mem_range] at hr1
          refine Finset.sum_eq_zero fun s1 _ => ?_
          simp [show r - r1 ≠ 0 by omega]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self r))
    rw [hT2_split]
    ext
    · exact eps_closed_fst hn r s xs v ys
    · exact eps_closed_snd hn r s xs v ys

/-! #### The section morphism `iHom : stdDiag → truncBar (2n - 2)` -/

noncomputable def iLin (n r s : ℕ) : (ℂ × ℂ) →ₗ[ℂ] BarCar (2 * n - 2) where
  toFun m k a b :=
    (if r = 0 ∧ k.val = s ∧ b = 0 then
      ((2 * (n : ℂ) - 1 - (s : ℂ)) / (2 * (n : ℂ))) * coord2 m a else 0) +
    (if r = 0 ∧ s = 0 ∧ k.val = 2 * n - 2 ∧ a = 1 ∧ b = 1 then
      (1 / (2 * (n : ℂ))) * m.1 else 0) +
    (if k.val = r + s ∧ a = 0 ∧ b = 1 then
      ((-1 : ℂ) ^ (r + s) / (2 * (n : ℂ))) * m.2 else 0)
  map_add' m₁ m₂ := by
    funext k a b
    dsimp only [Pi.add_apply, coord2]
    split_ifs <;> simp <;> ring
  map_smul' c m := by
    funext k a b
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, coord2]
    split_ifs <;> simp <;> ring

noncomputable def iMap (n r s : ℕ) :
    MultilinearMap ℂ (fun _ : Fin r => ℂ × ℂ)
      ((ℂ × ℂ) →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin s => ℂ × ℂ) (BarCar (2 * n - 2))) :=
  if r + s ≤ 2 * n - 2 then mkProdMap r s (iLin n r s) else 0

lemma iMap_11 {n : ℕ} (_hn : 1 < n) (r s : ℕ) (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ)
    (ys : Fin s → ℂ × ℂ) (k : Fin (2 * n - 2 + 1)) :
    iMap n r s xs m ys k 1 1 =
      if r = 0 ∧ s = 0 ∧ k.val = 2 * n - 2 then (1 / (2 * (n : ℂ))) * m.1 else 0 := by
  unfold iMap
  by_cases h : r + s ≤ 2 * n - 2
  · rw [if_pos h, mkProdMap_apply, bar_smul_apply]
    dsimp only [iLin, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h0 : r = 0 ∧ s = 0 ∧ k.val = 2 * n - 2
    · rcases h0 with ⟨rfl, rfl, hk⟩
      simp [hk, prod2_zero]
    · simp [h0]
  · rw [if_neg h, zero_apply, LinearMap.zero_apply, zero_apply, bar_zero_apply,
        if_neg (by omega)]

lemma iMap_10 {n : ℕ} (_hn : 1 < n) (r s : ℕ) (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ)
    (ys : Fin s → ℂ × ℂ) (k : Fin (2 * n - 2 + 1)) :
    iMap n r s xs m ys k 1 0 =
      if r = 0 ∧ k.val = s then
        prod2 ys * ((2 * (n : ℂ) - 1 - (s : ℂ)) / (2 * (n : ℂ))) * m.2 else 0 := by
  unfold iMap
  have hkl : k.val ≤ 2 * n - 2 := by have := k.isLt; omega
  by_cases h : r + s ≤ 2 * n - 2
  · rw [if_pos h, mkProdMap_apply, bar_smul_apply]
    dsimp only [iLin, LinearMap.coe_mk, AddHom.coe_mk, coord2]
    by_cases h0 : r = 0 ∧ k.val = s
    · rcases h0 with ⟨rfl, hk⟩
      simp [hk, prod2_zero]; ring
    · simp [h0]
  · rw [if_neg h, zero_apply, LinearMap.zero_apply, zero_apply, bar_zero_apply,
        if_neg (by omega)]

lemma iMap_01 {n : ℕ} (_hn : 1 < n) (r s : ℕ) (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ)
    (ys : Fin s → ℂ × ℂ) (k : Fin (2 * n - 2 + 1)) :
    iMap n r s xs m ys k 0 1 =
      if k.val = r + s then
        prod2 xs * prod2 ys * ((-1 : ℂ) ^ (r + s) / (2 * (n : ℂ))) * m.2 else 0 := by
  unfold iMap
  have hkl : k.val ≤ 2 * n - 2 := by have := k.isLt; omega
  by_cases h : r + s ≤ 2 * n - 2
  · rw [if_pos h, mkProdMap_apply, bar_smul_apply]
    dsimp only [iLin, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h0 : k.val = r + s
    · simp [h0]; ring
    · simp [h0]
  · rw [if_neg h, zero_apply, LinearMap.zero_apply, zero_apply, bar_zero_apply,
        if_neg (by omega)]

lemma iMap_00 {n : ℕ} (_hn : 1 < n) (r s : ℕ) (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ)
    (ys : Fin s → ℂ × ℂ) (k : Fin (2 * n - 2 + 1)) :
    iMap n r s xs m ys k 0 0 =
      if r = 0 ∧ k.val = s then
        prod2 ys * ((2 * (n : ℂ) - 1 - (s : ℂ)) / (2 * (n : ℂ))) * m.1 else 0 := by
  unfold iMap
  have hkl : k.val ≤ 2 * n - 2 := by have := k.isLt; omega
  by_cases h : r + s ≤ 2 * n - 2
  · rw [if_pos h, mkProdMap_apply, bar_smul_apply]
    dsimp only [iLin, LinearMap.coe_mk, AddHom.coe_mk, coord2]
    by_cases h0 : r = 0 ∧ k.val = s
    · rcases h0 with ⟨rfl, hk⟩
      simp [hk, prod2_zero]; ring
    · simp [h0]
  · rw [if_neg h, zero_apply, LinearMap.zero_apply, zero_apply, bar_zero_apply,
        if_neg (by omega)]


private lemma i_closed_00 {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ) (ys : Fin s → ℂ × ℂ) (k : Fin (2 * n - 2 + 1)) :
    (∑ r1 ∈ Finset.range (r + 1),
        leftOp n (2 * n - 2) r1 (finTake r1 xs)
          (iMap n (r - r1) s (finDrop r1 xs) m ys) k 0 0) +
      (∑ s1 ∈ Finset.range (s + 1),
        rightOp n (2 * n - 2) (s - s1)
          (iMap n r s1 xs m (finTake s1 ys)) (finDrop s1 ys) k 0 0) -
      (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        iMap n r1 (s - s1) (fun i => -finTake r1 xs i)
          (stdDiagMu n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys))
          (finDrop s1 ys) k 0 0) -
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        iMap n (r - j + 1) s
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) m ys k 0 0) -
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        iMap n r (s - j + 1) (fun t => -xs t) (-m)
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 0 0) = 0 := by
  have h2n_ne : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hkl : k.val ≤ 2 * n - 2 := by have := k.isLt; omega
  have hT3 : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
      iMap n (r - j + 1) s
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) m ys k 0 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [iMap_00 hn]; simp
  have hT4 : (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
      iMap n r (s - j + 1) (fun t => -xs t) (-m)
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 0 0) =
      if h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        -(((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.1) *
          ((ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) -
           (-1 : ℂ) ^ (s - 1) * (ys ⟨s - 1, by omega⟩).1 * prod2 (finTake (s - 1) ys))
      else 0 := by
    have hstep : ∀ i ∈ Finset.range s, ∀ j ∈ Finset.Icc 1 (s - i),
        iMap n r (s - j + 1) (fun t => -xs t) (-m)
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 0 0 =
        (-(((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.1)) *
        (if r = 0 ∧ k.val + j = s + 1 then
          prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) else 0) := by
      intro i hi j hj
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      rw [iMap_00 hn]
      by_cases h : r = 0 ∧ k.val = s - j + 1
      · have hck : ((s - j + 1 : ℕ) : ℂ) = (k.val : ℂ) := by congr 1; omega
        rw [if_pos h, if_pos ⟨h.1, by omega⟩, hck]; simp; ring
      · rw [if_neg h, if_neg (by omega), mul_zero]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hstep i hi j hj]
    simp only [← Finset.mul_sum]
    rw [sum_prod2_insert_stdM_ite hn (fun j => r = 0 ∧ k.val + j = s + 1) ys]
    by_cases h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s
    · rw [dif_pos h, dif_pos ⟨h.2.1, h.1, by omega⟩]
    · rw [dif_neg h, dif_neg (by omega), mul_zero]
  have hT2 : (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
      iMap n r1 (s - s1) (fun i => -finTake r1 xs i)
        (stdDiagMu n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys))
        (finDrop s1 ys) k 0 0) =
      (if h : r = 1 ∧ k.val = s then
        prod2 ys * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) *
          ((xs ⟨0, by omega⟩).1 * m.1) else 0) +
      (if h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        prod2 (finDrop 1 ys) * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) *
          (m.1 * (ys ⟨0, by omega⟩).1) else 0) +
      (if k.val + 2 * n - 1 = r + s ∧ r ≤ 2 * n - 1 then
        prod2 xs * prod2 ys * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.2
       else 0) := by
    rw [Finset.sum_eq_single 0]
    · have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
      by_cases hks : k.val ≤ s
      · rw [Finset.sum_eq_single (s - k.val)]
        · rw [iMap_00 hn, if_pos ⟨rfl, by omega⟩, hdx, stdDiagMu_fst hn]
          have hcast_k : ((s - (s - k.val) : ℕ) : ℂ) = (k.val : ℂ) := by congr 1; omega
          rw [hcast_k, mul_add, mul_add]
          congr 1
          · congr 1
            · by_cases h1 : r = 1 ∧ k.val = s
              · rcases h1 with ⟨rfl, rfl⟩
                have hpy := prod2_take_mul_drop (k.val - k.val) (by omega) ys
                have hpt : prod2 (finTake (k.val - k.val) ys) = 1 :=
                  Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)
                rw [hpt, one_mul] at hpy
                rw [dif_pos ⟨rfl, Nat.sub_self _⟩, dif_pos ⟨rfl, rfl⟩, hpy]
              · rw [dif_neg h1, dif_neg (by omega : ¬(r - 0 = 1 ∧ s - k.val = 0)), mul_zero]
            · by_cases h2 : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s
              · have hsub : s - k.val = 1 := by omega
                have ht1 : finTake (s - k.val) ys ⟨0, by omega⟩ = ys ⟨0, by omega⟩ := by
                  simp [finTake, show 0 < s by omega]
                rw [dif_pos h2, dif_pos ⟨by omega, hsub⟩, ht1, hsub]
              · rw [dif_neg h2, dif_neg (by omega : ¬(r - 0 = 0 ∧ s - k.val = 1)), mul_zero]
          · by_cases h3 : k.val + 2 * n - 1 = r + s ∧ r ≤ 2 * n - 1
            · have h2n : r - 0 + 1 + (s - k.val) = 2 * n := by omega
              have hpy := prod2_take_mul_drop (s - k.val) (by omega) ys
              rw [if_pos h3, if_pos h2n]
              calc _ = prod2 xs * (prod2 (finTake (s - k.val) ys) *
                    prod2 (finDrop (s - k.val) ys)) *
                    ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.2 := by ring
                _ = _ := by rw [hpy]
            · rw [if_neg h3, if_neg (by omega : r - 0 + 1 + (s - k.val) ≠ 2 * n), mul_zero]
        · intro s1 hs1 hne; rw [Finset.mem_range] at hs1
          rw [iMap_00 hn, if_neg (by omega)]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · have hz : (∑ s1 ∈ Finset.range (s + 1),
            iMap n 0 (s - s1) (fun i => -finTake 0 xs i)
              (stdDiagMu n (r - 0) s1 (finDrop 0 xs) m (finTake s1 ys))
              (finDrop s1 ys) k 0 0) = 0 :=
          Finset.sum_eq_zero fun s1 _ => by rw [iMap_00 hn, if_neg (by omega)]
        rw [hz, dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]; ring
    · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; rw [iMap_00 hn]; simp [hne]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
  have hT1L : (∑ r1 ∈ Finset.range (r + 1),
      leftOp n (2 * n - 2) r1 (finTake r1 xs)
        (iMap n (r - r1) s (finDrop r1 xs) m ys) k 0 0) =
      (if h : r = 1 ∧ k.val = s then
        (xs ⟨0, by omega⟩).1 * prod2 ys *
          ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.1 else 0) +
      (if k.val + 2 * n - 1 = r + s ∧ k.val < r ∧ r ≤ 2 * n - 1 then
        prod2 xs * prod2 ys *
          ((2 * (n : ℂ) - 1 - (s : ℂ)) / (2 * (n : ℂ))) * m.2 else 0) := by
    simp only [leftOp_00, Finset.sum_add_distrib]
    congr 1
    · by_cases hr : 1 ≤ r
      · rw [Finset.sum_eq_single 1]
        · rw [dif_pos rfl, iMap_00 hn]
          by_cases h : r = 1 ∧ k.val = s
          · rcases h with ⟨rfl, rfl⟩
            have ht : finTake 1 xs ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by simp [finTake]
            rw [if_pos ⟨rfl, rfl⟩, dif_pos ⟨rfl, rfl⟩, ht]; ring
          · rw [dif_neg h, if_neg (by omega), mul_zero]
        · intro r1 _ hne; rw [dif_neg hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega)]
        refine Finset.sum_eq_zero fun r1 hr1 => ?_
        rw [Finset.mem_range] at hr1; rw [dif_neg (by omega)]
    · rw [Finset.sum_eq_single r]
      · by_cases h : k.val + 2 * n - 1 = r + s ∧ k.val < r ∧ r ≤ 2 * n - 1
        · have hrle : 1 ≤ r ∧ r ≤ 2 * n - 1 ∧
              k.val + (2 * n - 1 - r) ≤ 2 * n - 2 := by omega
          have htx : finTake r xs = xs := funext fun i => by simp [finTake, i.isLt]
          rw [if_pos h, dif_pos hrle, iMap_10 hn, if_pos ⟨by omega, by dsimp; omega⟩, htx]
          ring
        · rw [if_neg h]
          by_cases hrle : 1 ≤ r ∧ r ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - r) ≤ 2 * n - 2
          · rw [dif_pos hrle, iMap_10 hn, if_neg (by dsimp; omega), mul_zero]
          · rw [dif_neg hrle]
      · intro r1 hr1 hne
        rw [Finset.mem_range] at hr1
        by_cases hrle : 1 ≤ r1 ∧ r1 ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - r1) ≤ 2 * n - 2
        · rw [dif_pos hrle, iMap_10 hn, if_neg (by omega), mul_zero]
        · rw [dif_neg hrle]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self r))
  have hT1R : (∑ s1 ∈ Finset.range (s + 1),
      rightOp n (2 * n - 2) (s - s1)
        (iMap n r s1 xs m (finTake s1 ys)) (finDrop s1 ys) k 0 0) =
      (if h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        (ys ⟨s - 1, by omega⟩).1 * (-1 : ℂ) ^ (s - 1) * prod2 (finTake (s - 1) ys) *
          ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.1 else 0) +
      (if k.val + 2 * n - 1 = r + s ∧ r ≤ 2 * n - 1 then
        ((if r ≤ k.val then (2 * (n : ℂ) - 1 - (k.val : ℂ))
          else (2 * (n : ℂ) - 1 - (r : ℂ))) / (2 * (n : ℂ))) *
        prod2 xs * prod2 ys * m.2 else 0) := by
    simp only [rightOp_00, Finset.sum_add_distrib]
    congr 1
    · by_cases hs : 1 ≤ s
      · rw [Finset.sum_eq_single (s - 1)]
        · rw [dif_pos (by omega : s - (s - 1) = 1), iMap_00 hn]
          by_cases h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s
          · have hdy : finDrop (s - 1) ys ⟨0, by omega⟩ = ys ⟨s - 1, by omega⟩ := by
              simp [finDrop, show 0 < s by omega]
            rw [dif_pos h, if_pos ⟨h.1, by omega⟩, hdy, show k.val = s - 1 by omega]; ring
          · rw [dif_neg h, if_neg (by omega), mul_zero]
        · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; rw [dif_neg (by omega)]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega)]
        refine Finset.sum_eq_zero fun s1 hs1 => ?_
        rw [Finset.mem_range] at hs1; rw [dif_neg (by omega)]
    · by_cases hsum : k.val + 2 * n - 1 = r + s ∧ r ≤ 2 * n - 1
      · rw [if_pos hsum]
        have hterm : ∀ s1 ∈ Finset.range (s + 1),
            (if h : 1 ≤ s - s1 ∧ s - s1 ≤ 2 * n - 1 ∧
                k.val + (2 * n - 1 - (s - s1)) ≤ 2 * n - 2 then
              prod2 (finDrop s1 ys) *
                (-1 : ℂ) ^ (k.val + (2 * n - 1 - (s - s1))) *
                iMap n r s1 xs m (finTake s1 ys)
                  ⟨k.val + (2 * n - 1 - (s - s1)), by omega⟩ 0 1 else 0) =
            if k.val ≤ r + s1 ∧ r + s1 ≤ 2 * n - 2 then
              (1 / (2 * (n : ℂ))) * prod2 xs * prod2 ys * m.2 else 0 := by
          intro s1 hs1
          rw [Finset.mem_range] at hs1
          by_cases hc : k.val ≤ r + s1 ∧ r + s1 ≤ 2 * n - 2
          · have hh : 1 ≤ s - s1 ∧ s - s1 ≤ 2 * n - 1 ∧
                k.val + (2 * n - 1 - (s - s1)) ≤ 2 * n - 2 := by omega
            rw [dif_pos hh, if_pos hc, iMap_01 hn, if_pos (by dsimp; omega)]
            have hpy := prod2_take_mul_drop s1 (by omega) ys
            have hsq : (-1 : ℂ) ^ (k.val + (2 * n - 1 - (s - s1))) *
                (-1 : ℂ) ^ (r + s1) = 1 := by
              rw [← pow_add,
                  pow_neg_one_parity (k.val + (2 * n - 1 - (s - s1)) + (r + s1)) 0
                    (by omega)]
              norm_num
            calc _ = ((-1 : ℂ) ^ (k.val + (2 * n - 1 - (s - s1))) * (-1 : ℂ) ^ (r + s1)) *
                  (prod2 (finTake s1 ys) * prod2 (finDrop s1 ys)) *
                  ((1 / (2 * (n : ℂ))) * prod2 xs * m.2) := by ring
              _ = _ := by rw [hsq, hpy]; ring
          · rw [if_neg hc]
            by_cases hh : 1 ≤ s - s1 ∧ s - s1 ≤ 2 * n - 1 ∧
                k.val + (2 * n - 1 - (s - s1)) ≤ 2 * n - 2
            · exfalso; omega
            · rw [dif_neg hh]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        by_cases hrk : r ≤ k.val
        · rw [if_pos hrk]
          have hfilt : (Finset.range (s + 1)).filter
              (fun s1 => k.val ≤ r + s1 ∧ r + s1 ≤ 2 * n - 2) =
              Finset.Icc (k.val - r) (2 * n - 2 - r) := by
            ext s1; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
          rw [hfilt, Nat.card_Icc]
          have hcast : ((2 * n - 2 - r + 1 - (k.val - r) : ℕ) : ℂ) =
              2 * (n : ℂ) - 1 - (k.val : ℂ) := by
            have hnat : 2 * n - 2 - r + 1 - (k.val - r) + 1 + k.val = 2 * n := by omega
            have hc := congrArg (fun t : ℕ => (t : ℂ)) hnat
            push_cast at hc; linear_combination hc
          rw [hcast]; ring
        · rw [if_neg hrk]
          have hfilt : (Finset.range (s + 1)).filter
              (fun s1 => k.val ≤ r + s1 ∧ r + s1 ≤ 2 * n - 2) =
              Finset.range (2 * n - 1 - r) := by
            ext s1; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt, Finset.card_range]
          have hcast : ((2 * n - 1 - r : ℕ) : ℂ) = 2 * (n : ℂ) - 1 - (r : ℂ) := by
            have hnat : (2 * n - 1 - r) + 1 + r = 2 * n := by omega
            have hc := congrArg (fun t : ℕ => (t : ℂ)) hnat
            push_cast at hc; linear_combination hc
          rw [hcast]; ring
      · rw [if_neg hsum]
        refine Finset.sum_eq_zero fun s1 hs1 => ?_
        rw [Finset.mem_range] at hs1
        by_cases hh : 1 ≤ s - s1 ∧ s - s1 ≤ 2 * n - 1 ∧
            k.val + (2 * n - 1 - (s - s1)) ≤ 2 * n - 2
        · rw [dif_pos hh, iMap_01 hn, if_neg (by dsimp; omega), mul_zero]
        · rw [dif_neg hh]
  rw [hT1L, hT1R, hT2, hT3, hT4, sub_zero]
  clear hT1L hT1R hT2 hT3 hT4
  -- Cancel all 3 parts: (r = 1 ∧ k = s), (r = 0 ∧ 1 ≤ s ∧ k + 1 = s), (k + 2n - 1 = r + s)
  have hpart3 :
      (if k.val + 2 * n - 1 = r + s ∧ k.val < r ∧ r ≤ 2 * n - 1 then
        prod2 xs * prod2 ys * ((2 * (n : ℂ) - 1 - (s : ℂ)) / (2 * (n : ℂ))) * m.2 else 0) +
      (if k.val + 2 * n - 1 = r + s ∧ r ≤ 2 * n - 1 then
        ((if r ≤ k.val then (2 * (n : ℂ) - 1 - (k.val : ℂ))
          else (2 * (n : ℂ) - 1 - (r : ℂ))) / (2 * (n : ℂ))) *
        prod2 xs * prod2 ys * m.2 else 0) -
      (if k.val + 2 * n - 1 = r + s ∧ r ≤ 2 * n - 1 then
        prod2 xs * prod2 ys * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.2
       else 0) = 0 := by
    by_cases hsum : k.val + 2 * n - 1 = r + s ∧ r ≤ 2 * n - 1
    · by_cases hrk : r ≤ k.val
      · rw [if_neg (by omega), if_pos hsum, if_pos hrk, if_pos hsum]; ring
      · have hlt : k.val < r := by omega
        have hcast : (s : ℂ) = (k.val : ℂ) + 2 * (n : ℂ) - 1 - (r : ℂ) := by
          have hnat : r + s + 1 = k.val + 2 * n := by omega
          have hc := congrArg (fun t : ℕ => (t : ℂ)) hnat
          push_cast at hc; linear_combination hc
        rw [if_pos ⟨hsum.1, hlt, hsum.2⟩, if_pos hsum, if_neg hrk, if_pos hsum, hcast]
        field_simp [h2n_ne]; ring
    · rw [if_neg (fun hh => hsum ⟨hh.1, hh.2.2⟩), if_neg hsum, if_neg hsum]; ring
  have hpart2 :
      (if h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        (ys ⟨s - 1, by omega⟩).1 * (-1 : ℂ) ^ (s - 1) * prod2 (finTake (s - 1) ys) *
          ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.1 else 0) -
      (if h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        prod2 (finDrop 1 ys) * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) *
          (m.1 * (ys ⟨0, by omega⟩).1) else 0) -
      (if h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        -(((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.1) *
          ((ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) -
           (-1 : ℂ) ^ (s - 1) * (ys ⟨s - 1, by omega⟩).1 * prod2 (finTake (s - 1) ys))
      else 0) = 0 := by
    by_cases h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s
    · rw [dif_pos h, dif_pos h, dif_pos h]; ring
    · rw [dif_neg h, dif_neg h, dif_neg h]; ring
  have hpart1 :
      (if h : r = 1 ∧ k.val = s then
        (xs ⟨0, by omega⟩).1 * prod2 ys *
          ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.1 else 0) -
      (if h : r = 1 ∧ k.val = s then
        prod2 ys * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) *
          ((xs ⟨0, by omega⟩).1 * m.1) else 0) = 0 := by
    by_cases h : r = 1 ∧ k.val = s
    · simp [h]; ring
    · simp [h]
  linear_combination hpart1 + hpart2 + hpart3

private lemma i_closed_01 {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ) (ys : Fin s → ℂ × ℂ) (k : Fin (2 * n - 2 + 1)) :
    (∑ r1 ∈ Finset.range (r + 1),
        leftOp n (2 * n - 2) r1 (finTake r1 xs)
          (iMap n (r - r1) s (finDrop r1 xs) m ys) k 0 1) +
      (∑ s1 ∈ Finset.range (s + 1),
        rightOp n (2 * n - 2) (s - s1)
          (iMap n r s1 xs m (finTake s1 ys)) (finDrop s1 ys) k 0 1) -
      (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        iMap n r1 (s - s1) (fun i => -finTake r1 xs i)
          (stdDiagMu n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys))
          (finDrop s1 ys) k 0 1) -
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        iMap n (r - j + 1) s
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) m ys k 0 1) -
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        iMap n r (s - j + 1) (fun t => -xs t) (-m)
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 0 1) = 0 := by
  have h2n_ne : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hkl : k.val ≤ 2 * n - 2 := by have := k.isLt; omega
  have hT3 : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
      iMap n (r - j + 1) s
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) m ys k 0 1) =
      if h : 1 ≤ r ∧ k.val + 1 = r + s then
        prod2 ys * ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.2 *
          ((xs ⟨0, by omega⟩).1 * prod2 (finDrop 1 xs) -
           (-1 : ℂ) ^ (r - 1) * (xs ⟨r - 1, by omega⟩).1 * prod2 (finTake (r - 1) xs))
      else 0 := by
    have hstep : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.Icc 1 (r - i),
        iMap n (r - j + 1) s
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) m ys k 0 1 =
        (prod2 ys * ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.2) *
        (if k.val + j = r + s + 1 then
          prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) else 0) := by
      intro i hi j hj
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      rw [iMap_01 hn]
      by_cases h : k.val = r - j + 1 + s
      · rw [if_pos h, if_pos (by omega), ← h]; ring
      · rw [if_neg h, if_neg (by omega), mul_zero]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hstep i hi j hj]
    simp only [← Finset.mul_sum]
    rw [sum_prod2_insert_stdM_ite hn (fun j => k.val + j = r + s + 1) xs]
    by_cases h : 1 ≤ r ∧ k.val + 1 = r + s
    · rw [dif_pos h, dif_pos ⟨h.1, by omega⟩]
    · rw [dif_neg h, dif_neg (by omega), mul_zero]
  have hT4 : (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
      iMap n r (s - j + 1) (fun t => -xs t) (-m)
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 0 1) =
      if h : 1 ≤ s ∧ k.val + 1 = r + s then
        -((-1 : ℂ) ^ r * prod2 xs * ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.2) *
          ((ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) -
           (-1 : ℂ) ^ (s - 1) * (ys ⟨s - 1, by omega⟩).1 * prod2 (finTake (s - 1) ys))
      else 0 := by
    have hstep : ∀ i ∈ Finset.range s, ∀ j ∈ Finset.Icc 1 (s - i),
        iMap n r (s - j + 1) (fun t => -xs t) (-m)
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 0 1 =
        (-((-1 : ℂ) ^ r * prod2 xs * ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.2)) *
        (if k.val + j = r + s + 1 then
          prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) else 0) := by
      intro i hi j hj
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      rw [iMap_01 hn, prod2_neg]
      by_cases h : k.val = r + (s - j + 1)
      · rw [if_pos h, if_pos (by omega), ← h]; simp; ring
      · rw [if_neg h, if_neg (by omega), mul_zero]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hstep i hi j hj]
    simp only [← Finset.mul_sum]
    rw [sum_prod2_insert_stdM_ite hn (fun j => k.val + j = r + s + 1) ys]
    by_cases h : 1 ≤ s ∧ k.val + 1 = r + s
    · rw [dif_pos h, dif_pos ⟨h.1, by omega⟩]
    · rw [dif_neg h, dif_neg (by omega), mul_zero]
  have hT2 : (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
      iMap n r1 (s - s1) (fun i => -finTake r1 xs i)
        (stdDiagMu n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys))
        (finDrop s1 ys) k 0 1) =
      (if h : 1 ≤ r ∧ k.val + 1 = r + s then
        (-1 : ℂ) ^ (r - 1) * prod2 (finTake (r - 1) xs) * prod2 ys *
          ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) *
          ((xs ⟨r - 1, by omega⟩).1 * m.2 + (xs ⟨r - 1, by omega⟩).2 * m.1) else 0) +
      (if h : 1 ≤ s ∧ k.val + 1 = r + s then
        (-1 : ℂ) ^ r * prod2 xs * prod2 (finDrop 1 ys) *
          ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) *
          (m.1 * (ys ⟨0, by omega⟩).2 + m.2 * (ys ⟨0, by omega⟩).1) else 0) := by
    have hstep : ∀ r1 ∈ Finset.range (r + 1), ∀ s1 ∈ Finset.range (s + 1),
        iMap n r1 (s - s1) (fun i => -finTake r1 xs i)
          (stdDiagMu n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys))
          (finDrop s1 ys) k 0 1 =
        (if h : 1 ≤ r ∧ r1 = r - 1 ∧ s1 = 0 ∧ k.val + 1 = r + s then
          (-1 : ℂ) ^ (r - 1) * prod2 (finTake (r - 1) xs) * prod2 ys *
            ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) *
            ((xs ⟨r - 1, by omega⟩).1 * m.2 + (xs ⟨r - 1, by omega⟩).2 * m.1) else 0) +
        (if h : 1 ≤ s ∧ r1 = r ∧ s1 = 1 ∧ k.val + 1 = r + s then
          (-1 : ℂ) ^ r * prod2 xs * prod2 (finDrop 1 ys) *
            ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) *
            (m.1 * (ys ⟨0, by omega⟩).2 + m.2 * (ys ⟨0, by omega⟩).1) else 0) := by
      intro r1 hr1 s1 hs1
      rw [Finset.mem_range] at hr1 hs1
      rw [iMap_01 hn, stdDiagMu_snd hn, prod2_neg]
      by_cases hk : k.val = r1 + (s - s1)
      · rw [if_pos hk, ← hk]
        by_cases h1 : r - r1 = 1 ∧ s1 = 0
        · have hrpos : 1 ≤ r := by omega
          have hr1e : r1 = r - 1 := by omega
          have hs1e : s1 = 0 := h1.2
          rw [dif_pos h1, dif_neg (by omega : ¬(r - r1 = 0 ∧ s1 = 1)), add_zero,
              dif_pos ⟨hrpos, hr1e, hs1e, by omega⟩,
              dif_neg (by omega : ¬(1 ≤ s ∧ r1 = r ∧ s1 = 1 ∧ _)), add_zero]
          subst r1; subst s1
          have hdy : finDrop 0 ys = ys := funext fun i => by simp [finDrop]
          have hdx : finDrop (r - 1) xs ⟨0, by omega⟩ = xs ⟨r - 1, by omega⟩ := by
            simp [finDrop, show 0 < r by omega]
          rw [hdy, hdx]
        · by_cases h2 : r - r1 = 0 ∧ s1 = 1
          · have hspos : 1 ≤ s := by omega
            have hr1e : r1 = r := by omega
            have hs1e : s1 = 1 := h2.2
            rw [dif_neg h1, zero_add, dif_pos h2,
                dif_neg (by omega : ¬(1 ≤ r ∧ r1 = r - 1 ∧ s1 = 0 ∧ _)), zero_add,
                dif_pos ⟨hspos, hr1e, hs1e, by omega⟩]
            subst r1; subst s1
            have htx : finTake r xs = xs := funext fun i => by simp [finTake, i.isLt]
            have hty : finTake 1 ys ⟨0, by omega⟩ = ys ⟨0, by omega⟩ := by
              simp [finTake, show 0 < s by omega]
            rw [htx, hty]
          · rw [dif_neg h1, dif_neg h2, add_zero, mul_zero,
                dif_neg (by omega), dif_neg (by omega), add_zero]
      · rw [if_neg hk, dif_neg (by omega), dif_neg (by omega), add_zero]
    rw [Finset.sum_congr rfl fun r1 hr1 => Finset.sum_congr rfl fun s1 hs1 =>
          hstep r1 hr1 s1 hs1]
    simp only [Finset.sum_add_distrib]
    congr 1
    · by_cases hr : 1 ≤ r
      · rw [Finset.sum_eq_single (r - 1)]
        · rw [Finset.sum_eq_single 0]
          · simp [hr]
          · intro s1 _ hne; simp [hne]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos s))
        · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega)]
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [hr]
    · by_cases hs : 1 ≤ s
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single 1]
          · simp [hs]
          · intro s1 _ hne; simp [hne]
          · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
        · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self r))
      · rw [dif_neg (by omega)]
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_; simp [hs]
  have hT1L : (∑ r1 ∈ Finset.range (r + 1),
      leftOp n (2 * n - 2) r1 (finTake r1 xs)
        (iMap n (r - r1) s (finDrop r1 xs) m ys) k 0 1) =
      (if h : 1 ≤ r ∧ k.val + 1 = r + s then
        (xs ⟨0, by omega⟩).1 * prod2 (finDrop 1 xs) * prod2 ys *
          ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.2 else 0) +
      (if s = 0 ∧ 1 ≤ r ∧ k.val + 1 = r then
        prod2 xs * (1 / (2 * (n : ℂ))) * m.1 else 0) := by
    simp only [leftOp_01, Finset.sum_add_distrib]
    congr 1
    · by_cases hr : 1 ≤ r
      · rw [Finset.sum_eq_single 1]
        · rw [dif_pos rfl, iMap_01 hn]
          by_cases hk : k.val + 1 = r + s
          · have ht : finTake 1 xs ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by
              simp [finTake, show 0 < r by omega]
            rw [dif_pos ⟨hr, hk⟩, if_pos (by omega), ht, show r - 1 + s = k.val by omega]; ring
          · rw [dif_neg (by omega), if_neg (by omega), mul_zero]
        · intro r1 _ hne; rw [dif_neg hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega)]
        refine Finset.sum_eq_zero fun r1 hr1 => ?_
        rw [Finset.mem_range] at hr1; rw [dif_neg (by omega)]
    · rw [Finset.sum_eq_single r]
      · by_cases h : s = 0 ∧ 1 ≤ r ∧ k.val + 1 = r
        · have hrle : 1 ≤ r ∧ r ≤ 2 * n - 1 ∧
              k.val + (2 * n - 1 - r) ≤ 2 * n - 2 := by omega
          have htx : finTake r xs = xs := funext fun i => by simp [finTake, i.isLt]
          rw [if_pos h, dif_pos hrle, iMap_11 hn,
              if_pos ⟨by omega, h.1, by dsimp; omega⟩, htx]; ring
        · rw [if_neg h]
          by_cases hrle : 1 ≤ r ∧ r ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - r) ≤ 2 * n - 2
          · rw [dif_pos hrle, iMap_11 hn, if_neg (by dsimp; omega), mul_zero]
          · rw [dif_neg hrle]
      · intro r1 hr1 hne
        rw [Finset.mem_range] at hr1
        by_cases hrle : 1 ≤ r1 ∧ r1 ≤ 2 * n - 1 ∧ k.val + (2 * n - 1 - r1) ≤ 2 * n - 2
        · rw [dif_pos hrle, iMap_11 hn, if_neg (by omega), mul_zero]
        · rw [dif_neg hrle]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self r))
  have hT1R : (∑ s1 ∈ Finset.range (s + 1),
      rightOp n (2 * n - 2) (s - s1)
        (iMap n r s1 xs m (finTake s1 ys)) (finDrop s1 ys) k 0 1) =
      (if r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s ∧ k.val + 1 ≤ 2 * n - 2 then
        (-1 : ℂ) ^ s * prod2 ys *
          ((2 * (n : ℂ) - 1 - (s : ℂ)) / (2 * (n : ℂ))) * m.1 else 0) +
      (if h : 1 ≤ s ∧ k.val + 1 = r + s then
        (ys ⟨s - 1, by omega⟩).1 * prod2 xs * prod2 (finTake (s - 1) ys) *
          (1 / (2 * (n : ℂ))) * m.2 +
        (if r = 0 then
          (-1 : ℂ) ^ (s - 1) * prod2 ys *
            ((2 * (n : ℂ) - (s : ℂ)) / (2 * (n : ℂ))) * m.1 else 0) else 0) := by
    simp only [rightOp_01, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single s]
      · by_cases h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s ∧ k.val + 1 ≤ 2 * n - 2
        · have hts : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
          rw [if_pos h, dif_pos ⟨by omega, h.2.2.2⟩, iMap_00 hn,
              if_pos ⟨h.1, by dsimp; omega⟩, hts, h.2.2.1]; ring
        · rw [if_neg h]
          by_cases hh : s - s = 0 ∧ k.val + 1 ≤ 2 * n - 2
          · rw [dif_pos hh, iMap_00 hn, if_neg (by dsimp; omega), mul_zero]
          · rw [dif_neg hh]
      · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; rw [dif_neg (by omega)]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self s))
    · by_cases hs : 1 ≤ s
      · rw [Finset.sum_eq_single (s - 1)]
        · rw [dif_pos (by omega : s - (s - 1) = 1), iMap_01 hn, iMap_00 hn]
          by_cases hk : k.val + 1 = r + s
          · have hdy : finDrop (s - 1) ys ⟨0, by omega⟩ = ys ⟨s - 1, by omega⟩ := by
              simp [finDrop, show 0 < s by omega]
            have hsq : (-1 : ℂ) ^ k.val * (-1 : ℂ) ^ k.val = 1 := by
              rw [← pow_add, pow_neg_one_parity (k.val + k.val) 0 (by omega)]; norm_num
            rw [dif_pos ⟨hs, hk⟩, if_pos (by omega : k.val = r + (s - 1)), hdy,
                show r + (s - 1) = k.val by omega]
            by_cases hr0 : r = 0
            · subst hr0
              have hpy : prod2 (finTake (s - 1) ys) * (ys ⟨s - 1, by omega⟩).2 = prod2 ys :=
                prod2_take_pred_mul hs ys
              have hcast : ((s - 1 : ℕ) : ℂ) = (s : ℂ) - 1 := by
                rw [Nat.cast_sub hs, Nat.cast_one]
              have hkp : (-1 : ℂ) ^ k.val = (-1 : ℂ) ^ (s - 1) := by congr 1; omega
              rw [if_pos ⟨rfl, by omega⟩, if_pos rfl, hkp, hcast]
              calc _ = ((ys ⟨s - 1, by omega⟩).1 * prod2 xs * prod2 (finTake (s - 1) ys) *
                    (1 / (2 * (n : ℂ))) * m.2) * ((-1 : ℂ) ^ (s - 1) * (-1 : ℂ) ^ (s - 1)) +
                    (-1 : ℂ) ^ (s - 1) *
                      (prod2 (finTake (s - 1) ys) * (ys ⟨s - 1, by omega⟩).2) *
                      ((2 * (n : ℂ) - (s : ℂ)) / (2 * (n : ℂ))) * m.1 := by ring
                _ = _ := by
                  have hsq' : (-1 : ℂ) ^ (s - 1) * (-1 : ℂ) ^ (s - 1) = 1 := by
                    rw [← pow_add, pow_neg_one_parity _ 0 (by omega)]; norm_num
                  rw [hsq', hpy]; ring
            · rw [if_neg (by omega : ¬(r = 0 ∧ k.val = s - 1)), if_neg hr0, mul_zero,
                  add_zero, add_zero]
              calc _ = ((ys ⟨s - 1, by omega⟩).1 * prod2 xs * prod2 (finTake (s - 1) ys) *
                    (1 / (2 * (n : ℂ))) * m.2) * ((-1 : ℂ) ^ k.val * (-1 : ℂ) ^ k.val) := by
                    ring
                _ = _ := by rw [hsq, mul_one]
          · rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
        · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; rw [dif_neg (by omega)]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega)]
        refine Finset.sum_eq_zero fun s1 hs1 => ?_
        rw [Finset.mem_range] at hs1; rw [dif_neg (by omega)]
  rw [hT1L, hT1R, hT2, hT3, hT4]
  clear hT1L hT1R hT2 hT3 hT4
  by_cases hk : k.val + 1 = r + s
  · by_cases hr : 1 ≤ r <;> by_cases hs : 1 ≤ s
    · have hrne : r ≠ 0 := by omega
      have hsne : s ≠ 0 := by omega
      have hpx : prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).2 = prod2 xs :=
        prod2_take_pred_mul hr xs
      have hpy : (ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys) = prod2 ys :=
        prod2_drop1_mul hs ys
      have hpr : (-1 : ℂ) ^ r = -((-1 : ℂ) ^ (r - 1)) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
        ring
      have hps : (-1 : ℂ) ^ r * (-1 : ℂ) ^ k.val * (-1 : ℂ) ^ (s - 1) = 1 := by
        rw [← pow_add, ← pow_add,
            pow_neg_one_parity (r + k.val + (s - 1)) 0 (by omega)]; norm_num
      simp only [hr, hs, hk, hrne, hsne, and_self, false_and, ↓reduceIte, ↓reduceDIte]
      rw [show (-1 : ℂ) ^ (r - 1) * prod2 (finTake (r - 1) xs) * prod2 ys *
            ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) *
            ((xs ⟨r - 1, by omega⟩).1 * m.2 + (xs ⟨r - 1, by omega⟩).2 * m.1) =
            (-1 : ℂ) ^ (r - 1) * prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).1 *
              prod2 ys * ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.2 +
            (-1 : ℂ) ^ (r - 1) * (prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).2) *
              prod2 ys * ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.1 by ring, hpx,
          show (-1 : ℂ) ^ r * prod2 xs * prod2 (finDrop 1 ys) *
            ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) *
            (m.1 * (ys ⟨0, by omega⟩).2 + m.2 * (ys ⟨0, by omega⟩).1) =
            (-1 : ℂ) ^ r * prod2 xs * ((ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys)) *
              ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.1 +
            (-1 : ℂ) ^ r * prod2 xs * (ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) *
              ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.2 by ring, hpy, hpr]
      calc _ = (1 - (-1 : ℂ) ^ r * (-1 : ℂ) ^ k.val * (-1 : ℂ) ^ (s - 1)) *
            ((ys ⟨s - 1, by omega⟩).1 * prod2 xs * prod2 (finTake (s - 1) ys) *
              (1 / (2 * (n : ℂ))) * m.2) := by rw [hpr]; ring
        _ = 0 := by rw [hps]; ring
    · -- r ≥ 1, s = 0
      have hs0 : s = 0 := by omega
      subst hs0
      have hrne : r ≠ 0 := by omega
      have hpx : prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).2 = prod2 xs :=
        prod2_take_pred_mul hr xs
      have hsq : (-1 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ k.val = 1 := by
        rw [← pow_add, pow_neg_one_parity (r - 1 + k.val) 0 (by omega)]; norm_num
      simp only [hr, hs, hk, hrne, and_self, false_and, prod2_zero, add_zero,
        ↓reduceIte, ↓reduceDIte]
      rw [show (-1 : ℂ) ^ (r - 1) * prod2 (finTake (r - 1) xs) * 1 *
            ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) *
            ((xs ⟨r - 1, by omega⟩).1 * m.2 + (xs ⟨r - 1, by omega⟩).2 * m.1) =
            (-1 : ℂ) ^ (r - 1) * prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).1 *
              ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.2 +
            (-1 : ℂ) ^ (r - 1) * (prod2 (finTake (r - 1) xs) * (xs ⟨r - 1, by omega⟩).2) *
              ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.1 by ring, hpx]
      calc _ = (1 - (-1 : ℂ) ^ (r - 1) * (-1 : ℂ) ^ k.val) *
            (prod2 xs * (1 / (2 * (n : ℂ))) * m.1) := by ring
        _ = 0 := by rw [hsq]; ring
    · -- r = 0, s ≥ 1
      have hr0 : r = 0 := by omega
      subst hr0
      have hpy : (ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys) = prod2 ys :=
        prod2_drop1_mul hs ys
      have hks : k.val = s - 1 := by omega
      have hsq : (-1 : ℂ) ^ (s - 1) * (-1 : ℂ) ^ (s - 1) = 1 := by
        rw [← pow_add, pow_neg_one_parity _ 0 (by omega)]; norm_num
      have hps : (-1 : ℂ) ^ s = -((-1 : ℂ) ^ (s - 1)) := by
        conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
        ring
      have hks1 : s - 1 + 1 = s := by omega
      simp only [hr, hs, hks, hks1, prod2_zero, zero_add, pow_zero, true_and, false_and,
        and_false, ↓reduceIte, ↓reduceDIte]
      rw [show 1 * 1 * prod2 (finDrop 1 ys) *
            ((-1 : ℂ) ^ (s - 1) / (2 * (n : ℂ))) *
            (m.1 * (ys ⟨0, by omega⟩).2 + m.2 * (ys ⟨0, by omega⟩).1) =
            ((ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys)) *
              ((-1 : ℂ) ^ (s - 1) / (2 * (n : ℂ))) * m.1 +
            (ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) *
              ((-1 : ℂ) ^ (s - 1) / (2 * (n : ℂ))) * m.2 by ring, hpy]
      by_cases htop : s ≤ 2 * n - 2
      · rw [if_pos htop, hps]
        calc _ = (1 - (-1 : ℂ) ^ (s - 1) * (-1 : ℂ) ^ (s - 1)) *
              ((ys ⟨s - 1, by omega⟩).1 * prod2 (finTake (s - 1) ys) *
                (1 / (2 * (n : ℂ))) * m.2) := by field_simp [h2n_ne]; ring
          _ = 0 := by rw [hsq]; ring
      · have hs2n : (s : ℂ) = 2 * (n : ℂ) - 1 := by
          have hnat : s + 1 = 2 * n := by omega
          have hc := congrArg (fun t : ℕ => (t : ℂ)) hnat
          push_cast at hc; linear_combination hc
        rw [if_neg htop, hs2n]
        calc _ = (1 - (-1 : ℂ) ^ (s - 1) * (-1 : ℂ) ^ (s - 1)) *
              ((ys ⟨s - 1, by omega⟩).1 * prod2 (finTake (s - 1) ys) *
                (1 / (2 * (n : ℂ))) * m.2) := by field_simp [h2n_ne]; ring
          _ = 0 := by rw [hsq]; ring
    · omega
  · rw [dif_neg (fun hh => hk hh.2), if_neg (by omega), if_neg (by omega),
        dif_neg (fun hh => hk hh.2), dif_neg (fun hh => hk hh.2),
        dif_neg (fun hh => hk hh.2), dif_neg (fun hh => hk hh.2),
        dif_neg (fun hh => hk hh.2)]; ring

private lemma i_closed_10 {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ) (ys : Fin s → ℂ × ℂ) (k : Fin (2 * n - 2 + 1)) :
    (∑ r1 ∈ Finset.range (r + 1),
        leftOp n (2 * n - 2) r1 (finTake r1 xs)
          (iMap n (r - r1) s (finDrop r1 xs) m ys) k 1 0) +
      (∑ s1 ∈ Finset.range (s + 1),
        rightOp n (2 * n - 2) (s - s1)
          (iMap n r s1 xs m (finTake s1 ys)) (finDrop s1 ys) k 1 0) -
      (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        iMap n r1 (s - s1) (fun i => -finTake r1 xs i)
          (stdDiagMu n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys))
          (finDrop s1 ys) k 1 0) -
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        iMap n (r - j + 1) s
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) m ys k 1 0) -
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        iMap n r (s - j + 1) (fun t => -xs t) (-m)
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 1 0) = 0 := by
  have h2n_ne : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hkl : k.val ≤ 2 * n - 2 := by have := k.isLt; omega
  have hT3 : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
      iMap n (r - j + 1) s
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) m ys k 1 0) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [iMap_10 hn]; simp
  have hT4 : (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
      iMap n r (s - j + 1) (fun t => -xs t) (-m)
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 1 0) =
      if h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        -(((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.2) *
          ((ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) -
           (-1 : ℂ) ^ (s - 1) * (ys ⟨s - 1, by omega⟩).1 * prod2 (finTake (s - 1) ys))
      else 0 := by
    have hstep : ∀ i ∈ Finset.range s, ∀ j ∈ Finset.Icc 1 (s - i),
        iMap n r (s - j + 1) (fun t => -xs t) (-m)
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 1 0 =
        (-(((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.2)) *
        (if r = 0 ∧ k.val + j = s + 1 then
          prod2 (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) else 0) := by
      intro i hi j hj
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc] at hj
      rw [iMap_10 hn]
      by_cases h : r = 0 ∧ k.val = s - j + 1
      · have hck : ((s - j + 1 : ℕ) : ℂ) = (k.val : ℂ) := by congr 1; omega
        rw [if_pos h, if_pos ⟨h.1, by omega⟩, hck]; simp; ring
      · rw [if_neg h, if_neg (by omega), mul_zero]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hstep i hi j hj]
    simp only [← Finset.mul_sum]
    rw [sum_prod2_insert_stdM_ite hn (fun j => r = 0 ∧ k.val + j = s + 1) ys]
    by_cases h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s
    · rw [dif_pos h, dif_pos ⟨h.2.1, h.1, by omega⟩]
    · rw [dif_neg h, dif_neg (by omega), mul_zero]
  have hT2 : (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
      iMap n r1 (s - s1) (fun i => -finTake r1 xs i)
        (stdDiagMu n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys))
        (finDrop s1 ys) k 1 0) =
      (if h : r = 1 ∧ k.val = s then
        prod2 ys * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) *
          ((xs ⟨0, by omega⟩).1 * m.2 + (xs ⟨0, by omega⟩).2 * m.1) else 0) +
      (if h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        prod2 (finDrop 1 ys) * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) *
          (m.1 * (ys ⟨0, by omega⟩).2 + m.2 * (ys ⟨0, by omega⟩).1) else 0) := by
    rw [Finset.sum_eq_single 0]
    · have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
      by_cases hks : k.val ≤ s
      · rw [Finset.sum_eq_single (s - k.val)]
        · rw [iMap_10 hn, if_pos ⟨rfl, by omega⟩, hdx, stdDiagMu_snd hn]
          have hcast_k : ((s - (s - k.val) : ℕ) : ℂ) = (k.val : ℂ) := by congr 1; omega
          rw [hcast_k, mul_add]
          congr 1
          · by_cases h1 : r = 1 ∧ k.val = s
            · rcases h1 with ⟨rfl, rfl⟩
              have hpy := prod2_take_mul_drop (k.val - k.val) (by omega) ys
              have hpt : prod2 (finTake (k.val - k.val) ys) = 1 :=
                Finset.prod_eq_one fun i _ => absurd i.isLt (by omega)
              rw [hpt, one_mul] at hpy
              rw [dif_pos ⟨rfl, Nat.sub_self _⟩, dif_pos ⟨rfl, rfl⟩, hpy]
            · rw [dif_neg h1, dif_neg (by omega : ¬(r - 0 = 1 ∧ s - k.val = 0)), mul_zero]
          · by_cases h2 : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s
            · have hsub : s - k.val = 1 := by omega
              have ht1 : finTake (s - k.val) ys ⟨0, by omega⟩ = ys ⟨0, by omega⟩ := by
                simp [finTake, show 0 < s by omega]
              rw [dif_pos h2, dif_pos ⟨by omega, hsub⟩, ht1, hsub]
            · rw [dif_neg h2, dif_neg (by omega : ¬(r - 0 = 0 ∧ s - k.val = 1)), mul_zero]
        · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; rw [iMap_10 hn, if_neg (by omega)]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · have hz : (∑ s1 ∈ Finset.range (s + 1),
            iMap n 0 (s - s1) (fun i => -finTake 0 xs i)
              (stdDiagMu n (r - 0) s1 (finDrop 0 xs) m (finTake s1 ys))
              (finDrop s1 ys) k 1 0) = 0 :=
          Finset.sum_eq_zero fun s1 _ => by rw [iMap_10 hn, if_neg (by omega)]
        rw [hz, dif_neg (by omega), dif_neg (by omega), add_zero]
    · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; rw [iMap_10 hn]; simp [hne]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
  have hT1L : (∑ r1 ∈ Finset.range (r + 1),
      leftOp n (2 * n - 2) r1 (finTake r1 xs)
        (iMap n (r - r1) s (finDrop r1 xs) m ys) k 1 0) =
      (if r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s ∧ k.val + 1 ≤ 2 * n - 2 then
        prod2 ys * ((2 * (n : ℂ) - 1 - (s : ℂ)) / (2 * (n : ℂ))) * m.1 else 0) +
      (if h : r = 1 ∧ k.val = s then
        prod2 ys * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) *
          ((xs ⟨0, by omega⟩).1 * m.2 + (xs ⟨0, by omega⟩).2 * m.1) else 0) := by
    simp only [leftOp_10, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0]
      · have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
        by_cases h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s ∧ k.val + 1 ≤ 2 * n - 2
        · rw [if_pos h, dif_pos ⟨rfl, h.2.2.2⟩, iMap_00 hn,
              if_pos ⟨by omega, by dsimp; omega⟩]
        · rw [if_neg h]
          by_cases hh : (0 : ℕ) = 0 ∧ k.val + 1 ≤ 2 * n - 2
          · rw [dif_pos hh, iMap_00 hn, if_neg (by dsimp; omega)]
          · rw [dif_neg hh]
      · intro r1 _ hne; rw [dif_neg (by omega)]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
    · by_cases hr : 1 ≤ r
      · rw [Finset.sum_eq_single 1]
        · rw [dif_pos rfl, iMap_10 hn, iMap_00 hn]
          by_cases h : r = 1 ∧ k.val = s
          · rcases h with ⟨rfl, rfl⟩
            have ht : finTake 1 xs ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by simp [finTake]
            rw [dif_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, ht]; ring
          · rw [dif_neg h, if_neg (by omega), if_neg (by omega)]; ring
        · intro r1 _ hne; rw [dif_neg hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega)]
        refine Finset.sum_eq_zero fun r1 hr1 => ?_
        rw [Finset.mem_range] at hr1; rw [dif_neg (by omega)]
  have hT1R : (∑ s1 ∈ Finset.range (s + 1),
      rightOp n (2 * n - 2) (s - s1)
        (iMap n r s1 xs m (finTake s1 ys)) (finDrop s1 ys) k 1 0) =
      (if h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        (ys ⟨s - 1, by omega⟩).1 * (-1 : ℂ) ^ (s - 1) * prod2 (finTake (s - 1) ys) *
          ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.2 else 0) +
      (if r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        prod2 ys * (1 / (2 * (n : ℂ))) * m.1 else 0) := by
    simp only [rightOp_10, Finset.sum_add_distrib]
    congr 1
    · by_cases hs : 1 ≤ s
      · rw [Finset.sum_eq_single (s - 1)]
        · rw [dif_pos (by omega : s - (s - 1) = 1), iMap_10 hn]
          by_cases h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s
          · have hdy : finDrop (s - 1) ys ⟨0, by omega⟩ = ys ⟨s - 1, by omega⟩ := by
              simp [finDrop, show 0 < s by omega]
            rw [dif_pos h, if_pos ⟨h.1, by omega⟩, hdy, show k.val = s - 1 by omega]; ring
          · rw [dif_neg h, if_neg (by omega), mul_zero]
        · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; rw [dif_neg (by omega)]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega)]
        refine Finset.sum_eq_zero fun s1 hs1 => ?_
        rw [Finset.mem_range] at hs1; rw [dif_neg (by omega)]
    · rw [Finset.sum_eq_single 0]
      · by_cases h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s
        · have hh : 1 ≤ s - 0 ∧ s - 0 ≤ 2 * n - 1 ∧
              k.val + (2 * n - 1 - (s - 0)) ≤ 2 * n - 2 := by omega
          have hdy : finDrop 0 ys = ys := funext fun i => by simp [finDrop]
          have hpe : (-1 : ℂ) ^ (k.val + (2 * n - 1 - (s - 0))) = 1 := by
            rw [pow_neg_one_parity _ 0 (by omega)]; norm_num
          rw [if_pos h, dif_pos hh, iMap_11 hn,
              if_pos ⟨h.1, rfl, by dsimp; omega⟩, hdy, hpe]; ring
        · rw [if_neg h]
          by_cases hh : 1 ≤ s - 0 ∧ s - 0 ≤ 2 * n - 1 ∧
              k.val + (2 * n - 1 - (s - 0)) ≤ 2 * n - 2
          · rw [dif_pos hh, iMap_11 hn, if_neg (by dsimp; omega), mul_zero]
          · rw [dif_neg hh]
      · intro s1 hs1 hne
        rw [Finset.mem_range] at hs1
        by_cases hh : 1 ≤ s - s1 ∧ s - s1 ≤ 2 * n - 1 ∧
            k.val + (2 * n - 1 - (s - s1)) ≤ 2 * n - 2
        · rw [dif_pos hh, iMap_11 hn, if_neg (by omega), mul_zero]
        · rw [dif_neg hh]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos s))
  rw [hT1L, hT1R, hT2, hT3, hT4, sub_zero]
  clear hT1L hT1R hT2 hT3 hT4
  have h1 : (if h : r = 1 ∧ k.val = s then
        prod2 ys * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) *
          ((xs ⟨0, by omega⟩).1 * m.2 + (xs ⟨0, by omega⟩).2 * m.1) else 0) -
      (if h : r = 1 ∧ k.val = s then
        prod2 ys * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) *
          ((xs ⟨0, by omega⟩).1 * m.2 + (xs ⟨0, by omega⟩).2 * m.1) else 0) = 0 := sub_self _
  by_cases h : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s
  · have hpy : (ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys) = prod2 ys :=
      prod2_drop1_mul h.2.1 ys
    have hcast : (s : ℂ) = (k.val : ℂ) + 1 := by
      have hc := congrArg (fun t : ℕ => (t : ℂ)) h.2.2.symm
      push_cast at hc; exact hc
    simp only [h.1, h.2.1, h.2.2, show ¬((0 : ℕ) = 1 ∧ k.val = s) by omega,
      true_and, ↓reduceIte, ↓reduceDIte]
    rw [show prod2 (finDrop 1 ys) * ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) *
          (m.1 * (ys ⟨0, by omega⟩).2 + m.2 * (ys ⟨0, by omega⟩).1) =
          ((ys ⟨0, by omega⟩).2 * prod2 (finDrop 1 ys)) *
            ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.1 +
          (ys ⟨0, by omega⟩).1 * prod2 (finDrop 1 ys) *
            ((2 * (n : ℂ) - 1 - (k.val : ℂ)) / (2 * (n : ℂ))) * m.2 by ring, hpy]
    by_cases htop : s ≤ 2 * n - 2
    · rw [if_pos htop, hcast]; field_simp [h2n_ne]; ring
    · have hk2n : (k.val : ℂ) = 2 * (n : ℂ) - 2 := by
        have hnat : k.val + 2 = 2 * n := by omega
        have hc := congrArg (fun t : ℕ => (t : ℂ)) hnat
        push_cast at hc; linear_combination hc
      rw [if_neg (by omega), hk2n]; field_simp [h2n_ne]; ring
  · simp only [h, show ¬(r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s ∧ k.val + 1 ≤ 2 * n - 2) by omega,
      ↓reduceIte, ↓reduceDIte]
    linear_combination h1

private lemma i_closed_11 {n : ℕ} (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ) (ys : Fin s → ℂ × ℂ) (k : Fin (2 * n - 2 + 1)) :
    (∑ r1 ∈ Finset.range (r + 1),
        leftOp n (2 * n - 2) r1 (finTake r1 xs)
          (iMap n (r - r1) s (finDrop r1 xs) m ys) k 1 1) +
      (∑ s1 ∈ Finset.range (s + 1),
        rightOp n (2 * n - 2) (s - s1)
          (iMap n r s1 xs m (finTake s1 ys)) (finDrop s1 ys) k 1 1) -
      (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        iMap n r1 (s - s1) (fun i => -finTake r1 xs i)
          (stdDiagMu n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys))
          (finDrop s1 ys) k 1 1) -
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        iMap n (r - j + 1) s
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) m ys k 1 1) -
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        iMap n r (s - j + 1) (fun t => -xs t) (-m)
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 1 1) = 0 := by
  have h2n_ne : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hkl : k.val ≤ 2 * n - 2 := by have := k.isLt; omega
  have hT3 : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
      iMap n (r - j + 1) s
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) m ys k 1 1) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [iMap_11 hn]; simp
  have hT4 : (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
      iMap n r (s - j + 1) (fun t => -xs t) (-m)
        (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys) k 1 1) = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [iMap_11 hn]; simp
  have hT2 : (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
      iMap n r1 (s - s1) (fun i => -finTake r1 xs i)
        (stdDiagMu n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys))
        (finDrop s1 ys) k 1 1) =
      if k.val = 2 * n - 2 then
        (1 / (2 * (n : ℂ))) * (stdDiagMu n r s xs m ys).1 else 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single s]
      · have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
        have hts : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
        rw [iMap_11 hn, hdx, hts]; simp
      · intro s1 hs1 hne; rw [Finset.mem_range] at hs1
        rw [iMap_11 hn, if_neg (by omega)]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self s))
    · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; rw [iMap_11 hn]; simp [hne]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
  have hT1L : (∑ r1 ∈ Finset.range (r + 1),
      leftOp n (2 * n - 2) r1 (finTake r1 xs)
        (iMap n (r - r1) s (finDrop r1 xs) m ys) k 1 1) =
      (if k.val + 1 ≤ 2 * n - 2 ∧ k.val + 1 = r + s then
        prod2 xs * prod2 ys * ((-1 : ℂ) ^ (r + s) / (2 * (n : ℂ))) * m.2 else 0) +
      (if h : r = 1 ∧ s = 0 ∧ k.val = 2 * n - 2 then
        (xs ⟨0, by omega⟩).1 * ((1 / (2 * (n : ℂ))) * m.1) else 0) +
      (if 1 ≤ r ∧ k.val + 1 = r + s then
        prod2 xs * prod2 ys * ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.2 else 0) := by
    simp only [leftOp_11, Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    · rw [Finset.sum_eq_single 0]
      · have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
        by_cases h : k.val + 1 ≤ 2 * n - 2 ∧ k.val + 1 = r + s
        · rw [if_pos h, dif_pos ⟨rfl, h.1⟩, iMap_01 hn, hdx, if_pos (by dsimp; omega)]
          rfl
        · rw [if_neg h]
          by_cases hh : (0 : ℕ) = 0 ∧ k.val + 1 ≤ 2 * n - 2
          · rw [dif_pos hh, iMap_01 hn, if_neg (by dsimp; omega)]
          · rw [dif_neg hh]
      · intro r1 _ hne; rw [dif_neg (by omega)]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
    · by_cases hr : 1 ≤ r
      · rw [Finset.sum_eq_single 1]
        · rw [dif_pos rfl, iMap_11 hn, iMap_01 hn]
          have ht : finTake 1 xs ⟨0, by omega⟩ = xs ⟨0, by omega⟩ := by
            simp [finTake, show 0 < r by omega]
          rw [ht]
          congr 1
          · by_cases h1 : r = 1 ∧ s = 0 ∧ k.val = 2 * n - 2
            · rcases h1 with ⟨rfl, rfl, hk⟩; simp [hk]
            · rw [dif_neg h1, if_neg (by omega), mul_zero]
          · by_cases h2 : 1 ≤ r ∧ k.val + 1 = r + s
            · have hpx : (xs ⟨0, by omega⟩).2 * prod2 (finDrop 1 xs) = prod2 xs :=
                prod2_drop1_mul hr xs
              rw [if_pos h2, if_pos (by omega : k.val = r - 1 + s),
                  show r - 1 + s = k.val by omega]
              calc _ = ((xs ⟨0, by omega⟩).2 * prod2 (finDrop 1 xs)) * prod2 ys *
                    ((-1 : ℂ) ^ k.val / (2 * (n : ℂ))) * m.2 := by ring
                _ = _ := by rw [hpx]
            · rw [if_neg h2, if_neg (by omega), mul_zero]
        · intro r1 _ hne; rw [dif_neg hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega), if_neg (by omega), add_zero]
        refine Finset.sum_eq_zero fun r1 hr1 => ?_
        rw [Finset.mem_range] at hr1; rw [dif_neg (by omega)]
  have hT1R : (∑ s1 ∈ Finset.range (s + 1),
      rightOp n (2 * n - 2) (s - s1)
        (iMap n r s1 xs m (finTake s1 ys)) (finDrop s1 ys) k 1 1) =
      (if r = 0 ∧ k.val + 1 ≤ 2 * n - 2 ∧ k.val + 1 = s then
        (-1 : ℂ) ^ s * prod2 ys *
          ((2 * (n : ℂ) - 1 - (s : ℂ)) / (2 * (n : ℂ))) * m.2 else 0) +
      (if h : r = 0 ∧ s = 1 ∧ k.val = 2 * n - 2 then
        (ys ⟨0, by omega⟩).1 * ((1 / (2 * (n : ℂ))) * m.1) else 0) +
      (if r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s then
        (-1 : ℂ) ^ k.val * prod2 ys *
          ((2 * (n : ℂ) - (s : ℂ)) / (2 * (n : ℂ))) * m.2 else 0) := by
    simp only [rightOp_11, Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    · rw [Finset.sum_eq_single s]
      · have hts : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
        by_cases h : r = 0 ∧ k.val + 1 ≤ 2 * n - 2 ∧ k.val + 1 = s
        · rw [if_pos h, dif_pos ⟨by omega, h.2.1⟩, iMap_10 hn, hts,
              if_pos ⟨h.1, by dsimp; omega⟩, h.2.2]; ring
        · rw [if_neg h]
          by_cases hh : s - s = 0 ∧ k.val + 1 ≤ 2 * n - 2
          · rw [dif_pos hh, iMap_10 hn, if_neg (by dsimp; omega), mul_zero]
          · rw [dif_neg hh]
      · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; rw [dif_neg (by omega)]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self s))
    · by_cases hs : 1 ≤ s
      · rw [Finset.sum_eq_single (s - 1)]
        · rw [dif_pos (by omega : s - (s - 1) = 1), iMap_11 hn, iMap_10 hn]
          have hdy : finDrop (s - 1) ys ⟨0, by omega⟩ = ys ⟨s - 1, by omega⟩ := by
            simp [finDrop, show 0 < s by omega]
          rw [hdy]
          congr 1
          · by_cases h1 : r = 0 ∧ s = 1 ∧ k.val = 2 * n - 2
            · rcases h1 with ⟨rfl, rfl, hk⟩
              have hpe : (-1 : ℂ) ^ (2 * n - 2) = 1 := by
                rw [pow_neg_one_parity (2 * n - 2) 0 (by omega)]; norm_num
              simp [hk, hpe]
            · rw [dif_neg h1, if_neg (by omega), mul_zero]
          · by_cases h2 : r = 0 ∧ 1 ≤ s ∧ k.val + 1 = s
            · have hpy : prod2 (finTake (s - 1) ys) * (ys ⟨s - 1, by omega⟩).2 = prod2 ys :=
                prod2_take_pred_mul hs ys
              have hcast : ((s - 1 : ℕ) : ℂ) = (s : ℂ) - 1 := by
                rw [Nat.cast_sub hs, Nat.cast_one]
              rw [if_pos h2, if_pos ⟨h2.1, by omega⟩, hcast]
              calc _ = (-1 : ℂ) ^ k.val *
                    (prod2 (finTake (s - 1) ys) * (ys ⟨s - 1, by omega⟩).2) *
                    ((2 * (n : ℂ) - (s : ℂ)) / (2 * (n : ℂ))) * m.2 := by ring
                _ = _ := by rw [hpy]
            · rw [if_neg h2, if_neg (by omega), mul_zero]
        · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; rw [dif_neg (by omega)]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
      · rw [dif_neg (by omega), if_neg (by omega), add_zero]
        refine Finset.sum_eq_zero fun s1 hs1 => ?_
        rw [Finset.mem_range] at hs1; rw [dif_neg (by omega)]
  rw [hT1L, hT1R, hT2, hT3, hT4, sub_zero, sub_zero, stdDiagMu_fst hn]
  clear hT1L hT1R hT2 hT3 hT4
  by_cases htop : k.val = 2 * n - 2
  · have hnot : ¬(2 * n - 2 + 1 ≤ 2 * n - 2) := by omega
    simp only [htop, hnot, false_and, and_false, ↓reduceIte, zero_add]
    have h1 : (if h : r = 1 ∧ s = 0 ∧ True then
          (xs ⟨0, by omega⟩).1 * (1 / (2 * (n : ℂ)) * m.1) else 0) =
        (1 / (2 * (n : ℂ))) *
          (if h : r = 1 ∧ s = 0 then (xs ⟨0, by omega⟩).1 * m.1 else 0) := by
      by_cases h : r = 1 ∧ s = 0
      · simp [h]; ring
      · simp [h]
    have h2 : (if h : r = 0 ∧ s = 1 ∧ True then
          (ys ⟨0, by omega⟩).1 * (1 / (2 * (n : ℂ)) * m.1) else 0) =
        (1 / (2 * (n : ℂ))) *
          (if h : r = 0 ∧ s = 1 then m.1 * (ys ⟨0, by omega⟩).1 else 0) := by
      by_cases h : r = 0 ∧ s = 1
      · simp [h]; ring
      · simp [h]
    have h3 : (if 1 ≤ r ∧ 2 * n - 2 + 1 = r + s then
          prod2 xs * prod2 ys * ((-1 : ℂ) ^ (2 * n - 2) / (2 * (n : ℂ))) * m.2 else 0) +
        (if r = 0 ∧ 1 ≤ s ∧ 2 * n - 2 + 1 = s then
          (-1 : ℂ) ^ (2 * n - 2) * prod2 ys *
            ((2 * (n : ℂ) - (s : ℂ)) / (2 * (n : ℂ))) * m.2 else 0) =
        (1 / (2 * (n : ℂ))) *
          (if r + 1 + s = 2 * n then prod2 xs * prod2 ys * m.2 else 0) := by
      have hpe : (-1 : ℂ) ^ (2 * n - 2) = 1 := by
        rw [pow_neg_one_parity (2 * n - 2) 0 (by omega)]; norm_num
      by_cases h2n : r + 1 + s = 2 * n
      · by_cases hr : 1 ≤ r
        · rw [if_pos ⟨hr, by omega⟩, if_neg (by omega), if_pos h2n, hpe]; ring
        · have hr0 : r = 0 := by omega
          subst hr0
          have hs2n : (s : ℂ) = 2 * (n : ℂ) - 1 := by
            have hnat : s + 1 = 2 * n := by omega
            have hc := congrArg (fun t : ℕ => (t : ℂ)) hnat
            push_cast at hc; linear_combination hc
          rw [if_neg (by omega), if_pos ⟨rfl, by omega, by omega⟩, if_pos h2n,
              prod2_zero, hpe, hs2n]; ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg h2n]; ring
    linear_combination h1 + h2 + h3
  · have hlt : k.val + 1 ≤ 2 * n - 2 := by omega
    simp only [htop, hlt, and_false, true_and, ↓reduceIte, ↓reduceDIte, add_zero, sub_zero]
    by_cases hk : k.val + 1 = r + s
    · have hp : (-1 : ℂ) ^ (r + s) = -((-1 : ℂ) ^ k.val) := by
        rw [← hk, pow_succ]; ring
      by_cases hr : 1 ≤ r
      · rw [if_pos hk, if_pos ⟨hr, hk⟩, if_neg (by omega), if_neg (by omega), hp]; ring
      · have hr0 : r = 0 := by omega
        subst hr0
        have hks : k.val + 1 = s := by omega
        have hs1 : 1 ≤ s := by omega
        have hps : (-1 : ℂ) ^ s = -((-1 : ℂ) ^ k.val) := by rw [← hks, pow_succ]; ring
        simp only [hk, hs1, prod2_zero, zero_add, one_mul, true_and, ↓reduceIte,
          show ¬(1 ≤ (0 : ℕ)) by omega, false_and, hps]
        field_simp [h2n_ne]; ring
    · rw [if_neg hk, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring

noncomputable def iHom (n : ℕ) (hn : 1 < n) :
    BimodHom (stdAn n hn) (stdDiag n hn) (truncBar n hn (2 * n - 2) le_rfl) where
  map := iMap n
  map_parity r s xs m ys := by
    change barParity (2 * n - 2) (iMap n r s xs m ys) =
      (-1 : ℂ) ^ (r + s) • iMap n r s xs m ys
    ext k a b
    rw [barParity_apply, bar_smul_apply]
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
    · rw [iMap_00 hn]; by_cases h : r = 0 ∧ k.val = s
      · rcases h with ⟨rfl, hk⟩; simp [hk]
      · simp [h]
    · rw [iMap_01 hn]; by_cases h : k.val = r + s
      · simp [h]
      · simp [h]
    · rw [iMap_10 hn]; by_cases h : r = 0 ∧ k.val = s
      · rcases h with ⟨rfl, hk⟩; simp [hk]
      · simp [h]
    · rw [iMap_11 hn]; by_cases h : r = 0 ∧ s = 0 ∧ k.val = 2 * n - 2
      · rcases h with ⟨rfl, rfl, hk⟩
        have hpe : (-1 : ℂ) ^ (2 * n - 2) = 1 := by
          rw [pow_neg_one_parity (2 * n - 2) 0 (by omega)]; norm_num
        simp [hk, hpe]
      · simp [h]
  closed r s xs m ys := by
    change (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        truncBarMu n (2 * n - 2) r1 (s - s1) (finTake r1 xs)
          (iMap n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys)) (finDrop s1 ys)) -
      (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
        iMap n r1 (s - s1) (fun i => -finTake r1 xs i)
          (stdDiagMu n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys)) (finDrop s1 ys)) -
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.Icc 1 (r - i),
        iMap n (r - j + 1) s
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j xs)) xs) m ys) -
      (∑ i ∈ Finset.range s, ∑ j ∈ Finset.Icc 1 (s - i),
        iMap n r (s - j + 1) (fun t => -xs t) (-m)
          (finInsert i j (fun u => -u) (stdM n j (finSlice i j ys)) ys)) = 0
    -- Split T1 into T1L (leftOp, s1 = s) + T1R (rightOp, r1 = 0)
    have hT1_split :
        (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
          truncBarMu n (2 * n - 2) r1 (s - s1) (finTake r1 xs)
            (iMap n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys)) (finDrop s1 ys)) =
        (∑ r1 ∈ Finset.range (r + 1),
          leftOp n (2 * n - 2) r1 (finTake r1 xs)
            (iMap n (r - r1) s (finDrop r1 xs) m ys)) +
        (∑ s1 ∈ Finset.range (s + 1),
          rightOp n (2 * n - 2) (s - s1)
            (iMap n r s1 xs m (finTake s1 ys)) (finDrop s1 ys)) := by
      simp only [truncBarMu_apply, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r1 _ => ?_
        rw [Finset.sum_eq_single s]
        · have hts : finTake s ys = ys := funext fun i => by simp [finTake, i.isLt]
          simp [hts]
        · intro s1 hs1 hne; rw [Finset.mem_range] at hs1; simp [show s - s1 ≠ 0 by omega]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.lt_succ_self s))
      · rw [Finset.sum_eq_single 0]
        · refine Finset.sum_congr rfl fun s1 _ => ?_
          have hdx : finDrop 0 xs = xs := funext fun i => by simp [finDrop]
          simp [hdx]
        · intro r1 _ hne; refine Finset.sum_eq_zero fun _ _ => ?_; simp [hne]
        · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos r))
    rw [hT1_split]
    ext k a b
    simp only [bar_sub_apply, bar_add_apply, bar_sum_apply, bar_zero_apply]
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
    · exact i_closed_00 hn r s xs m ys k
    · exact i_closed_01 hn r s xs m ys k
    · exact i_closed_10 hn r s xs m ys k
    · exact i_closed_11 hn r s xs m ys k

/-! #### Strict retraction `epsHom ∘ iHom = id` and Perfection of `stdDiag` -/

lemma eps_comp_i_eq_id (n : ℕ) (hn : 1 < n) (r s : ℕ)
    (xs : Fin r → ℂ × ℂ) (m : ℂ × ℂ) (ys : Fin s → ℂ × ℂ) :
    (∑ r1 ∈ Finset.range (r + 1), ∑ s1 ∈ Finset.range (s + 1),
      (epsHom n hn).map r1 (s - s1) (finTake r1 xs)
        ((iHom n hn).map (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys))
        (finDrop s1 ys)) =
    if r = 0 ∧ s = 0 then m else 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases h0 : r = 0 ∧ s = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, and_self, ↓reduceIte,
      epsHom, iHom]
    ext
    · rw [epsMap_fst, if_pos ⟨rfl, rfl⟩, dif_pos (by omega : 0 + 0 ≤ 2 * n - 2),
          iMap_00 hn, iMap_11 hn, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl, by simp⟩]
      simp only [prod2_zero]
      push_cast; field_simp [hn_ne]; ring
    · rw [epsMap_snd, if_pos ⟨rfl, rfl⟩, iMap_01 hn, iMap_10 hn,
          if_pos (by simp), if_pos ⟨rfl, rfl⟩]
      simp only [prod2_zero]
      push_cast; field_simp [hn_ne]; ring
  · rw [if_neg h0]
    refine Finset.sum_eq_zero fun r1 hr1 => Finset.sum_eq_zero fun s1 hs1 => ?_
    rw [Finset.mem_range] at hr1 hs1
    change epsMap n r1 (s - s1) (finTake r1 xs)
      (iMap n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys)) (finDrop s1 ys) = 0
    ext
    · rw [epsMap_fst]
      have h1 : (if r1 = 0 ∧ s - s1 = 0 then
          iMap n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys) 0 0 0 else 0) = 0 := by
        by_cases hc : r1 = 0 ∧ s - s1 = 0
        · rw [if_pos hc, iMap_00 hn, if_neg (by simp; omega)]
        · rw [if_neg hc]
      have h2 : (if h : r1 + (s - s1) ≤ 2 * n - 2 then
          (-1 : ℂ) ^ (s - s1) * prod2 (finTake r1 xs) * prod2 (finDrop s1 ys) *
            iMap n (r - r1) s1 (finDrop r1 xs) m (finTake s1 ys)
              ⟨2 * n - 2 - (r1 + (s - s1)), by omega⟩ 1 1 else 0) = 0 := by
        by_cases h : r1 + (s - s1) ≤ 2 * n - 2
        · rw [dif_pos h, iMap_11 hn, if_neg (by dsimp; omega), mul_zero]
        · rw [dif_neg h]
      rw [h1, h2, add_zero]; rfl
    · rw [epsMap_snd]
      by_cases hc : r1 = 0 ∧ s - s1 = 0
      · rw [if_pos hc, iMap_01 hn, iMap_10 hn,
            if_neg (by simp; omega), if_neg (by simp; omega), add_zero]; rfl
      · rw [if_neg hc]; rfl

lemma isPerfect_stdDiag (n : ℕ) (hn : 1 < n) :
    IsPerfect (stdAn n hn) (stdDiag n hn) := by
  refine IsPerfect.retract (isPerfect_truncBar n hn (2 * n - 2) le_rfl)
    ⟨iHom n hn, epsHom n hn, ⟨fun _ _ => 0, fun _ _ _ _ _ => by simp⟩, ?_⟩
  intro r s xs m ys
  rw [eps_comp_i_eq_id n hn r s xs m ys, sub_self]
  simp [dPreHom]

/-- Main theorem resolving MO 30413 for every `n > 1`. -/
theorem solution :
    ∀ n : ℕ, 1 < n →
      (∃ A : AInfAlg, IsAnAlgebra n A) ∧
      (∀ A : AInfAlg, IsAnAlgebra n A → IsHomologicallySmooth A) := by
  intro n hn
  refine ⟨⟨stdAn n hn, isAnAlgebra_stdAn n hn⟩, ?_⟩
  intro A hA D ⟨e, hpar, hmu⟩
  obtain ⟨φ⟩ := exists_strictIsoStdAn hn hA
  have hPB : IsPerfect A (pullbackBimod φ (stdDiag n hn)) :=
    isPerfect_pullback φ (isPerfect_stdDiag n hn)
  refine isPerfect_of_strictIsoBimod (e.symm.trans φ.equiv) ?_ ?_ hPB
  · intro d
    have hd : d = e (e.symm d) := (e.apply_symm_apply d).symm
    calc (pullbackBimod φ (stdDiag n hn)).parity ((e.symm.trans φ.equiv) d)
        = φ.equiv (e.symm d) := rfl
      _ = φ.equiv (A.parity (e.symm d)) := by
          have := φ.map_parity (e.symm d)
          simpa [stdAn] using this.symm
      _ = φ.equiv (e.symm (D.parity (e (e.symm d)))) := by rw [hpar, e.symm_apply_apply]
      _ = (e.symm.trans φ.equiv) (D.parity d) := by rw [← hd]; rfl
  · intro r s xs d ys
    have hd : d = e (e.symm d) := (e.apply_symm_apply d).symm
    conv_rhs => rw [hd, hmu]
    simp only [LinearEquiv.trans_apply, e.symm_apply_apply, pullbackBimod, pullbackMap_apply,
      LinearEquiv.coe_toLinearMap, stdDiag, stdDiagMu_eq_stdM hn]
    rw [← map_finConcat3, ← φ.map_m]

end MO30413Proof

theorem OMA.solution : type_of% @OMA.S_mo_30413.main := MO30413Proof.solution
