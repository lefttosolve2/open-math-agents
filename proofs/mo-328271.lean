import OMAStatements.S_mo_328271

/-!
# Proof of `mo-328271`: Representation Type of Categories of Complexes

1. **Part 1 (`m = 1`, `n ≥ 2`)**: Proves that the `n` stalk complexes `stalkComplex K n k` and
   `n - 1` contractible 2-term complexes `pairComplex K n j` in `C_n(K)` are all indecomposable
   and pairwise non-isomorphic.
2. **Part 2 (`m ≥ 4`, `n ≥ 3`)**: Proves that for every `d ≥ 1`, the `10d`-dimensional complex
   `bandComplex K m n hm hn d hd` in `C_n(K[t]/(t^m))` is indecomposable (every idempotent
   endomorphism has block-lower-triangular matrices `P1, P2, P3` with all 10 diagonal blocks equal
   to a single idempotent `A` commuting with `J_d`, forcing `A = 0` or `A = id`, hence `φ = 0` or
   `φ = id`), and that `d₁ ≠ d₂` implies non-isomorphism via elementary Gaussian elimination on
   degree `0`.
-/

namespace OMA.P_mo_328271

open OMA.S_mo_328271

universe u

section LinearAlgebra

private lemma smul_eq_mul {K : Type u} [Field K] (a b : K) : a • b = a * b := rfl

private lemma sum_apply_fn {ι α β : Type*} [AddCommMonoid β] (s : Finset ι) (f : ι → α → β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Pi.add_apply, ih]

private lemma sum_mul_right {ι : Type*} {K : Type u} [Field K] (s : Finset ι) (f : ι → K) (a : K) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_mul, ih]

/-- Standard basis vector `e_r` in `Fin d → K`. -/
private def stdBasis {K : Type u} [Field K] {d : ℕ} (r : Fin d) : Fin d → K :=
  fun s => if s = r then 1 else 0

private lemma stdBasis_apply_self {K : Type u} [Field K] {d : ℕ} (r : Fin d) :
    stdBasis (K := K) r r = 1 := by
  simp [stdBasis]

private lemma stdBasis_apply_ne {K : Type u} [Field K] {d : ℕ} {r s : Fin d} (h : s ≠ r) :
    stdBasis (K := K) r s = 0 := by
  simp [stdBasis, h]

private lemma vec_eq_sum_stdBasis {K : Type u} [Field K] {d : ℕ} (v : Fin d → K) :
    v = ∑ r : Fin d, v r • stdBasis r := by
  funext s
  rw [sum_apply_fn]
  simp only [Pi.smul_apply, smul_eq_mul, stdBasis, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

private lemma lin_map_zero {K : Type u} [Field K] {a b : ℕ}
    (f : (Fin a → K) → (Fin b → K))
    (hadd : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h : f 0 + f 0 = f 0 + 0 := by
    rw [← hadd, add_zero, add_zero]
  exact add_left_cancel h

private lemma lin_map_neg {K : Type u} [Field K] {a b : ℕ}
    (f : (Fin a → K) → (Fin b → K))
    (hadd : ∀ x y, f (x + y) = f x + f y) (x : Fin a → K) : f (-x) = -f x := by
  have h : f x + f (-x) = 0 := by
    rw [← hadd, add_neg_cancel]
    exact lin_map_zero f hadd
  exact eq_neg_of_add_eq_zero_right h

private lemma lin_map_sub {K : Type u} [Field K] {a b : ℕ}
    (f : (Fin a → K) → (Fin b → K))
    (hadd : ∀ x y, f (x + y) = f x + f y) (x y : Fin a → K) : f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, hadd, lin_map_neg f hadd, sub_eq_add_neg]

private lemma lin_map_sum {K : Type u} [Field K] {a b : ℕ} {ι : Type*} [DecidableEq ι]
    (f : (Fin a → K) → (Fin b → K))
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (s : Finset ι) (g : ι → Fin a → K) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [lin_map_zero f hadd]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]

private lemma fin_sum_univ_castSucc {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : Fin (n + 1) → α) :
    ∑ i : Fin (n + 1), f i = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n)), add_comm]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => i.castSucc) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    omega
  · intro a _ b _ h
    exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) h)
  · intro b hb
    have hne : b ≠ Fin.last n := (Finset.mem_erase.mp hb).1
    have hlt : b.val < n := by
      have := b.isLt
      have : b.val ≠ n := fun h => hne (Fin.ext h)
      omega
    exact ⟨⟨b.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private lemma fin_sum_univ_succAbove {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : Fin (n + 1) → α) (p : Fin (n + 1)) :
    ∑ i : Fin (n + 1), f i = f p + ∑ i : Fin n, f (p.succAbove i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => p.succAbove i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne p i, Finset.mem_univ _⟩
  · intro a _ b _ h
    exact Fin.succAbove_right_injective h
  · intro b hb
    have hne : b ≠ p := (Finset.mem_erase.mp hb).1
    by_cases hlt : b.val < p.val
    · refine ⟨⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [Fin.succAbove]
      have hlt' : (⟨b.val, by omega⟩ : Fin n).castSucc < p := hlt
      simp only [hlt', ↓reduceIte]
      exact Fin.ext rfl
    · have hgt : p.val < b.val := by
        have : b.val ≠ p.val := fun h => hne (Fin.ext h)
        omega
      refine ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [Fin.succAbove]
      have hnot : ¬ ((⟨b.val - 1, by omega⟩ : Fin n).castSucc < p) := by
        change ¬ (b.val - 1 < p.val)
        omega
      simp only [hnot, ↓reduceIte]
      exact Fin.ext (by simp; omega)

/-- Any `m + 1` vectors in `Fin m → K` are linearly dependent (elementary Gaussian elimination). -/
private lemma exists_nontrivial_lincomb {K : Type u} [Field K] :
    ∀ (m : ℕ) (v : Fin (m + 1) → Fin m → K),
      ∃ c : Fin (m + 1) → K, (∃ i, c i ≠ 0) ∧ ∑ i : Fin (m + 1), c i • v i = 0
  | 0, v => by
    refine ⟨fun _ => 1, ⟨⟨0, by omega⟩, one_ne_zero⟩, ?_⟩
    funext r
    exact r.elim0
  | m + 1, v => by
    let last : Fin (m + 1) := Fin.last m
    by_cases hall : ∀ i : Fin (m + 2), v i last = 0
    · let w : Fin (m + 1) → Fin m → K := fun i r => v i.castSucc r.castSucc
      obtain ⟨c', ⟨i₀, hi₀⟩, hsum⟩ := exists_nontrivial_lincomb m w
      let c : Fin (m + 2) → K := fun j =>
        if h : j.val < m + 1 then c' ⟨j.val, h⟩ else 0
      refine ⟨c, ⟨i₀.castSucc, ?_⟩, ?_⟩
      · simp [c, i₀.isLt, hi₀]
      · funext r
        rw [sum_apply_fn, fin_sum_univ_castSucc]
        have hlast_c : c (Fin.last (m + 1)) = 0 := by simp [c]
        simp only [Pi.smul_apply, smul_eq_mul, hlast_c, zero_mul, add_zero]
        have hc_cast : ∀ i : Fin (m + 1), c i.castSucc = c' i := fun i => by
          simp [c, i.isLt]
        simp only [hc_cast]
        by_cases hr : r.val < m
        · have h0 := congrFun hsum ⟨r.val, hr⟩
          rw [sum_apply_fn, Pi.zero_apply] at h0
          simp only [Pi.smul_apply, smul_eq_mul, w, Fin.castSucc_mk] at h0
          have hr_eq : (⟨r.val, by omega⟩ : Fin (m + 1)) = r := Fin.ext rfl
          rw [hr_eq] at h0
          exact h0
        · have hreq : r = last := Fin.ext (by
            have := r.isLt
            show r.val = m
            omega)
          rw [hreq]
          apply Finset.sum_eq_zero
          intro i _
          rw [hall i.castSucc, mul_zero]
    · have hex : ∃ p : Fin (m + 2), v p last ≠ 0 := by
        by_contra h
        apply hall
        intro i
        by_contra hi
        exact h ⟨i, hi⟩
      obtain ⟨p, hp⟩ := hex
      let a : K := v p last
      have ha : a ≠ 0 := hp
      let w : Fin (m + 1) → Fin m → K := fun i r =>
        v (p.succAbove i) r.castSucc - (v (p.succAbove i) last * a⁻¹) * v p r.castSucc
      obtain ⟨c', ⟨i₀, hi₀⟩, hsum⟩ := exists_nontrivial_lincomb m w
      let cp : K := -(∑ i : Fin (m + 1), c' i * (v (p.succAbove i) last * a⁻¹))
      let c : Fin (m + 2) → K := fun j =>
        if hlt : j.val < p.val then c' ⟨j.val, by omega⟩
        else if j.val = p.val then cp
        else c' ⟨j.val - 1, by omega⟩
      have hcp : c p = cp := by
        simp [c]
      have hc_succ : ∀ i : Fin (m + 1), c (p.succAbove i) = c' i := by
        intro i
        dsimp only [Fin.succAbove]
        split_ifs with hlt
        · have hlt' : i.val < p.val := hlt
          simp only [c, Fin.val_castSucc, hlt', ↓reduceDIte]
        · have hgt1 : ¬ (i.val + 1 < p.val) := by
            have : p.val ≤ i.val := by
              change ¬ (i.val < p.val) at hlt
              omega
            omega
          have hgt2 : ¬ (i.val + 1 = p.val) := by
            have : p.val ≤ i.val := by
              change ¬ (i.val < p.val) at hlt
              omega
            omega
          simp only [c, Fin.val_succ, hgt1, hgt2, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
      refine ⟨c, ⟨p.succAbove i₀, by rw [hc_succ]; exact hi₀⟩, ?_⟩
      funext r
      rw [sum_apply_fn, fin_sum_univ_succAbove _ p]
      simp only [Pi.smul_apply, smul_eq_mul, hcp, hc_succ]
      by_cases hr : r.val < m
      · have h0 := congrFun hsum ⟨r.val, hr⟩
        rw [sum_apply_fn] at h0
        simp only [Pi.smul_apply, smul_eq_mul, w, Fin.castSucc_mk] at h0
        have hr_eq : (⟨r.val, by omega⟩ : Fin (m + 1)) = r := Fin.ext rfl
        rw [hr_eq] at h0
        have hcalc : cp * v p r + ∑ i : Fin (m + 1), c' i * v (p.succAbove i) r =
            ∑ i : Fin (m + 1),
              c' i * (v (p.succAbove i) r - v (p.succAbove i) last * a⁻¹ * v p r) := by
          dsimp only [cp]
          rw [neg_mul, sum_mul_right, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_sub, mul_assoc]
        rw [Pi.zero_apply] at h0
        rw [hcalc, h0]
        rfl
      · have hreq : r = last := Fin.ext (by
          have := r.isLt
          show r.val = m
          omega)
        rw [hreq]
        dsimp only [cp]
        rw [neg_mul, sum_mul_right, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
        apply Finset.sum_eq_zero
        intro i _
        have hmul : c' i * (v (p.succAbove i) last * a⁻¹) * v p last =
            c' i * v (p.succAbove i) last := by
          change c' i * (v (p.succAbove i) last * a⁻¹) * a = c' i * v (p.succAbove i) last
          rw [mul_assoc, mul_assoc, inv_mul_cancel₀ ha, mul_one]
        rw [hmul, sub_self]

/-- A `K`-linear bijection `(Fin a → K) ↔ (Fin b → K)` forces `a = b`. -/
private lemma fin_linear_equiv_eq_dim {K : Type u} [Field K] {a b : ℕ}
    (f : (Fin a → K) → (Fin b → K))
    (g : (Fin b → K) → (Fin a → K))
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf_smul : ∀ (c : K) x, f (c • x) = c • f x)
    (hg_add : ∀ x y, g (x + y) = g x + g y)
    (hg_smul : ∀ (c : K) x, g (c • x) = c • g x)
    (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ y, f (g y) = y) : a = b := by
  have hle : ∀ {p q : ℕ} (L : (Fin p → K) → (Fin q → K)),
      (∀ x y, L (x + y) = L x + L y) →
      (∀ (c : K) x, L (c • x) = c • L x) →
      (∀ x y, L x = L y → x = y) → p ≤ q := by
    intro p q L hadd hsmul hinj
    by_contra hlt
    have hq : q + 1 ≤ p := by omega
    let v : Fin (q + 1) → Fin q → K := fun i => L (stdBasis ⟨i.val, by omega⟩)
    obtain ⟨c, ⟨i₀, hi₀⟩, hsum⟩ := exists_nontrivial_lincomb q v
    have hLsum : L (∑ i : Fin (q + 1), c i • stdBasis ⟨i.val, by omega⟩) = L 0 := by
      rw [lin_map_sum L hadd, lin_map_zero L hadd]
      simpa only [hsmul] using hsum
    have hzero := hinj _ _ hLsum
    have heval := congrFun hzero ⟨i₀.val, by omega⟩
    rw [sum_apply_fn, Pi.zero_apply] at heval
    have hterm : ∑ i : Fin (q + 1),
        (c i • stdBasis (K := K) (d := p) ⟨i.val, by omega⟩) ⟨i₀.val, by omega⟩ =
        c i₀ := by
      simp only [Pi.smul_apply, smul_eq_mul, stdBasis]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hne
        have hne' : (⟨i₀.val, by omega⟩ : Fin p) ≠ ⟨i.val, by omega⟩ := by
          intro h
          apply hne
          exact Fin.ext (congrArg Fin.val h).symm
        rw [if_neg hne', mul_zero]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hterm] at heval
    exact hi₀ heval
  have hab : a ≤ b := hle f hf_add hf_smul (fun x y h => by rw [← hgf x, ← hgf y, h])
  have hba : b ≤ a := hle g hg_add hg_smul (fun x y h => by rw [← hfg x, ← hfg y, h])
  omega

/-- No complex isomorphism can exist if one complex has nonzero dimension at degree `i` and the
    other has dimension `0` at degree `i`. -/
private lemma no_iso_of_dim_pos_zero {K : Type u} [Field K] {m n : ℕ}
    {C D : TruncComplex K m n}
    (i : Fin n) (hC : 0 < C.dim i) (hD : D.dim i = 0)
    (f : ComplexHom C D) (g : ComplexHom D C) (hiso : IsComplexIso f g) : False := by
  let x : Fin (C.dim i) → K := fun _ => 1
  have hfx : f.map i x = 0 := by
    funext r
    have hr := r.isLt
    omega
  have hgfx := hiso.1 i x
  rw [hfx, lin_map_zero (g.map i) (g.map_add i)] at hgfx
  have h01 := congrFun hgfx ⟨0, hC⟩
  exact zero_ne_one h01

end LinearAlgebra

section Part1

/-- Helper: a `K`-linear map on `Fin 1 → K` is multiplication by a scalar `c`. -/
private lemma fin1_linear_eq_smul {K : Type u} [Field K] {d : ℕ} (hd : d = 1)
    (L : (Fin d → K) → (Fin d → K))
    (hsmul : ∀ (c : K) x, L (c • x) = c • L x) :
    ∃ c : K, ∀ x : Fin d → K, L x = c • x := by
  subst hd
  let e : Fin 1 → K := fun _ => 1
  refine ⟨L e ⟨0, by omega⟩, fun x => ?_⟩
  have hx : x = x ⟨0, by omega⟩ • e := by
    funext r
    have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hr
    simp [e, smul_eq_mul]
  conv_lhs => rw [hx, hsmul]
  funext r
  have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hr
  simp [smul_eq_mul, mul_comm]

private lemma stalkComplex_indecomposable {K : Type u} [Field K] (n : ℕ) (k : Fin n) :
    IsIndecomposable (stalkComplex K n k) := by
  refine ⟨⟨k, by simp [stalkComplex]⟩, fun φ hidem => ?_⟩
  have hdim_k : (stalkComplex K n k).dim k = 1 := by simp [stalkComplex]
  obtain ⟨c, hc⟩ := fin1_linear_eq_smul hdim_k (φ.map k) (φ.map_smul k)
  let e : Fin ((stalkComplex K n k).dim k) → K := fun _ => 1
  have hid := congrFun (hidem k e) ⟨0, by omega⟩
  rw [hc, hc] at hid
  simp only [Pi.smul_apply, smul_eq_mul, e, mul_one] at hid
  have hcc : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hid, sub_self]
  rcases mul_eq_zero.mp hcc with hc0 | hc1
  · left
    intro i x
    by_cases hik : i = k
    · subst hik
      rw [hc x, hc0]
      funext _; exact zero_mul _
    · funext r
      have hr := r.isLt
      simp [stalkComplex, hik] at hr
  · right
    have hc1' : c = 1 := sub_eq_zero.mp hc1
    intro i x
    by_cases hik : i = k
    · subst hik
      rw [hc x, hc1']
      funext _; exact one_mul _
    · funext r
      have hr := r.isLt
      simp [stalkComplex, hik] at hr

private lemma pairComplex_indecomposable {K : Type u} [Field K] (n : ℕ) (j : Fin (n - 1)) :
    IsIndecomposable (pairComplex K n j) := by
  have hj0 : j.val < n := by omega
  have hj1 : j.val + 1 < n := by omega
  let i0 : Fin n := ⟨j.val, hj0⟩
  let i1 : Fin n := ⟨j.val + 1, hj1⟩
  have hdim0 : (pairComplex K n j).dim i0 = 1 := by simp [pairComplex, i0]
  have hdim1 : (pairComplex K n j).dim i1 = 1 := by simp [pairComplex, i1]
  refine ⟨⟨i0, by omega⟩, fun φ hidem => ?_⟩
  obtain ⟨c0, hc0⟩ := fin1_linear_eq_smul hdim0 (φ.map i0) (φ.map_smul i0)
  obtain ⟨c1, hc1⟩ := fin1_linear_eq_smul hdim1 (φ.map i1) (φ.map_smul i1)
  have hcomm := φ.map_comm_d j (fun _ => 1)
  have hc_eq : c0 = c1 := by
    have h0 := congrFun hcomm ⟨0, by simp [pairComplex]⟩
    have hmap0 : φ.map ⟨j.val, by omega⟩ ((pairComplex K n j).diff j (fun _ => 1)) =
        c0 • ((pairComplex K n j).diff j (fun _ => 1)) := hc0 _
    have hmap1 : φ.map ⟨j.val + 1, by omega⟩ (fun _ => 1) = c1 • (fun _ => 1) := hc1 _
    rw [hmap0, hmap1] at h0
    simp only [pairComplex, ↓reduceDIte] at h0
    change c0 * 1 = c1 * 1 at h0
    rw [mul_one, mul_one] at h0
    exact h0
  let e0 : Fin ((pairComplex K n j).dim i0) → K := fun _ => 1
  have hid := congrFun (hidem i0 e0) ⟨0, by omega⟩
  rw [hc0, hc0] at hid
  simp only [Pi.smul_apply, smul_eq_mul, e0, mul_one] at hid
  have hcc : c0 * (c0 - 1) = 0 := by rw [mul_sub, mul_one, hid, sub_self]
  rcases mul_eq_zero.mp hcc with h0 | h1
  · left
    intro i x
    by_cases hi0 : i = i0
    · subst hi0
      rw [hc0 x, h0]; funext _; exact zero_mul _
    · by_cases hi1 : i = i1
      · subst hi1
        rw [hc1 x, ← hc_eq, h0]; funext _; exact zero_mul _
      · funext r
        have hr := r.isLt
        have hne0 : i.val ≠ j.val := fun h => hi0 (Fin.ext h)
        have hne1 : i.val ≠ j.val + 1 := fun h => hi1 (Fin.ext h)
        simp [pairComplex, hne0, hne1] at hr
  · right
    have h1' : c0 = 1 := sub_eq_zero.mp h1
    intro i x
    by_cases hi0 : i = i0
    · subst hi0
      rw [hc0 x, h1']; funext _; exact one_mul _
    · by_cases hi1 : i = i1
      · subst hi1
        rw [hc1 x, ← hc_eq, h1']; funext _; exact one_mul _
      · funext r
        have hr := r.isLt
        have hne0 : i.val ≠ j.val := fun h => hi0 (Fin.ext h)
        have hne1 : i.val ≠ j.val + 1 := fun h => hi1 (Fin.ext h)
        simp [pairComplex, hne0, hne1] at hr

private lemma stalk_not_iso_stalk {K : Type u} [Field K] (n : ℕ) (k₁ k₂ : Fin n) (hne : k₁ ≠ k₂) :
    ¬ ∃ (f : ComplexHom (stalkComplex K n k₁) (stalkComplex K n k₂))
        (g : ComplexHom (stalkComplex K n k₂) (stalkComplex K n k₁)),
      IsComplexIso f g := by
  rintro ⟨f, g, hiso⟩
  exact no_iso_of_dim_pos_zero k₁ (by simp [stalkComplex]) (by simp [stalkComplex, hne]) f g hiso

private lemma pair_not_iso_pair {K : Type u} [Field K] (n : ℕ) (j₁ j₂ : Fin (n - 1))
    (hne : j₁ ≠ j₂) :
    ¬ ∃ (f : ComplexHom (pairComplex K n j₁) (pairComplex K n j₂))
        (g : ComplexHom (pairComplex K n j₂) (pairComplex K n j₁)),
      IsComplexIso f g := by
  rintro ⟨f, g, hiso⟩
  have hval : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · let i : Fin n := ⟨j₁.val, by omega⟩
    exact no_iso_of_dim_pos_zero i (by simp [pairComplex, i])
      (by
        have h1 : ¬ (j₁.val = j₂.val ∨ j₁.val = j₂.val + 1) := by omega
        simp [pairComplex, i, h1]) f g hiso
  · let i : Fin n := ⟨j₂.val, by omega⟩
    exact no_iso_of_dim_pos_zero i (by simp [pairComplex, i])
      (by
        have h1 : ¬ (j₂.val = j₁.val ∨ j₂.val = j₁.val + 1) := by omega
        simp [pairComplex, i, h1]) g f ⟨hiso.2, hiso.1⟩

private lemma stalk_not_iso_pair {K : Type u} [Field K] (n : ℕ) (k : Fin n) (j : Fin (n - 1)) :
    ¬ ∃ (f : ComplexHom (stalkComplex K n k) (pairComplex K n j))
        (g : ComplexHom (pairComplex K n j) (stalkComplex K n k)),
      IsComplexIso f g := by
  rintro ⟨f, g, hiso⟩
  by_cases hk : k.val = j.val
  · let i : Fin n := ⟨j.val + 1, by omega⟩
    have hne : i ≠ k := fun h => by
      have := congrArg Fin.val h
      dsimp [i] at this
      omega
    exact no_iso_of_dim_pos_zero i (by simp [pairComplex, i])
      (by simp [stalkComplex, hne]) g f ⟨hiso.2, hiso.1⟩
  · let i : Fin n := ⟨j.val, by omega⟩
    have hne : i ≠ k := fun h => hk (congrArg Fin.val h).symm
    exact no_iso_of_dim_pos_zero i (by simp [pairComplex, i])
      (by simp [stalkComplex, hne]) g f ⟨hiso.2, hiso.1⟩

end Part1

section Part2

private lemma unpack_pack {K : Type u} {k d : ℕ} (hd : 0 < d) (f : Fin k → Fin d → K) :
    unpackBlock (packBlock hd f) = f := by
  funext b r
  simp only [unpackBlock, packBlock]
  have hdiv : (b.val * d + r.val) / d = b.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
  have hmod : (b.val * d + r.val) % d = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

private lemma pack_unpack {K : Type u} {k d : ℕ} (hd : 0 < d) (v : Fin (k * d) → K) :
    packBlock hd (unpackBlock v) = v := by
  funext idx
  simp only [packBlock, unpackBlock]
  congr 1
  exact Fin.ext (show idx.val / d * d + idx.val % d = idx.val by rw [Nat.mul_comm]; exact Nat.div_add_mod idx.val d)

private lemma pack_add {K : Type u} [Field K] {k d : ℕ} (hd : 0 < d)
    (f g : Fin k → Fin d → K) :
    packBlock hd (f + g) = packBlock hd f + packBlock hd g := rfl

private lemma pack_zero {K : Type u} [Field K] {k d : ℕ} (hd : 0 < d) :
    packBlock (K := K) (k := k) hd 0 = 0 := rfl

private lemma unpack_add {K : Type u} [Field K] {k d : ℕ} (u v : Fin (k * d) → K) :
    unpackBlock (k := k) (d := d) (u + v) = unpackBlock u + unpackBlock v := rfl

private lemma unpack_smul {K : Type u} [Field K] {k d : ℕ} (c : K) (u : Fin (k * d) → K) :
    unpackBlock (k := k) (d := d) (c • u) = c • unpackBlock u := rfl

private lemma unpack_zero {K : Type u} [Field K] {k d : ℕ} :
    unpackBlock (K := K) (k := k) (d := d) 0 = 0 := rfl

/-- Single-block vector in `Fin k → Fin d → K`. -/
private def singleBlock {K : Type u} [Field K] {k d : ℕ} (b : Fin k) (v : Fin d → K) :
    Fin k → Fin d → K :=
  fun a => if a = b then v else 0

private lemma singleBlock_add {K : Type u} [Field K] {k d : ℕ} (b : Fin k) (u v : Fin d → K) :
    singleBlock b (u + v) = singleBlock b u + singleBlock b v := by
  funext a r
  simp only [singleBlock, Pi.add_apply]
  split_ifs <;> simp

private lemma singleBlock_smul {K : Type u} [Field K] {k d : ℕ} (b : Fin k) (c : K)
    (v : Fin d → K) :
    singleBlock b (c • v) = c • singleBlock b v := by
  funext a r
  simp only [singleBlock, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp [smul_eq_mul]

private lemma singleBlock_zero {K : Type u} [Field K] {k d : ℕ} (b : Fin k) :
    singleBlock (K := K) (k := k) (d := d) b 0 = 0 := by
  funext a r
  simp [singleBlock]

private lemma pack_eq_sum_singleBlock {K : Type u} [Field K] {k d : ℕ} (hd : 0 < d)
    (f : Fin k → Fin d → K) :
    packBlock hd f = ∑ b : Fin k, packBlock hd (singleBlock b (f b)) := by
  funext idx
  rw [sum_apply_fn Finset.univ (fun b => packBlock hd (singleBlock b (f b))) idx]
  dsimp only [packBlock, singleBlock]
  set b0 : Fin k := ⟨idx.val / d,
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm k d))⟩
  rw [Finset.sum_eq_single b0]
  · simp
  · intro b _ hne
    have hne' : b0 ≠ b := hne.symm
    simp [hne']
  · intro h; exact (h (Finset.mem_univ b0)).elim

/-- Iterate of `jordanShift`: `(J_d^[s] v) r = v (r + s)` if `r + s < d`, else `0`. -/
private lemma jordanShift_iterate {K : Type u} [Field K] {d : ℕ} :
    ∀ (s : ℕ) (v : Fin d → K) (r : Fin d),
      (jordanShift^[s] v) r = if h : r.val + s < d then v ⟨r.val + s, h⟩ else 0
  | 0, v, r => by
    simp [r.isLt]
  | s + 1, v, r => by
    rw [Function.iterate_succ_apply, jordanShift_iterate s (jordanShift v) r]
    by_cases h1 : r.val + s < d
    · simp only [h1, ↓reduceDIte, jordanShift]
      by_cases h2 : r.val + s + 1 < d
      · have h2' : r.val + (s + 1) < d := by omega
        simp only [h2, h2', ↓reduceDIte]
        congr 1
      · have h2' : ¬ r.val + (s + 1) < d := by omega
        simp only [h2, h2', ↓reduceDIte]
    · have h2' : ¬ r.val + (s + 1) < d := by omega
      simp only [h1, h2', ↓reduceDIte]

private lemma jordanShift_comm_iterate {K : Type u} [Field K] {d : ℕ}
    (A : (Fin d → K) → (Fin d → K))
    (hcomm : ∀ v, A (jordanShift v) = jordanShift (A v)) :
    ∀ (s : ℕ) (v : Fin d → K), A (jordanShift^[s] v) = jordanShift^[s] (A v)
  | 0, _ => rfl
  | s + 1, v => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      jordanShift_comm_iterate A hcomm s (jordanShift v), hcomm]

/-- An idempotent `K`-linear map `A` commuting with `J_d` is `0` or `id`. -/
private lemma idemp_comm_jordan_zero_or_id {K : Type u} [Field K] {d : ℕ} (hd : 0 < d)
    (A : (Fin d → K) → (Fin d → K))
    (hadd : ∀ x y, A (x + y) = A x + A y)
    (hsmul : ∀ (c : K) x, A (c • x) = c • A x)
    (hidem : ∀ x, A (A x) = A x)
    (hcomm : ∀ x, A (jordanShift x) = jordanShift (A x)) :
    (∀ x, A x = 0) ∨ (∀ x, A x = x) := by
  have hzero_of_diag : ∀ (B : (Fin d → K) → (Fin d → K)),
      (∀ x y, B (x + y) = B x + B y) →
      (∀ (c : K) x, B (c • x) = c • B x) →
      (∀ x, B (B x) = B x) →
      (∀ x, B (jordanShift x) = jordanShift (B x)) →
      B (stdBasis ⟨0, hd⟩) ⟨0, hd⟩ = 0 → ∀ x, B x = 0 := by
    intro B hBadd hBsmul hBidem hBcomm hB0
    have hupper : ∀ (r s : Fin d), r.val < s.val → B (stdBasis r) s = 0 := by
      intro r s hrs
      have hj0 : jordanShift^[r.val + 1] (stdBasis (K := K) r) = 0 := by
        funext t
        rw [jordanShift_iterate]
        split_ifs with ht
        · exact stdBasis_apply_ne (fun h => by
            have := congrArg Fin.val h; dsimp at this; omega)
        · rfl
      have hBj : jordanShift^[r.val + 1] (B (stdBasis r)) = 0 := by
        rw [← jordanShift_comm_iterate B hBcomm (r.val + 1) (stdBasis r), hj0]
        exact lin_map_zero B hBadd
      have heval := congrFun hBj ⟨s.val - (r.val + 1), by omega⟩
      rw [jordanShift_iterate, Pi.zero_apply] at heval
      have hlt : s.val - (r.val + 1) + (r.val + 1) < d := by omega
      simp only [hlt, ↓reduceDIte] at heval
      have hseq : (⟨s.val - (r.val + 1) + (r.val + 1), hlt⟩ : Fin d) = s := Fin.ext (show s.val - (r.val + 1) + (r.val + 1) = s.val by omega)
      rw [hseq] at heval
      exact heval
    have hdiag : ∀ r : Fin d, B (stdBasis r) r = 0 := by
      intro r
      have hjr : jordanShift^[r.val] (stdBasis (K := K) r) = stdBasis ⟨0, hd⟩ := by
        funext t
        rw [jordanShift_iterate]
        by_cases ht : t.val + r.val < d
        · simp only [ht, ↓reduceDIte, stdBasis]
          by_cases ht0 : t = ⟨0, hd⟩
          · subst ht0
            have hreq : (⟨0 + r.val, ht⟩ : Fin d) = r := Fin.ext (Nat.zero_add r.val)
            rw [hreq]; simp
          · have hne : (⟨t.val + r.val, ht⟩ : Fin d) ≠ r := by
              intro h
              apply ht0
              have := congrArg Fin.val h
              exact Fin.ext (show t.val = 0 by dsimp at this; omega)
            simp [ht0, hne]
        · simp only [ht, ↓reduceDIte, stdBasis]
          have ht0 : t ≠ ⟨0, hd⟩ := by
            intro h; subst h; exact ht (by simp [r.isLt])
          simp [ht0]
      have hBj := congrFun (jordanShift_comm_iterate B hBcomm r.val (stdBasis r)) ⟨0, hd⟩
      rw [hjr, hB0, jordanShift_iterate] at hBj
      have hlt : 0 + r.val < d := by simp [r.isLt]
      simp only [hlt, ↓reduceDIte] at hBj
      have hreq : (⟨0 + r.val, hlt⟩ : Fin d) = r := Fin.ext (Nat.zero_add r.val)
      rw [hreq] at hBj
      exact hBj.symm
    have hbasis : ∀ (k : ℕ) (hk : k < d), B (stdBasis ⟨k, hk⟩) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        let r : Fin d := ⟨k, hk⟩
        have hdecomp : B (stdBasis r) = ∑ s : Fin d, (B (stdBasis r) s) • stdBasis s :=
          vec_eq_sum_stdBasis (B (stdBasis r))
        have h1 : B (stdBasis r) = ∑ s : Fin d, (B (stdBasis r) s) • B (stdBasis s) := by
          conv_lhs => rw [← hBidem (stdBasis r), hdecomp]
          rw [lin_map_sum B hBadd]
          apply Finset.sum_congr rfl
          intro s _
          exact hBsmul _ _
        rw [h1]
        apply Finset.sum_eq_zero
        intro s _
        by_cases hs : s.val < k
        · rw [ih s.val hs s.isLt]
          funext _; exact mul_zero _
        · have hle : r.val ≤ s.val := by dsimp [r]; omega
          rcases Nat.eq_or_lt_of_le hle with heq | hlt
          · have hsr : s = r := Fin.ext heq.symm
            rw [hsr, hdiag r]
            funext _; exact zero_mul _
          · rw [hupper r s hlt]
            funext _; exact zero_mul _
    intro x
    rw [vec_eq_sum_stdBasis x, lin_map_sum B hBadd]
    apply Finset.sum_eq_zero
    intro r _
    rw [hBsmul, hbasis r.val r.isLt]
    funext _; exact mul_zero _
  -- Show `c := A (stdBasis 0) 0` satisfies `c = 0 ∨ c = 1`
  let e0 : Fin d → K := stdBasis ⟨0, hd⟩
  have hAe0_gt : ∀ s : Fin d, 0 < s.val → A e0 s = 0 := by
    intro s hs
    have hj0 : jordanShift e0 = 0 := by
      funext t
      dsimp only [jordanShift]
      split_ifs with ht
      · exact stdBasis_apply_ne (fun h => by
          have := congrArg Fin.val h; dsimp at this; omega)
      · rfl
    have hAj : jordanShift (A e0) = 0 := by
      rw [← hcomm e0, hj0]
      exact lin_map_zero A hadd
    have heval := congrFun hAj ⟨s.val - 1, by omega⟩
    dsimp only [jordanShift, Pi.zero_apply] at heval
    have hlt : s.val - 1 + 1 < d := by omega
    simp only [hlt, ↓reduceDIte] at heval
    have hseq : (⟨s.val - 1 + 1, hlt⟩ : Fin d) = s := Fin.ext (show s.val - 1 + 1 = s.val by omega)
    rw [hseq] at heval
    exact heval
  let c : K := A e0 ⟨0, hd⟩
  have hAe0 : A e0 = c • e0 := by
    funext s
    by_cases hs : s.val = 0
    · have hs0 : s = ⟨0, hd⟩ := Fin.ext hs
      subst hs0
      simp [c, e0, stdBasis, smul_eq_mul]
    · have hspos : 0 < s.val := by omega
      rw [hAe0_gt s hspos]
      have hne : s ≠ ⟨0, hd⟩ := fun h => hs (congrArg Fin.val h)
      simp [e0, stdBasis, hne, smul_eq_mul]
  have hid0 := congrFun (hidem e0) ⟨0, hd⟩
  rw [hAe0, hsmul, hAe0] at hid0
  simp only [Pi.smul_apply, smul_eq_mul, e0, stdBasis_apply_self, mul_one] at hid0
  have hcc : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hid0, sub_self]
  rcases mul_eq_zero.mp hcc with hc0 | hc1
  · left
    exact hzero_of_diag A hadd hsmul hidem hcomm hc0
  · right
    have hc1' : c = 1 := sub_eq_zero.mp hc1
    let B : (Fin d → K) → (Fin d → K) := fun x => x - A x
    have hBadd : ∀ x y, B (x + y) = B x + B y := fun x y => by
      dsimp only [B]; rw [hadd]; funext r; exact add_sub_add_comm _ _ _ _
    have hBsmul : ∀ (a : K) x, B (a • x) = a • B x := fun a x => by
      dsimp only [B]; rw [hsmul]; funext r; exact (mul_sub a _ _).symm
    have hBidem : ∀ x, B (B x) = B x := fun x => by
      dsimp only [B]
      rw [lin_map_sub A hadd, hidem]
      funext r
      simp
    have hBcomm : ∀ x, B (jordanShift x) = jordanShift (B x) := fun x => by
      dsimp only [B]
      rw [hcomm]
      funext r
      dsimp only [jordanShift, Pi.sub_apply]
      split_ifs
      · rfl
      · exact sub_zero (0 : K)
    have hB0 : B e0 ⟨0, hd⟩ = 0 := by
      dsimp only [B, Pi.sub_apply]
      change e0 ⟨0, hd⟩ - c = 0
      rw [hc1']
      simp [e0, stdBasis]
    have hBz := hzero_of_diag B hBadd hBsmul hBidem hBcomm hB0
    intro x
    have hsub := hBz x
    dsimp only [B] at hsub
    exact (sub_eq_zero.mp hsub).symm

/-- A strictly block-lower-triangular additive idempotent on `Fin (k * d) → K` is `0`. -/
private lemma block_strict_lower_idemp_eq_zero {K : Type u} [Field K] {k d : ℕ} (hd : 0 < d)
    (L : (Fin (k * d) → K) → (Fin (k * d) → K))
    (hadd : ∀ x y, L (x + y) = L x + L y)
    (hidem : ∀ x, L (L x) = L x)
    (hupper : ∀ (a b : Fin k), a.val ≤ b.val → ∀ v : Fin d → K,
      unpackBlock (L (packBlock hd (singleBlock b v))) a = 0) :
    ∀ x, L x = 0 := by
  have hsingle : ∀ (m : ℕ) (b : Fin k), k - 1 - b.val = m →
      ∀ v : Fin d → K, L (packBlock hd (singleBlock b v)) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro b hbm v
      have hdecomp : L (packBlock hd (singleBlock b v)) =
          ∑ a : Fin k, packBlock hd (singleBlock a
            (unpackBlock (L (packBlock hd (singleBlock b v))) a)) := by
        conv_lhs => rw [← pack_unpack hd (L (packBlock hd (singleBlock b v)))]
        exact pack_eq_sum_singleBlock hd _
      have h1 : L (packBlock hd (singleBlock b v)) =
          ∑ a : Fin k, L (packBlock hd (singleBlock a
            (unpackBlock (L (packBlock hd (singleBlock b v))) a))) := by
        conv_lhs => rw [← hidem (packBlock hd (singleBlock b v)), hdecomp]
        exact lin_map_sum L hadd _ _
      rw [h1]
      apply Finset.sum_eq_zero
      intro a _
      by_cases hab : a.val ≤ b.val
      · rw [hupper a b hab v, singleBlock_zero, pack_zero]
        exact lin_map_zero L hadd
      · have hlt : k - 1 - a.val < m := by
          have ha := a.isLt
          have hb := b.isLt
          omega
        exact ih (k - 1 - a.val) hlt a rfl _
  intro x
  rw [← pack_unpack hd x, pack_eq_sum_singleBlock hd (unpackBlock x), lin_map_sum L hadd]
  apply Finset.sum_eq_zero
  intro b _
  exact hsingle (k - 1 - b.val) b rfl _

/-- Structural characterization of every endomorphism `φ` of `bandComplex`:
    all three block matrices `P1, P2, P3` are block lower-triangular, all 10 diagonal blocks equal
    `A := P1 0 0`, and `A` commutes with `jordanShift`. -/
private lemma bandComplex_end_structure {K : Type u} [Field K]
    (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (d : ℕ) (hd : 0 < d)
    (φ : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd)) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let P1 : Fin 2 → Fin 2 → (Fin d → K) → (Fin d → K) := fun a b v =>
      unpackBlock (φ.map i0 (packBlock hd (singleBlock b v))) a
    let P2 : Fin 6 → Fin 6 → (Fin d → K) → (Fin d → K) := fun a b v =>
      unpackBlock (φ.map i1 (packBlock hd (singleBlock b v))) a
    let P3 : Fin 2 → Fin 2 → (Fin d → K) → (Fin d → K) := fun a b v =>
      unpackBlock (φ.map i2 (packBlock hd (singleBlock b v))) a
    (∀ (a b : Fin 2), a.val < b.val → ∀ v, P1 a b v = 0) ∧
    (∀ (a b : Fin 6), a.val < b.val → ∀ v, P2 a b v = 0) ∧
    (∀ (a b : Fin 2), a.val < b.val → ∀ v, P3 a b v = 0) ∧
    (∀ (a : Fin 2) v, P1 a a v = P1 0 0 v) ∧
    (∀ (a : Fin 6) v, P2 a a v = P1 0 0 v) ∧
    (∀ (a : Fin 2) v, P3 a a v = P1 0 0 v) ∧
    (∀ v, P1 0 0 (jordanShift v) = jordanShift (P1 0 0 v)) := by
  intro i0 i1 i2 P1 P2 P3
  let f0 : (Fin (2 * d) → K) → (Fin (2 * d) → K) := φ.map i0
  have hf0_add : ∀ u v, f0 (u + v) = f0 u + f0 v := φ.map_add i0
  have hf0_zero : f0 0 = 0 := lin_map_zero f0 hf0_add
  let f1 : (Fin (6 * d) → K) → (Fin (6 * d) → K) := φ.map i1
  have hf1_add : ∀ u v, f1 (u + v) = f1 u + f1 v := φ.map_add i1
  have hf1_zero : f1 0 = 0 := lin_map_zero f1 hf1_add
  let f2 : (Fin (2 * d) → K) → (Fin (2 * d) → K) := φ.map i2
  have hf2_add : ∀ u v, f2 (u + v) = f2 u + f2 v := φ.map_add i2
  have hf2_zero : f2 0 = 0 := lin_map_zero f2 hf2_add
  -- Commutation equations at unpacked level
  have ht0 : ∀ (f : Fin 2 → Fin d → K) (a : Fin 2),
      unpackBlock (f0 (packBlock hd (tBlock2 f))) a =
        tBlock2 (unpackBlock (f0 (packBlock hd f))) a := by
    intro f a
    have h := congrArg (fun w => unpackBlock w a) (φ.map_comm_t i0 (packBlock hd f))
    change unpackBlock (f0 (packBlock hd (tBlock2 (unpackBlock (packBlock hd f))))) a =
      unpackBlock (packBlock hd (tBlock2 (unpackBlock (f0 (packBlock hd f))))) a at h
    rw [unpack_pack, unpack_pack] at h
    exact h
  have ht2 : ∀ (f : Fin 2 → Fin d → K) (a : Fin 2),
      unpackBlock (f2 (packBlock hd (tBlock2 f))) a =
        tBlock2 (unpackBlock (f2 (packBlock hd f))) a := by
    intro f a
    have h := congrArg (fun w => unpackBlock w a) (φ.map_comm_t i2 (packBlock hd f))
    change unpackBlock (f2 (packBlock hd (tBlock2 (unpackBlock (packBlock hd f))))) a =
      unpackBlock (packBlock hd (tBlock2 (unpackBlock (f2 (packBlock hd f))))) a at h
    rw [unpack_pack, unpack_pack] at h
    exact h
  have ht1 : ∀ (f : Fin 6 → Fin d → K) (a : Fin 6),
      unpackBlock (f1 (packBlock hd (tBlock6 f))) a =
        tBlock6 (unpackBlock (f1 (packBlock hd f))) a := by
    intro f a
    have h := congrArg (fun w => unpackBlock w a) (φ.map_comm_t i1 (packBlock hd f))
    change unpackBlock (f1 (packBlock hd (tBlock6 (unpackBlock (packBlock hd f))))) a =
      unpackBlock (packBlock hd (tBlock6 (unpackBlock (f1 (packBlock hd f))))) a at h
    rw [unpack_pack, unpack_pack] at h
    exact h
  have hd1 : ∀ (u : Fin 2 → Fin d → K) (a : Fin 6),
      unpackBlock (f1 (packBlock hd (diffFBlock u))) a =
        diffFBlock (unpackBlock (f2 (packBlock hd u))) a := by
    intro u a
    let d1 : Fin (n - 1) := ⟨1, by omega⟩
    have h := congrArg (fun w => unpackBlock w a)
      (φ.map_comm_d d1 (packBlock hd u))
    change unpackBlock (f1 (packBlock hd (diffFBlock (unpackBlock (packBlock hd u))))) a =
      unpackBlock (packBlock hd (diffFBlock (unpackBlock (f2 (packBlock hd u))))) a at h
    rw [unpack_pack, unpack_pack] at h
    exact h
  have hd0 : ∀ (x : Fin 6 → Fin d → K) (a : Fin 2),
      unpackBlock (f0 (packBlock hd (diffGBlock x))) a =
        diffGBlock (unpackBlock (f1 (packBlock hd x))) a := by
    intro x a
    let d0 : Fin (n - 1) := ⟨0, by omega⟩
    have h := congrArg (fun w => unpackBlock w a)
      (φ.map_comm_d d0 (packBlock hd x))
    change unpackBlock (f0 (packBlock hd (diffGBlock (unpackBlock (packBlock hd x))))) a =
      unpackBlock (packBlock hd (diffGBlock (unpackBlock (f1 (packBlock hd x))))) a at h
    rw [unpack_pack, unpack_pack] at h
    exact h
  -- Helper lemmas evaluating `tBlock2`, `tBlock6`, `diffFBlock`, `diffGBlock` on `singleBlock`
  have ht2_s0 : ∀ v : Fin d → K, tBlock2 (singleBlock (0 : Fin 2) v) = singleBlock (1 : Fin 2) v := by
    intro v; funext b; rcases b with ⟨_ | _ | hb2⟩ <;> [rfl; rfl; omega]
  have ht2_s1 : ∀ v : Fin d → K, tBlock2 (singleBlock (1 : Fin 2) v) = 0 := by
    intro v; funext b; rcases b with ⟨_ | _ | hb2⟩ <;> [rfl; rfl; omega]
  have ht6_s0 : ∀ v : Fin d → K, tBlock6 (singleBlock (0 : Fin 6) v) = singleBlock (1 : Fin 6) v := by
    intro v; funext b; rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> first | rfl | omega
  have ht6_s1 : ∀ v : Fin d → K, tBlock6 (singleBlock (1 : Fin 6) v) = singleBlock (3 : Fin 6) v := by
    intro v; funext b; rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> first | rfl | omega
  have ht6_s2 : ∀ v : Fin d → K, tBlock6 (singleBlock (2 : Fin 6) v) = singleBlock (4 : Fin 6) v := by
    intro v; funext b; rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> first | rfl | omega
  have ht6_s3 : ∀ v : Fin d → K, tBlock6 (singleBlock (3 : Fin 6) v) = singleBlock (5 : Fin 6) v := by
    intro v; funext b; rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> first | rfl | omega
  have ht6_s4 : ∀ v : Fin d → K, tBlock6 (singleBlock (4 : Fin 6) v) = 0 := by
    intro v; funext b; rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> first | rfl | omega
  have ht6_s5 : ∀ v : Fin d → K, tBlock6 (singleBlock (5 : Fin 6) v) = 0 := by
    intro v; funext b; rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> first | rfl | omega
  have hF_s0 : ∀ v : Fin d → K, diffFBlock (singleBlock (0 : Fin 2) v) =
      singleBlock (3 : Fin 6) v + singleBlock (4 : Fin 6) v := by
    intro v; funext b
    rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact (add_zero v).symm
    · exact (zero_add v).symm
    · exact (add_zero 0).symm
    · omega
  have hF_s1 : ∀ v : Fin d → K, diffFBlock (singleBlock (1 : Fin 2) v) = singleBlock (5 : Fin 6) v := by
    intro v; funext b; rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩ <;> first | rfl | omega
  have hG_s0 : ∀ v : Fin d → K, diffGBlock (singleBlock (0 : Fin 6) v) =
      singleBlock (0 : Fin 2) (jordanShift v) := by
    intro v; funext b
    rcases b with ⟨_ | _ | hb2⟩
    · rfl
    · change jordanShift (0 : Fin d → K) - 0 = 0
      funext r; dsimp only [jordanShift, Pi.sub_apply, Pi.zero_apply]
      split_ifs <;> exact sub_zero 0
    · omega
  have hG_s1 : ∀ v : Fin d → K, diffGBlock (singleBlock (1 : Fin 6) v) =
      singleBlock (1 : Fin 2) (jordanShift v) := by
    intro v; funext b
    rcases b with ⟨_ | _ | hb2⟩
    · change jordanShift (0 : Fin d → K) = 0
      funext r; dsimp only [jordanShift, Pi.zero_apply]; split_ifs <;> rfl
    · change jordanShift v - 0 = jordanShift v
      exact sub_zero _
    · omega
  have hG_s2 : ∀ v : Fin d → K, diffGBlock (singleBlock (2 : Fin 6) v) = singleBlock (1 : Fin 2) (-v) := by
    intro v; funext b
    rcases b with ⟨_ | _ | hb2⟩
    · change jordanShift (0 : Fin d → K) = 0
      funext r; dsimp only [jordanShift, Pi.zero_apply]; split_ifs <;> rfl
    · change jordanShift (0 : Fin d → K) - v = -v
      have hj0 : jordanShift (0 : Fin d → K) = 0 := by
        funext r; dsimp only [jordanShift, Pi.zero_apply]; split_ifs <;> rfl
      rw [hj0, zero_sub]
    · omega
  -- 1. Equations for P1 and P3 from `tBlock2`
  have hP1_01 : ∀ v, P1 0 1 v = 0 := fun v => by
    have h := ht0 (singleBlock 1 v) 1
    rw [ht2_s1, pack_zero, hf0_zero, unpack_zero] at h
    exact h.symm
  have hP1_11 : ∀ v, P1 1 1 v = P1 0 0 v := fun v => by
    have h := ht0 (singleBlock 0 v) 1
    rw [ht2_s0] at h
    exact h
  have hP3_01 : ∀ v, P3 0 1 v = 0 := fun v => by
    have h := ht2 (singleBlock 1 v) 1
    rw [ht2_s1, pack_zero, hf2_zero, unpack_zero] at h
    exact h.symm
  have hP3_11 : ∀ v, P3 1 1 v = P3 0 0 v := fun v => by
    have h := ht2 (singleBlock 0 v) 1
    rw [ht2_s0] at h
    exact h
  -- 2. Equations for P2 from `tBlock6`
  have hP2_05 : ∀ v, P2 0 5 v = 0 := fun v => by
    have h := ht1 (singleBlock 5 v) 1
    rw [ht6_s5, pack_zero, hf1_zero, unpack_zero] at h
    exact h.symm
  have hP2_15 : ∀ v, P2 1 5 v = 0 := fun v => by
    have h := ht1 (singleBlock 5 v) 3
    rw [ht6_s5, pack_zero, hf1_zero, unpack_zero] at h
    exact h.symm
  have hP2_25 : ∀ v, P2 2 5 v = 0 := fun v => by
    have h := ht1 (singleBlock 5 v) 4
    rw [ht6_s5, pack_zero, hf1_zero, unpack_zero] at h
    exact h.symm
  have hP2_35 : ∀ v, P2 3 5 v = 0 := fun v => by
    have h := ht1 (singleBlock 5 v) 5
    rw [ht6_s5, pack_zero, hf1_zero, unpack_zero] at h
    exact h.symm
  have hP2_45 : ∀ v, P2 4 5 v = 0 := fun v => by
    have h := hd1 (singleBlock 1 v) 4
    rw [hF_s1] at h
    exact h.trans (hP3_01 v)
  have hP2_04 : ∀ v, P2 0 4 v = 0 := fun v => by
    have h := ht1 (singleBlock 4 v) 1
    rw [ht6_s4, pack_zero, hf1_zero, unpack_zero] at h
    exact h.symm
  have hP2_14 : ∀ v, P2 1 4 v = 0 := fun v => by
    have h := ht1 (singleBlock 4 v) 3
    rw [ht6_s4, pack_zero, hf1_zero, unpack_zero] at h
    exact h.symm
  have hP2_24 : ∀ v, P2 2 4 v = 0 := fun v => by
    have h := ht1 (singleBlock 4 v) 4
    rw [ht6_s4, pack_zero, hf1_zero, unpack_zero] at h
    exact h.symm
  have hP2_34 : ∀ v, P2 3 4 v = 0 := fun v => by
    have h := ht1 (singleBlock 4 v) 5
    rw [ht6_s4, pack_zero, hf1_zero, unpack_zero] at h
    exact h.symm
  have hP2_03 : ∀ v, P2 0 3 v = 0 := fun v => by
    have h := ht1 (singleBlock 3 v) 1
    rw [ht6_s3] at h
    exact h.symm.trans (hP2_15 v)
  have hP2_13 : ∀ v, P2 1 3 v = 0 := fun v => by
    have h := ht1 (singleBlock 3 v) 3
    rw [ht6_s3] at h
    exact h.symm.trans (hP2_35 v)
  have hP2_23 : ∀ v, P2 2 3 v = 0 := fun v => by
    have h := ht1 (singleBlock 3 v) 4
    rw [ht6_s3] at h
    exact h.symm.trans (hP2_45 v)
  have hP2_02 : ∀ v, P2 0 2 v = 0 := fun v => by
    have h := ht1 (singleBlock 2 v) 1
    rw [ht6_s2] at h
    exact h.symm.trans (hP2_14 v)
  have hP2_12 : ∀ v, P2 1 2 v = 0 := fun v => by
    have h := ht1 (singleBlock 2 v) 3
    rw [ht6_s2] at h
    exact h.symm.trans (hP2_34 v)
  have hP2_01 : ∀ v, P2 0 1 v = 0 := fun v => by
    have h := ht1 (singleBlock 1 v) 1
    rw [ht6_s1] at h
    exact h.symm.trans (hP2_13 v)
  -- 3. Diagonal equalities for P2 from `tBlock6` and `diffFBlock`
  have hP2_11 : ∀ v, P2 1 1 v = P2 0 0 v := fun v => by
    have h := ht1 (singleBlock 0 v) 1
    rw [ht6_s0] at h
    exact h
  have hP2_33 : ∀ v, P2 3 3 v = P2 0 0 v := fun v => by
    have h := ht1 (singleBlock 1 v) 3
    rw [ht6_s1] at h
    exact h.trans (hP2_11 v)
  have hP2_55 : ∀ v, P2 5 5 v = P2 0 0 v := fun v => by
    have h := ht1 (singleBlock 3 v) 5
    rw [ht6_s3] at h
    exact h.trans (hP2_33 v)
  have hP2_44 : ∀ v, P2 4 4 v = P2 2 2 v := fun v => by
    have h := ht1 (singleBlock 2 v) 4
    rw [ht6_s2] at h
    exact h
  have hP3_00 : ∀ v, P3 0 0 v = P2 0 0 v := fun v => by
    have h := hd1 (singleBlock 0 v) 3
    change unpackBlock (f1 (packBlock hd (diffFBlock (singleBlock 0 v)))) 3 = P3 0 0 v at h
    rw [hF_s0, pack_add, hf1_add, unpack_add] at h
    change P2 3 3 v + P2 3 4 v = P3 0 0 v at h
    rw [hP2_34, add_zero, hP2_33] at h
    exact h.symm
  -- 4. Equations from `diffGBlock` linking `P1`, `P2`, and `jordanShift`
  have hP2_22 : ∀ v, P2 2 2 v = P1 0 0 v := fun v => by
    have h := hd0 (singleBlock 2 v) 1
    rw [hG_s2] at h
    change unpackBlock (f0 (packBlock hd (singleBlock 1 (-v)))) 1 =
      jordanShift (P2 1 2 v) - P2 2 2 v at h
    have hneg : packBlock hd (singleBlock (1 : Fin 2) (-v)) =
        -packBlock hd (singleBlock (1 : Fin 2) v) := by
      have h1 : singleBlock (1 : Fin 2) (-v) = (-1 : K) • singleBlock (1 : Fin 2) v := by
        rw [← singleBlock_smul]; congr 1; funext r; simp [smul_eq_mul]
      rw [h1]
      funext idx; simp [packBlock, smul_eq_mul]
    rw [hneg, lin_map_neg f0 hf0_add] at h
    change -P1 1 1 v = jordanShift (P2 1 2 v) - P2 2 2 v at h
    rw [hP2_12, hP1_11] at h
    have hj0 : jordanShift (0 : Fin d → K) = 0 := by
      funext r; dsimp only [jordanShift, Pi.zero_apply]; split_ifs <;> rfl
    rw [hj0, zero_sub] at h
    exact (neg_inj.mp h).symm
  have hG00 : ∀ v, P1 0 0 (jordanShift v) = jordanShift (P2 0 0 v) := fun v => by
    have h := hd0 (singleBlock 0 v) 0
    rw [hG_s0] at h
    exact h
  have hP2_21 : ∀ v, P2 2 1 v = 0 := fun v => by
    have h := hd0 (singleBlock 1 v) 1
    rw [hG_s1] at h
    change P1 1 1 (jordanShift v) = jordanShift (P2 1 1 v) - P2 2 1 v at h
    rw [hP1_11, hP2_11, hG00] at h
    have hsub : jordanShift (P2 0 0 v) - P2 2 1 v = jordanShift (P2 0 0 v) - 0 := by
      rw [sub_zero]; exact h.symm
    exact sub_right_inj.mp hsub
  have hP2_43 : ∀ v, P2 4 3 v = 0 := fun v => by
    have h := ht1 (singleBlock 1 v) 4
    rw [ht6_s1] at h
    exact h.trans (hP2_21 v)
  have hP2_00 : ∀ v, P2 0 0 v = P1 0 0 v := fun v => by
    have h := hd1 (singleBlock 0 v) 4
    change unpackBlock (f1 (packBlock hd (diffFBlock (singleBlock 0 v)))) 4 = P3 0 0 v at h
    rw [hF_s0, pack_add, hf1_add, unpack_add] at h
    change P2 4 3 v + P2 4 4 v = P3 0 0 v at h
    rw [hP2_43, zero_add, hP2_44, hP2_22, hP3_00] at h
    exact h.symm
  -- Assemble all 7 conclusions
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab v
    rcases a with ⟨_ | _ | ha2⟩ <;> rcases b with ⟨_ | _ | hb2⟩ <;> first | (dsimp at hab; omega) | omega | exact hP1_01 v
  · intro a b hab v
    rcases a with ⟨_ | _ | _ | _ | _ | _ | ha6⟩ <;> rcases b with ⟨_ | _ | _ | _ | _ | _ | hb6⟩
    all_goals first
      | (dsimp at hab; omega)
      | omega
      | exact hP2_01 v | exact hP2_02 v | exact hP2_03 v | exact hP2_04 v | exact hP2_05 v
      | exact hP2_12 v | exact hP2_13 v | exact hP2_14 v | exact hP2_15 v
      | exact hP2_23 v | exact hP2_24 v | exact hP2_25 v
      | exact hP2_34 v | exact hP2_35 v | exact hP2_45 v
  · intro a b hab v
    rcases a with ⟨_ | _ | ha2⟩ <;> rcases b with ⟨_ | _ | hb2⟩ <;> first | (dsimp at hab; omega) | omega | exact hP3_01 v
  · intro a v
    rcases a with ⟨_ | _ | ha2⟩ <;> first | rfl | exact hP1_11 v | omega
  · intro a v
    rcases a with ⟨_ | _ | _ | _ | _ | _ | ha6⟩
    · exact hP2_00 v
    · exact (hP2_11 v).trans (hP2_00 v)
    · exact hP2_22 v
    · exact (hP2_33 v).trans (hP2_00 v)
    · exact (hP2_44 v).trans (hP2_22 v)
    · exact (hP2_55 v).trans (hP2_00 v)
    · omega
  · intro a v
    rcases a with ⟨_ | _ | ha2⟩
    · exact (hP3_00 v).trans (hP2_00 v)
    · exact (hP3_11 v).trans ((hP3_00 v).trans (hP2_00 v))
    · omega
  · intro v
    rw [hG00, hP2_00]

private lemma bandComplex_idemp_eq_zero_of_A_zero {K : Type u} [Field K]
    (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (d : ℕ) (hd : 0 < d)
    (φ : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd))
    (hidem : ∀ i x, φ.map i (φ.map i x) = φ.map i x)
    (hA0 : ∀ v : Fin d → K,
      unpackBlock
        (φ.map (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn⟩ : Fin n)
          (packBlock hd (singleBlock (0 : Fin 2) v))) 0 = 0) :
    ∀ i x, φ.map i x = 0 := by
  obtain ⟨hP1_lt, hP2_lt, hP3_lt, hP1_eq, hP2_eq, hP3_eq, _⟩ :=
    bandComplex_end_structure m n hm hn d hd φ
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let f0 : (Fin (2 * d) → K) → (Fin (2 * d) → K) := φ.map i0
  let f1 : (Fin (6 * d) → K) → (Fin (6 * d) → K) := φ.map i1
  let f2 : (Fin (2 * d) → K) → (Fin (2 * d) → K) := φ.map i2
  have h0 : ∀ x, f0 x = 0 :=
    block_strict_lower_idemp_eq_zero hd f0 (φ.map_add i0) (hidem i0)
      (fun a b hab v => by
        rcases Nat.eq_or_lt_of_le hab with heq | hlt
        · have hab' : a = b := Fin.ext heq
          subst hab'
          exact (hP1_eq a v).trans (hA0 v)
        · exact hP1_lt a b hlt v)
  have h1 : ∀ x, f1 x = 0 :=
    block_strict_lower_idemp_eq_zero hd f1 (φ.map_add i1) (hidem i1)
      (fun a b hab v => by
        rcases Nat.eq_or_lt_of_le hab with heq | hlt
        · have hab' : a = b := Fin.ext heq
          subst hab'
          exact (hP2_eq a v).trans (hA0 v)
        · exact hP2_lt a b hlt v)
  have h2 : ∀ x, f2 x = 0 :=
    block_strict_lower_idemp_eq_zero hd f2 (φ.map_add i2) (hidem i2)
      (fun a b hab v => by
        rcases Nat.eq_or_lt_of_le hab with heq | hlt
        · have hab' : a = b := Fin.ext heq
          subst hab'
          exact (hP3_eq a v).trans (hA0 v)
        · exact hP3_lt a b hlt v)
  intro i x
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact h0 x
  | 1 => exact h1 x
  | 2 => exact h2 x
  | _ + 3 =>
    funext r
    exact r.elim0

private lemma bandComplex_indecomposable {K : Type u} [Field K]
    (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (d : ℕ) (hd : 0 < d) :
    IsIndecomposable (bandComplex K m n hm hn d hd) := by
  let C := bandComplex K m n hm hn d hd
  refine ⟨⟨⟨0, by omega⟩, by change 0 < 2 * d; omega⟩, fun φ hidem => ?_⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let f0 : (Fin (2 * d) → K) → (Fin (2 * d) → K) := φ.map i0
  have hf0_add : ∀ u v, f0 (u + v) = f0 u + f0 v := φ.map_add i0
  have hf0_smul : ∀ (c : K) u, f0 (c • u) = c • f0 u := φ.map_smul i0
  let A : (Fin d → K) → (Fin d → K) := fun v =>
    unpackBlock (f0 (packBlock hd (singleBlock (0 : Fin 2) v))) 0
  obtain ⟨hP1_lt, _, _, _, _, _, hA_comm⟩ := bandComplex_end_structure m n hm hn d hd φ
  have hA_add : ∀ x y, A (x + y) = A x + A y := fun x y => by
    dsimp only [A]
    rw [singleBlock_add, pack_add, hf0_add, unpack_add]
    rfl
  have hA_smul : ∀ (c : K) x, A (c • x) = c • A x := fun c x => by
    dsimp only [A]
    rw [singleBlock_smul]
    have hpack_smul : packBlock hd (c • singleBlock (0 : Fin 2) x) =
        c • packBlock hd (singleBlock (0 : Fin 2) x) := rfl
    rw [hpack_smul, hf0_smul, unpack_smul]
    rfl
  have hA_idem : ∀ x, A (A x) = A x := fun x => by
    have hdecomp : f0 (packBlock hd (singleBlock (0 : Fin 2) x)) =
        packBlock hd (singleBlock (0 : Fin 2) (A x)) +
        packBlock hd (singleBlock (1 : Fin 2)
          (unpackBlock (f0 (packBlock hd (singleBlock (0 : Fin 2) x))) 1)) := by
      conv_lhs => rw [← pack_unpack hd (f0 (packBlock hd (singleBlock (0 : Fin 2) x)))]
      rw [pack_eq_sum_singleBlock hd, fin_sum_univ_castSucc, fin_sum_univ_castSucc]
      simp [A]
    have h1 : unpackBlock (f0 (f0 (packBlock hd (singleBlock (0 : Fin 2) x)))) 0 =
        unpackBlock (f0 (packBlock hd (singleBlock (0 : Fin 2) x))) 0 :=
      congrArg (fun w => unpackBlock w 0) (hidem i0 (packBlock hd (singleBlock (0 : Fin 2) x)))
    conv_lhs at h1 => rw [hdecomp, hf0_add, unpack_add]
    have h01 : unpackBlock (f0 (packBlock hd (singleBlock (1 : Fin 2)
        (unpackBlock (f0 (packBlock hd (singleBlock (0 : Fin 2) x))) 1)))) 0 = 0 :=
      hP1_lt 0 1 (by decide) _
    change A (A x) + unpackBlock (f0 (packBlock hd (singleBlock (1 : Fin 2)
        (unpackBlock (f0 (packBlock hd (singleBlock (0 : Fin 2) x))) 1)))) 0 = A x at h1
    rw [h01, add_zero] at h1
    exact h1
  rcases idemp_comm_jordan_zero_or_id hd A hA_add hA_smul hA_idem hA_comm with hA0 | hAid
  · left
    exact bandComplex_idemp_eq_zero_of_A_zero m n hm hn d hd φ hidem hA0
  · right
    let ψ : ComplexHom C C :=
      { map := fun i x => x - φ.map i x
        map_add := fun i x y => by rw [φ.map_add]; funext r; exact add_sub_add_comm _ _ _ _
        map_smul := fun i c x => by rw [φ.map_smul]; funext r; exact (mul_sub c _ _).symm
        map_comm_t := fun i x => by rw [lin_map_sub (C.tOp i) (C.tOp_add i), φ.map_comm_t]
        map_comm_d := fun i x => by rw [lin_map_sub (C.diff i) (C.diff_add i), φ.map_comm_d] }
    have hψ_idem : ∀ i x, ψ.map i (ψ.map i x) = ψ.map i x := fun i x => by
      dsimp only [ψ]
      rw [lin_map_sub (φ.map i) (φ.map_add i), hidem]
      funext r
      simp
    have hψ_A0 : ∀ v : Fin d → K,
        unpackBlock (ψ.map i0 (packBlock hd (singleBlock (0 : Fin 2) v))) 0 = 0 := fun v => by
      have hsub : unpackBlock (ψ.map i0 (packBlock hd (singleBlock (0 : Fin 2) v))) 0 =
          unpackBlock (packBlock hd (singleBlock (0 : Fin 2) v) -
            f0 (packBlock hd (singleBlock (0 : Fin 2) v))) 0 := rfl
      rw [hsub]
      change unpackBlock (packBlock hd (singleBlock (0 : Fin 2) v)) 0 - A v = 0
      rw [unpack_pack, hAid]
      exact sub_self v
    have hψ0 := bandComplex_idemp_eq_zero_of_A_zero m n hm hn d hd ψ hψ_idem hψ_A0
    intro i x
    exact (sub_eq_zero.mp (hψ0 i x)).symm

private lemma bandComplex_not_iso {K : Type u} [Field K]
    (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hne : d₁ ≠ d₂) :
    ¬ ∃ (f : ComplexHom (bandComplex K m n hm hn d₁ hd₁) (bandComplex K m n hm hn d₂ hd₂))
        (g : ComplexHom (bandComplex K m n hm hn d₂ hd₂) (bandComplex K m n hm hn d₁ hd₁)),
      IsComplexIso f g := by
  rintro ⟨f, g, hiso⟩
  let i0 : Fin n := ⟨0, by omega⟩
  have hdim := fin_linear_equiv_eq_dim (f.map i0) (g.map i0)
    (f.map_add i0) (f.map_smul i0) (g.map_add i0) (g.map_smul i0)
    (hiso.1 i0) (hiso.2 i0)
  change 2 * d₁ = 2 * d₂ at hdim
  omega

end Part2

end OMA.P_mo_328271

theorem OMA.solution : type_of% @OMA.S_mo_328271.main := by
  refine ⟨?_, ?_⟩
  · intro K _ n _
    exact ⟨OMA.P_mo_328271.stalkComplex_indecomposable n,
      OMA.P_mo_328271.pairComplex_indecomposable n,
      OMA.P_mo_328271.stalk_not_iso_stalk n,
      OMA.P_mo_328271.pair_not_iso_pair n,
      OMA.P_mo_328271.stalk_not_iso_pair n⟩
  · intro K _ m n hm hn
    exact ⟨OMA.P_mo_328271.bandComplex_indecomposable m n hm hn,
      OMA.P_mo_328271.bandComplex_not_iso m n hm hn⟩
