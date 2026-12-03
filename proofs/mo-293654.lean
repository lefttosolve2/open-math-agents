import OMAStatements.S_mo_293654

/-! Compatibility of the odd Connes-Chern pairing with Connes' periodicity operator `S`.
Using `x = u⁻¹ - 1` and `y = u - 1` with `xy = yx = -(x + y)`, we collapse
`b (1 + ... + (2n+3)λ^{2n+2}) b' φ` on the alternating `(2n+4)`-tuple via cyclic shift
symmetry `λ φ = φ`, telescope adjacent terms via `D`/`E` defect tuples, and reduce the
remaining `y²` boundary term using `(b φ)(x, y, ..., x, y, y) = 0`. -/

open OMA.S_mo_293654 Finset

section Helpers

private lemma mod_eq_sub_of_lt {m x : ℕ} (h1 : m ≤ x) (h2 : x < 2 * m) : x % m = x - m := by
  conv_lhs => rw [show x = (x - m) + m by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma fin_sub_val {N : ℕ} (a b : Fin (N + 1)) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else a.val + (N + 1) - b.val := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.sub_def]; dsimp
  split_ifs with h
  · rw [mod_eq_sub_of_lt (by omega) (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma fin_add_val {N : ℕ} (a b : Fin (N + 1)) :
    (a + b).val = if a.val + b.val < N + 1 then a.val + b.val else a.val + b.val - (N + 1) := by
  have ha := a.isLt; have hb := b.isLt
  rw [Fin.add_def]; dsimp
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · exact mod_eq_sub_of_lt (by omega) (by omega)

private def fNat (m r : ℕ) : Fin (m + 1) := ⟨r % (m + 1), Nat.mod_lt r (Nat.succ_pos m)⟩

private lemma fNat_add_one (m r : ℕ) : fNat m r + 1 = fNat m (r + 1) := by
  ext; simp [fNat, Fin.add_def, Nat.add_mod]

private lemma fNat_val_of_lt {m r : ℕ} (hr : r < m + 1) : (fNat m r).val = r := by
  simp [fNat, Nat.mod_eq_of_lt hr]

private lemma cyclicOp_apply {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) (a : Fin (m + 1) → A) :
    cyclicOp φ a = ((-1 : k) ^ m) * φ (fun j => a (j - 1)) := by
  simp [cyclicOp, MultilinearMap.domDomCongr_apply, smul_eq_mul, sub_eq_add_neg]

private lemma cyclicOp_iterate_apply {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) (r : ℕ) (a : Fin (m + 1) → A) :
    (cyclicOp^[r] φ) a = ((-1 : k) ^ (m * r)) * φ (fun j => a (j - fNat m r)) := by
  induction r generalizing a with
  | zero => simp [fNat]
  | succ r ih =>
    rw [Function.iterate_succ_apply', cyclicOp_apply, ih]
    have hs : (fun j : Fin (m + 1) => a ((j - fNat m r) - 1)) =
        fun j => a (j - fNat m (r + 1)) := by
      ext j; congr 1; rw [← fNat_add_one, sub_sub]
    rw [hs, ← mul_assoc, ← pow_add]; congr 2; ring

private lemma cyclicOp_even_iterate {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (n r : ℕ)
    (ψ : Cochain k A (2 * n + 2)) (a : Fin (2 * n + 3) → A) :
    (cyclicOp^[r] ψ) a = ψ (fun j => a (j - fNat (2 * n + 2) r)) := by
  rw [cyclicOp_iterate_apply]
  have hpow : (-1 : k) ^ ((2 * n + 2) * r) = 1 := by
    rw [show (2 * n + 2) * r = 2 * ((n + 1) * r) by ring, pow_mul]; simp
  rw [hpow, one_mul]

private lemma cyclic_shift_sub {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}
    {φ : Cochain k A (2 * n + 1)} (hcyc : cyclicOp φ = φ) (r : ℕ) (a : Fin (2 * n + 2) → A) :
    φ (fun j => a (j - fNat (2 * n + 1) r)) = ((-1 : k) ^ r) * φ a := by
  have hit : cyclicOp^[r] φ = φ := by
    induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', ih, hcyc]
  have h := congrFun (congrArg DFunLike.coe hit) a
  rw [cyclicOp_iterate_apply] at h
  have hpow : (-1 : k) ^ ((2 * n + 1) * r) = (-1 : k) ^ r := by
    rw [show (2 * n + 1) * r = 2 * (n * r) + r by ring, pow_add, pow_mul]; simp
  rw [hpow] at h
  have hm := congrArg (((-1 : k) ^ r) * ·) h
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul] at hm; simpa using hm

private lemma cyclic_shift_add {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}
    {φ : Cochain k A (2 * n + 1)} (hcyc : cyclicOp φ = φ) (r : ℕ) (a : Fin (2 * n + 2) → A) :
    φ (fun j => a (j + fNat (2 * n + 1) r)) = ((-1 : k) ^ r) * φ a := by
  have h := cyclic_shift_sub hcyc r (fun j => a (j + fNat (2 * n + 1) r))
  have heq : (fun j : Fin (2 * n + 2) => a ((j - fNat (2 * n + 1) r) + fNat (2 * n + 1) r)) = a := by
    ext j; congr 1; exact sub_add_cancel j (fNat (2 * n + 1) r)
  rw [heq] at h
  have hm := congrArg (((-1 : k) ^ r) * ·) h.symm
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul] at hm; simpa using hm

private lemma bPrime_eq_neg_wrap {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {n : ℕ}
    {φ : Cochain k A (2 * n + 1)} (hb : b φ = 0) (a : Fin (2 * n + 3) → A) :
    bPrime φ a = - φ (wrapArgs a) := by
  have h := congrFun (congrArg DFunLike.coe hb) a
  change bPrime φ a + ((-1 : k) ^ (2 * n + 2)) * φ (wrapArgs a) = 0 at h
  have hpow : (-1 : k) ^ (2 * n + 2) = 1 := by
    rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]; simp
  rw [hpow, one_mul, add_eq_zero_iff_eq_neg] at h; exact h

private lemma xy_mul {A : Type*} [Ring A] (u : Aˣ) :
    (((u⁻¹ : Aˣ) : A) - 1) * ((u : A) - 1) = -((((u⁻¹ : Aˣ) : A) - 1) + ((u : A) - 1)) := by
  have huv : ((u⁻¹ : Aˣ) : A) * (u : A) = 1 := by rw [← Units.val_mul]; simp
  calc (((u⁻¹ : Aˣ) : A) - 1) * ((u : A) - 1)
      = ((u⁻¹ : Aˣ) : A) * (u : A) - ((u⁻¹ : Aˣ) : A) - (u : A) + 1 := by noncomm_ring
    _ = -((((u⁻¹ : Aˣ) : A) - 1) + ((u : A) - 1)) := by rw [huv]; abel

private lemma yx_mul {A : Type*} [Ring A] (u : Aˣ) :
    ((u : A) - 1) * (((u⁻¹ : Aˣ) : A) - 1) = -((((u⁻¹ : Aˣ) : A) - 1) + ((u : A) - 1)) := by
  have hvu : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := by rw [← Units.val_mul]; simp
  calc ((u : A) - 1) * (((u⁻¹ : Aˣ) : A) - 1)
      = (u : A) * ((u⁻¹ : Aˣ) : A) - (u : A) - ((u⁻¹ : Aˣ) : A) + 1 := by noncomm_ring
    _ = -((((u⁻¹ : Aˣ) : A) - 1) + ((u : A) - 1)) := by rw [hvu]; abel

private lemma map_neg_at {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) (a b : Fin (m + 1) → A) (i : Fin (m + 1))
    (h0 : a i = - b i) (h1 : ∀ j ≠ i, a j = b j) : φ a = - φ b := by
  have ha : a = Function.update b i ((-1 : k) • b i) := by
    ext j; by_cases hj : j = i <;> simp [hj, h0, h1]
  have hb : b = Function.update b i (b i) := by simp
  rw [ha, φ.map_update_smul, ← hb]; simp [smul_eq_mul]

private lemma map_add_at {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) (a : Fin (m + 1) → A) (i : Fin (m + 1)) (u v : A) (h : a i = u + v) :
    φ a = φ (Function.update a i u) + φ (Function.update a i v) := by
  have ha : a = Function.update a i (u + v) := by ext j; by_cases hj : j = i <;> simp [hj, h]
  conv_lhs => rw [ha]
  rw [φ.map_update_add]

private lemma map_neg_add_at {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {m : ℕ}
    (φ : Cochain k A m) (a : Fin (m + 1) → A) (i : Fin (m + 1)) (u v : A)
    (h : a i = -(u + v)) :
    φ a = - φ (Function.update a i u) - φ (Function.update a i v) := by
  have ha : a = Function.update a i (-(u + v)) := by ext j; by_cases hj : j = i <;> simp [hj, h]
  conv_lhs => rw [ha]
  rw [← neg_one_smul k (u + v), φ.map_update_smul, φ.map_update_add]
  simp [smul_eq_mul]; ring

private def altTail {A : Type*} [Ring A] (u : Aˣ) (n : ℕ) : Fin (2 * n + 2) → A :=
  fun i => if i.val = 2 * n + 1 then ((u : A) - 1) * ((u : A) - 1) else altTuple u n i

private lemma phi_altTail {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (n : ℕ)
    {φ : Cochain k A (2 * n + 1)} (hφ : IsCyclicCocycle φ) (u : Aˣ) :
    φ (altTail u n) = -(2 : k) * φ (altTuple u n) := by
  let x : A := ((u⁻¹ : Aˣ) : A) - 1; let y : A := (u : A) - 1
  let z : Fin (2 * n + 3) → A := fun j => if j.val % 2 = 0 ∧ j.val < 2 * n + 2 then x else y
  let tX (i : ℕ) (j : Fin (2 * n + 2)) : A :=
    if j.val < i then z j.castSucc else if j.val = i then x else z j.succ
  let tY (i : ℕ) (j : Fin (2 * n + 2)) : A :=
    if j.val < i then z j.castSucc else if j.val = i then y else z j.succ
  have hface_split (i : Fin (2 * n + 1)) :
      φ (faceArgs i.castSucc z) = - (φ (tX i.val) + φ (tY i.val)) := by
    have hz : z i.castSucc.castSucc * z i.castSucc.succ = -(x + y) := by
      dsimp [z]; split_ifs <;> first | exact xy_mul u | exact yx_mul u | omega
    have hs := map_neg_add_at φ (faceArgs i.castSucc z) i.castSucc x y (by simp [faceArgs, hz])
    have hx : Function.update (faceArgs i.castSucc z) i.castSucc x = tX i.val := by
      ext j; simp only [Function.update_apply, faceArgs, tX, Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> simp_all
    have hy : Function.update (faceArgs i.castSucc z) i.castSucc y = tY i.val := by
      ext j; simp only [Function.update_apply, faceArgs, tY, Fin.ext_iff, Fin.val_castSucc]
      split_ifs <;> simp_all
    rw [hx, hy] at hs; rw [hs]; ring
  have hX_pair (r : ℕ) (hr : 2 * r + 1 < 2 * n + 1) : tX (2 * r) = tX (2 * r + 1) := by
    ext j; dsimp [tX, z]; split_ifs <;> try rfl
    all_goals omega
  have hY_pair (r : ℕ) (hr : 2 * r + 2 < 2 * n + 1) : tY (2 * r + 1) = tY (2 * r + 2) := by
    ext j; dsimp [tY, z]; split_ifs <;> try rfl
    all_goals omega
  have hsum_bp : ∑ i : Fin (2 * n + 1), ((-1 : k) ^ (i : ℕ)) * φ (faceArgs i.castSucc z) =
      - φ (tY 0) - φ (tX (2 * n)) := by
    simp_rw [hface_split]
    have hsplit : ∀ (m : ℕ) (hm : 2 * m ≤ 2 * n),
        (∑ i ∈ range (2 * m + 1), ((-1 : k) ^ i) * -(φ (tX i) + φ (tY i))) =
          - φ (tY 0) - φ (tX (2 * m)) := by
      intro m; induction m with
      | zero => intro _; simp; ring
      | succ m ih =>
        intro hm
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, sum_range_succ, sum_range_succ, ih (by omega)]
        have hp1 : (-1 : k) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; simp
        have hp2 : (-1 : k) ^ (2 * m + 2) = 1 := by rw [← mul_add_one, pow_mul]; simp
        rw [hp1, hp2, ← hX_pair m (by omega), ← hY_pair m (by omega)]; ring
    rw [Fin.sum_univ_eq_sum_range (fun i => ((-1 : k) ^ i) * -(φ (tX i) + φ (tY i))) (2 * n + 1)]
    exact hsplit n le_rfl
  have htX_last : tX (2 * n) = altTuple u n := by
    ext j; dsimp [tX, z, altTuple]; split_ifs <;> try rfl
    all_goals omega
  have hface_last : faceArgs (Fin.last (2 * n + 1)) z = altTail u n := by
    ext j; dsimp [faceArgs, z, altTail, altTuple]; split_ifs <;> try rfl
    all_goals omega
  have hwrap : φ (wrapArgs z) = - φ (altTuple u n) + φ (tY 0) := by
    have hz : z (Fin.last (2 * n + 2)) * z 0 = -(x + y) := by
      simp only [z, Fin.val_last, Fin.val_zero, Nat.zero_mod, Nat.zero_lt_succ, and_self, ↓reduceIte]
      have h1 : ¬ ((2 * n + 2) % 2 = 0 ∧ 2 * n + 2 < 2 * n + 2) := by omega
      rw [if_neg h1]; exact yx_mul u
    have hs := map_neg_add_at φ (wrapArgs z) 0 x y (by simp [wrapArgs, hz])
    have hx : Function.update (wrapArgs z) 0 x = altTuple u n := by
      ext j; simp only [Function.update_apply, wrapArgs, z, altTuple, Fin.ext_iff, Fin.val_zero,
        Fin.val_castSucc]
      split_ifs <;> try rfl
      all_goals omega
    have hy : Function.update (wrapArgs z) 0 y = fun j => (tY 0) (j - fNat (2 * n + 1) 1) := by
      ext j
      have hsub : (j - fNat (2 * n + 1) 1).val = if j.val = 0 then 2 * n + 1 else j.val - 1 := by
        rw [fin_sub_val, fNat_val_of_lt (by omega)]; split_ifs <;> omega
      simp only [Function.update_apply, wrapArgs, tY, z, Fin.ext_iff, Fin.val_zero, Fin.val_castSucc,
        Fin.val_succ, hsub]
      split_ifs <;> try rfl
      all_goals omega
    rw [hx, hy, cyclic_shift_sub hφ.2 1] at hs; rw [hs]; ring
  have hb := congrFun (congrArg DFunLike.coe hφ.1) z
  change bPrime φ z + ((-1 : k) ^ (2 * n + 2)) * φ (wrapArgs z) = 0 at hb
  have hp_even : (-1 : k) ^ (2 * n + 2) = 1 := by rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]; simp
  have hp_last : (-1 : k) ^ (2 * n + 1) = -1 := by rw [pow_add, pow_mul]; simp
  rw [hp_even, one_mul, bPrime] at hb
  simp only [_root_.sum_apply, smul_apply, smul_eq_mul] at hb
  change (∑ i : Fin (2 * n + 2), ((-1 : k) ^ (i : ℕ)) * φ (faceArgs i z)) + φ (wrapArgs z) = 0 at hb
  rw [Fin.sum_univ_castSucc] at hb
  simp only [Fin.val_castSucc, Fin.val_last] at hb
  rw [hsum_bp, htX_last, hface_last, hp_last, hwrap] at hb
  linear_combination -hb

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (2 * K), f i = ∑ r ∈ range K, f (2 * r) + ∑ r ∈ range K, f (2 * r + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 2 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun r => f (2 * r)), sum_range_succ (fun r => f (2 * r + 1))]
    abel

private lemma sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (2 * K + 1), f i = ∑ r ∈ range (K + 1), f (2 * r) + ∑ r ∈ range K, f (2 * r + 1) := by
  rw [sum_range_succ, sum_range_two_mul, sum_range_succ (fun r => f (2 * r))]; abel

private def A_fn (M : ℕ) (t : Fin (2 * M + 1)) : ℕ :=
  ∑ r ∈ range (M + 1), ((t - fNat (2 * M) (2 * r)).val + 1)

private lemma A_coeff_even_step (M s : ℕ) (hs : s < 2 * M) (hev : s % 2 = 0) :
    (A_fn M ⟨s + 1, by omega⟩ : ℤ) - (A_fn M ⟨s, by omega⟩ : ℤ) = (M : ℤ) + 1 := by
  have hstep (r : ℕ) (hr : r ∈ range (M + 1)) :
      ((⟨s + 1, by omega⟩ - fNat (2 * M) (2 * r)).val + 1 : ℤ) -
        ((⟨s, by omega⟩ - fNat (2 * M) (2 * r)).val + 1 : ℤ) = 1 := by
    rw [mem_range] at hr
    rw [fin_sub_val, fin_sub_val, fNat_val_of_lt (by omega)]
    dsimp; split_ifs <;> omega
  simp only [A_fn, Nat.cast_sum, Nat.cast_add, Nat.cast_one, ← sum_sub_distrib]
  rw [sum_congr rfl hstep]; simp [card_range]

private lemma A_coeff_odd_step (M s : ℕ) (hs : s < 2 * M) (hod : s % 2 = 1) :
    (A_fn M ⟨s + 1, by omega⟩ : ℤ) - (A_fn M ⟨s, by omega⟩ : ℤ) = -(M : ℤ) := by
  let r₀ := (s + 1) / 2
  have hr₀ : r₀ ∈ range (M + 1) := by rw [mem_range]; omega
  have hstep (r : ℕ) (hr : r ∈ range (M + 1)) :
      ((⟨s + 1, by omega⟩ - fNat (2 * M) (2 * r)).val + 1 : ℤ) -
        ((⟨s, by omega⟩ - fNat (2 * M) (2 * r)).val + 1 : ℤ) = if r = r₀ then -(2 * (M : ℤ)) else 1 := by
    rw [mem_range] at hr
    rw [fin_sub_val, fin_sub_val, fNat_val_of_lt (by omega)]
    dsimp; split_ifs <;> omega
  simp only [A_fn, Nat.cast_sum, Nat.cast_add, Nat.cast_one, ← sum_sub_distrib]
  rw [sum_congr rfl hstep]
  have hsplit : (∑ x ∈ range (M + 1), if x = r₀ then -(2 * (M : ℤ)) else (1 : ℤ)) =
      (∑ _x ∈ range (M + 1), (1 : ℤ)) +
        ∑ x ∈ range (M + 1), if x = r₀ then -(2 * (M : ℤ) + 1) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => by split_ifs <;> ring
  rw [hsplit, sum_ite_eq', if_pos hr₀]; simp; ring

private lemma A_fn_even (M j : ℕ) (hj : j ≤ M) :
    A_fn M ⟨2 * j, by omega⟩ = A_fn M 0 + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := A_coeff_even_step M (2 * j) (by omega) (by omega)
    have h2 := A_coeff_odd_step M (2 * j + 1) (by omega) (by omega)
    have h0 := ih (by omega)
    have heq : (⟨2 * j + 1 + 1, by omega⟩ : Fin (2 * M + 1)) = ⟨2 * (j + 1), by omega⟩ := by
      ext; dsimp; omega
    rw [heq] at h2
    zify at h0 ⊢; linarith

private lemma A_fn_odd (M j : ℕ) (hj : j < M) :
    A_fn M ⟨2 * j + 1, by omega⟩ = A_fn M 0 + M + 1 + j := by
  have h1 := A_coeff_even_step M (2 * j) (by omega) (by omega)
  have h0 := A_fn_even M j (by omega)
  zify at h0 ⊢; linarith

private def uTuple {A : Type*} [Ring A] (u : Aˣ) (n : ℕ) : Fin (2 * n + 3) → A :=
  fun j => if j.val = 0 then (((u⁻¹ : Aˣ) : A) - 1) + ((u : A) - 1)
    else if j.val % 2 = 1 then ((u⁻¹ : Aˣ) : A) - 1 else (u : A) - 1

private def vTuple {A : Type*} [Ring A] (u : Aˣ) (n : ℕ) : Fin (2 * n + 3) → A :=
  fun j => if j.val = 0 then (((u⁻¹ : Aˣ) : A) - 1) + ((u : A) - 1)
    else if j.val % 2 = 1 then (u : A) - 1 else ((u⁻¹ : Aˣ) : A) - 1

private def dTuple {A : Type*} [Ring A] (u : Aˣ) (n r : ℕ) : Fin (2 * n + 2) → A :=
  fun j => if (j.val < r ∧ j.val % 2 = 0) ∨ (r ≤ j.val ∧ j.val % 2 = 1)
    then ((u⁻¹ : Aˣ) : A) - 1 else (u : A) - 1

private def eTuple {A : Type*} [Ring A] (u : Aˣ) (n r : ℕ) : Fin (2 * n + 2) → A :=
  fun j => if (j.val < r ∧ j.val % 2 = 0) ∨ (r ≤ j.val ∧ j.val % 2 = 1)
    then (u : A) - 1 else ((u⁻¹ : Aˣ) : A) - 1

private lemma periodicityS_eq_sum_uv {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) (φ : Cochain k A (2 * n + 1)) (hφ : IsCyclicCocycle φ) (u : Aˣ) :
    periodicityS φ (altTuple u (n + 1)) =
      ∑ t : Fin (2 * n + 3),
        (-(A_fn (n + 1) t : k) * φ (wrapArgs (fun j => uTuple u n (j - t))) +
          (A_fn (n + 1) (t - 1) : k) * φ (wrapArgs (fun j => vTuple u n (j - t)))) := by
  let a : Fin (2 * n + 4) → A := altTuple u (n + 1)
  let ψ : Cochain k A (2 * n + 2) :=
    ∑ r ∈ range (2 * n + 3), ((r + 1 : ℕ) : k) • (cyclicOp^[r] (bPrime φ))
  have hψ_eval (w : Fin (2 * n + 3) → A) :
      ψ w = - ∑ s : Fin (2 * n + 3), ((s.val + 1 : ℕ) : k) * φ (wrapArgs (fun j => w (j - s))) := by
    simp only [ψ, _root_.sum_apply, smul_apply, smul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [cyclicOp_even_iterate n, bPrime_eq_neg_wrap hφ.1]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hf : fNat (2 * n + 2) s.val = s := by ext; exact fNat_val_of_lt s.isLt
    rw [hf]; ring
  have hface_even (r : ℕ) (hr : r ≤ n + 1) :
      ψ (faceArgs ⟨2 * r, by omega⟩ a) = - ψ (fun j => uTuple u n (j - ⟨2 * r, by omega⟩)) := by
    apply map_neg_at ψ _ _ ⟨2 * r, by omega⟩
    · simp only [faceArgs, sub_self, lt_irrefl, ↓reduceIte, uTuple, a, altTuple, Fin.val_zero,
        Fin.val_castSucc, Fin.val_succ]
      rw [if_pos (by omega), if_neg (by omega)]; exact xy_mul u
    · intro j hj
      have hjne : j.val ≠ 2 * r := fun h => hj (Fin.ext h)
      simp only [faceArgs, uTuple, a, altTuple, hjne, ↓reduceIte, fin_sub_val,
        Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> try rfl
      all_goals omega
  have hface_odd (r : ℕ) (hr : r < n + 1) :
      ψ (faceArgs ⟨2 * r + 1, by omega⟩ a) = - ψ (fun j => vTuple u n (j - ⟨2 * r + 1, by omega⟩)) := by
    apply map_neg_at ψ _ _ ⟨2 * r + 1, by omega⟩
    · simp only [faceArgs, sub_self, lt_irrefl, ↓reduceIte, vTuple, a, altTuple, Fin.val_zero,
        Fin.val_castSucc, Fin.val_succ]
      rw [if_neg (by omega), if_pos (by omega)]; exact yx_mul u
    · intro j hj
      have hjne : j.val ≠ 2 * r + 1 := fun h => hj (Fin.ext h)
      simp only [faceArgs, vTuple, a, altTuple, hjne, ↓reduceIte, fin_sub_val,
        Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> try rfl
      all_goals omega
  have hwrap_a : ψ (wrapArgs a) = - ψ (vTuple u n) := by
    apply map_neg_at ψ _ _ 0
    · simp only [wrapArgs, vTuple, a, altTuple, Fin.val_zero, ↓reduceIte, Fin.val_last]
      rw [if_neg (by omega)]; exact yx_mul u
    · intro j hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [wrapArgs, vTuple, a, altTuple, hj0, ↓reduceIte, Fin.val_castSucc]
      split_ifs <;> try rfl
      all_goals omega
  have hstep1 : periodicityS φ a =
      ∑ r ∈ range (n + 2), ψ (fun j => uTuple u n (j - fNat (2 * n + 2) (2 * r))) -
      ∑ r ∈ range (n + 2), ψ (fun j => vTuple u n (j - (fNat (2 * n + 2) (2 * r) + 1))) := by
    have hp_odd : (-1 : k) ^ (2 * n + 3) = -1 := by
      rw [show 2 * n + 3 = 2 * (n + 1) + 1 by ring, pow_add, pow_mul]; simp
    have hS : periodicityS φ a =
        - (∑ i : Fin (2 * n + 3), ((-1 : k) ^ (i : ℕ)) * ψ (faceArgs i a)) + ψ (wrapArgs a) := by
      change -(b ψ a) = _
      simp only [b, bPrime, add_apply, _root_.sum_apply, smul_apply, smul_eq_mul, hp_odd]
      change -(∑ i : Fin (2 * n + 3), ((-1 : k) ^ (i : ℕ)) * ψ (faceArgs i a) + (-1) * ψ (wrapArgs a)) = _
      ring
    let faceTerm (i : ℕ) : k :=
      if h : i < 2 * n + 3 then ((-1 : k) ^ i) * ψ (faceArgs ⟨i, h⟩ a) else 0
    have hsum_face : ∑ i : Fin (2 * n + 3), ((-1 : k) ^ (i : ℕ)) * ψ (faceArgs i a) =
        ∑ i ∈ range (2 * n + 3), faceTerm i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [faceTerm, i.isLt]
    have hsplit_face : ∑ i ∈ range (2 * n + 3), faceTerm i =
        ∑ r ∈ range (n + 2), faceTerm (2 * r) + ∑ r ∈ range (n + 1), faceTerm (2 * r + 1) := by
      rw [show 2 * n + 3 = 2 * (n + 1) + 1 by ring, sum_range_two_mul_add_one]
    rw [hS, hsum_face, hsplit_face]
    have hev_sum : ∑ r ∈ range (n + 2), faceTerm (2 * r) =
        - ∑ r ∈ range (n + 2), ψ (fun j => uTuple u n (j - fNat (2 * n + 2) (2 * r))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [mem_range] at hr
      have h2r : 2 * r < 2 * n + 3 := by omega
      have hpow : (-1 : k) ^ (2 * r) = 1 := by rw [pow_mul]; simp
      have hf : fNat (2 * n + 2) (2 * r) = ⟨2 * r, h2r⟩ := by ext; exact fNat_val_of_lt h2r
      simp only [faceTerm, dif_pos h2r, hpow, one_mul, hface_even r (by omega), hf]
    have hodd_sum : ∑ r ∈ range (n + 1), faceTerm (2 * r + 1) =
        ∑ r ∈ range (n + 1), ψ (fun j => vTuple u n (j - (fNat (2 * n + 2) (2 * r) + 1))) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [mem_range] at hr
      have h2r : 2 * r + 1 < 2 * n + 3 := by omega
      have hpow : (-1 : k) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; simp
      have hf : fNat (2 * n + 2) (2 * r) + 1 = ⟨2 * r + 1, h2r⟩ := by
        rw [fNat_add_one]; ext; exact fNat_val_of_lt h2r
      simp only [faceTerm, dif_pos h2r, hpow, hface_odd r hr, hf]; ring
    rw [hev_sum, hodd_sum, hwrap_a]
    conv_rhs => rw [sum_range_succ (fun r => ψ (fun j => vTuple u n (j - (fNat (2 * n + 2) (2 * r) + 1))))]
    have hlast : fNat (2 * n + 2) (2 * (n + 1)) + 1 = (0 : Fin (2 * n + 3)) := by
      rw [fNat_add_one]; ext; simp only [fNat, Fin.val_zero]
      rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by ring, Nat.mod_self]
    rw [hlast]
    have hV0 : (fun j : Fin (2 * n + 3) => vTuple u n (j - 0)) = vTuple u n := by ext j; simp
    rw [hV0]; ring
  rw [hstep1]
  have hU_sum : ∑ r ∈ range (n + 2), ψ (fun j => uTuple u n (j - fNat (2 * n + 2) (2 * r))) =
      - ∑ t : Fin (2 * n + 3), (A_fn (n + 1) t : k) * φ (wrapArgs (fun j => uTuple u n (j - t))) := by
    simp_rw [hψ_eval]
    rw [Finset.sum_neg_distrib]; congr 1
    have hre : ∀ r ∈ range (n + 2),
        (∑ s : Fin (2 * n + 3), ((s.val + 1 : ℕ) : k) *
          φ (wrapArgs (fun j => uTuple u n (j - s - fNat (2 * n + 2) (2 * r))))) =
        ∑ t : Fin (2 * n + 3), (((t - fNat (2 * n + 2) (2 * r)).val + 1 : ℕ) : k) *
          φ (wrapArgs (fun j => uTuple u n (j - t))) := by
      intro r _
      refine Fintype.sum_equiv (Equiv.addRight (fNat (2 * n + 2) (2 * r))) _ _ fun s => ?_
      have h1 : s + fNat (2 * n + 2) (2 * r) - fNat (2 * n + 2) (2 * r) = s := add_sub_cancel_right _ _
      have h2 : (fun j : Fin (2 * n + 3) => uTuple u n (j - s - fNat (2 * n + 2) (2 * r))) =
          (fun j => uTuple u n (j - (s + fNat (2 * n + 2) (2 * r)))) := by ext j; congr 1; rw [sub_sub]
      simp only [Equiv.coe_addRight, h1, h2]
    rw [Finset.sum_congr rfl hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul]; simp only [A_fn, Nat.cast_sum, Nat.cast_add, Nat.cast_one]; rfl
  have hV_sum : ∑ r ∈ range (n + 2), ψ (fun j => vTuple u n (j - (fNat (2 * n + 2) (2 * r) + 1))) =
      - ∑ t : Fin (2 * n + 3), (A_fn (n + 1) (t - 1) : k) * φ (wrapArgs (fun j => vTuple u n (j - t))) := by
    simp_rw [hψ_eval]
    rw [Finset.sum_neg_distrib]; congr 1
    have hre : ∀ r ∈ range (n + 2),
        (∑ s : Fin (2 * n + 3), ((s.val + 1 : ℕ) : k) *
          φ (wrapArgs (fun j => vTuple u n (j - s - (fNat (2 * n + 2) (2 * r) + 1))))) =
        ∑ t : Fin (2 * n + 3), (((t - 1 - fNat (2 * n + 2) (2 * r)).val + 1 : ℕ) : k) *
          φ (wrapArgs (fun j => vTuple u n (j - t))) := by
      intro r _
      refine Fintype.sum_equiv (Equiv.addRight (fNat (2 * n + 2) (2 * r) + 1)) _ _ fun s => ?_
      have h1 : s + (fNat (2 * n + 2) (2 * r) + 1) - 1 - fNat (2 * n + 2) (2 * r) = s := by abel
      have h2 : (fun j : Fin (2 * n + 3) => vTuple u n (j - s - (fNat (2 * n + 2) (2 * r) + 1))) =
          (fun j => vTuple u n (j - (s + (fNat (2 * n + 2) (2 * r) + 1)))) := by ext j; congr 1; rw [sub_sub]
      simp only [Equiv.coe_addRight, h1, h2]
    rw [Finset.sum_congr rfl hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul]; simp only [A_fn, Nat.cast_sum, Nat.cast_add, Nat.cast_one]; rfl
  rw [hU_sum, hV_sum, sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => by ring

private lemma phi_u_odd {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) {φ : Cochain k A (2 * n + 1)} (hcyc : cyclicOp φ = φ) (u : Aˣ)
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < 2 * n + 2) (hod : t % 2 = 1) :
    φ (wrapArgs (fun j => uTuple u n (j - ⟨t, by omega⟩))) =
      φ (dTuple u n (t - 1)) + φ (dTuple u n t) - φ (eTuple u n t) - φ (eTuple u n (t + 1)) := by
  let x : A := ((u⁻¹ : Aˣ) : A) - 1; let y : A := (u : A) - 1
  let w := wrapArgs (fun j => uTuple u n (j - ⟨t, by omega⟩))
  have hw0 : w 0 = -(x + y) := by
    have hL : (Fin.last (2 * n + 2) - (⟨t, by omega⟩ : Fin (2 * n + 3))).val = 2 * n + 2 - t := by
      rw [fin_sub_val]; simp; omega
    have h0 : ((0 : Fin (2 * n + 3)) - ⟨t, by omega⟩).val = 2 * n + 3 - t := by
      rw [fin_sub_val]; simp; omega
    simp only [w, wrapArgs, uTuple, hL, h0, Fin.val_zero, ↓reduceIte]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    exact xy_mul u
  have hwt (z : A) : Function.update w 0 z ⟨t, ht2⟩ = x + y := by
    have hne : (⟨t, ht2⟩ : Fin (2 * n + 2)) ≠ 0 := by intro h; simp [Fin.ext_iff] at h; omega
    simp only [Function.update_apply, hne, ↓reduceIte, w, wrapArgs, uTuple, fin_sub_val, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hs0 := map_neg_add_at φ w 0 x y hw0
  have hsx := map_add_at φ (Function.update w 0 x) ⟨t, ht2⟩ x y (hwt x)
  have hsy := map_add_at φ (Function.update w 0 y) ⟨t, ht2⟩ x y (hwt y)
  have hxx : Function.update (Function.update w 0 x) ⟨t, ht2⟩ x =
      fun j => dTuple u n t (j - fNat (2 * n + 1) 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, uTuple, dTuple, fin_sub_val,
      fNat_val_of_lt (by omega : 1 < 2 * n + 2), Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hxy : Function.update (Function.update w 0 x) ⟨t, ht2⟩ y =
      fun j => dTuple u n (t - 1) (j - fNat (2 * n + 1) 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, uTuple, dTuple, fin_sub_val,
      fNat_val_of_lt (by omega : 1 < 2 * n + 2), Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hyx : Function.update (Function.update w 0 y) ⟨t, ht2⟩ x = eTuple u n (t + 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, uTuple, eTuple, fin_sub_val,
      Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hyy : Function.update (Function.update w 0 y) ⟨t, ht2⟩ y = eTuple u n t := by
    ext j; simp only [Function.update_apply, w, wrapArgs, uTuple, eTuple, fin_sub_val,
      Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  change φ w = _
  rw [hs0, hsx, hsy, hxx, hxy, hyx, hyy, cyclic_shift_sub hcyc 1, cyclic_shift_sub hcyc 1]; ring

private lemma phi_u_even {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) {φ : Cochain k A (2 * n + 1)} (hcyc : cyclicOp φ = φ) (u : Aˣ)
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < 2 * n + 2) (hev : t % 2 = 0) :
    φ (wrapArgs (fun j => uTuple u n (j - ⟨t, by omega⟩))) =
      - φ (dTuple u n t) - φ (dTuple u n (t + 1)) + φ (eTuple u n (t - 1)) + φ (eTuple u n t) := by
  let x : A := ((u⁻¹ : Aˣ) : A) - 1; let y : A := (u : A) - 1
  let w := wrapArgs (fun j => uTuple u n (j - ⟨t, by omega⟩))
  have hw0 : w 0 = -(x + y) := by
    have hL : (Fin.last (2 * n + 2) - (⟨t, by omega⟩ : Fin (2 * n + 3))).val = 2 * n + 2 - t := by
      rw [fin_sub_val]; simp; omega
    have h0 : ((0 : Fin (2 * n + 3)) - ⟨t, by omega⟩).val = 2 * n + 3 - t := by
      rw [fin_sub_val]; simp; omega
    simp only [w, wrapArgs, uTuple, hL, h0, Fin.val_zero, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact yx_mul u
  have hwt (z : A) : Function.update w 0 z ⟨t, ht2⟩ = x + y := by
    have hne : (⟨t, ht2⟩ : Fin (2 * n + 2)) ≠ 0 := by intro h; simp [Fin.ext_iff] at h; omega
    simp only [Function.update_apply, hne, ↓reduceIte, w, wrapArgs, uTuple, fin_sub_val, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hs0 := map_neg_add_at φ w 0 x y hw0
  have hsx := map_add_at φ (Function.update w 0 x) ⟨t, ht2⟩ x y (hwt x)
  have hsy := map_add_at φ (Function.update w 0 y) ⟨t, ht2⟩ x y (hwt y)
  have hxx : Function.update (Function.update w 0 x) ⟨t, ht2⟩ x = dTuple u n (t + 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, uTuple, dTuple, fin_sub_val,
      Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hxy : Function.update (Function.update w 0 x) ⟨t, ht2⟩ y = dTuple u n t := by
    ext j; simp only [Function.update_apply, w, wrapArgs, uTuple, dTuple, fin_sub_val,
      Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hyx : Function.update (Function.update w 0 y) ⟨t, ht2⟩ x =
      fun j => eTuple u n t (j - fNat (2 * n + 1) 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, uTuple, eTuple, fin_sub_val,
      fNat_val_of_lt (by omega : 1 < 2 * n + 2), Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hyy : Function.update (Function.update w 0 y) ⟨t, ht2⟩ y =
      fun j => eTuple u n (t - 1) (j - fNat (2 * n + 1) 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, uTuple, eTuple, fin_sub_val,
      fNat_val_of_lt (by omega : 1 < 2 * n + 2), Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  change φ w = _
  rw [hs0, hsx, hsy, hxx, hxy, hyx, hyy, cyclic_shift_sub hcyc 1, cyclic_shift_sub hcyc 1]; ring

private lemma phi_v_odd {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) {φ : Cochain k A (2 * n + 1)} (hcyc : cyclicOp φ = φ) (u : Aˣ)
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < 2 * n + 2) (hod : t % 2 = 1) :
    φ (wrapArgs (fun j => vTuple u n (j - ⟨t, by omega⟩))) =
      φ (eTuple u n (t - 1)) + φ (eTuple u n t) - φ (dTuple u n t) - φ (dTuple u n (t + 1)) := by
  let x : A := ((u⁻¹ : Aˣ) : A) - 1; let y : A := (u : A) - 1
  let w := wrapArgs (fun j => vTuple u n (j - ⟨t, by omega⟩))
  have hw0 : w 0 = -(x + y) := by
    have hL : (Fin.last (2 * n + 2) - (⟨t, by omega⟩ : Fin (2 * n + 3))).val = 2 * n + 2 - t := by
      rw [fin_sub_val]; simp; omega
    have h0 : ((0 : Fin (2 * n + 3)) - ⟨t, by omega⟩).val = 2 * n + 3 - t := by
      rw [fin_sub_val]; simp; omega
    simp only [w, wrapArgs, vTuple, hL, h0, Fin.val_zero, ↓reduceIte]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    exact yx_mul u
  have hwt (z : A) : Function.update w 0 z ⟨t, ht2⟩ = x + y := by
    have hne : (⟨t, ht2⟩ : Fin (2 * n + 2)) ≠ 0 := by intro h; simp [Fin.ext_iff] at h; omega
    simp only [Function.update_apply, hne, ↓reduceIte, w, wrapArgs, vTuple, fin_sub_val, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hs0 := map_neg_add_at φ w 0 x y hw0
  have hsx := map_add_at φ (Function.update w 0 x) ⟨t, ht2⟩ x y (hwt x)
  have hsy := map_add_at φ (Function.update w 0 y) ⟨t, ht2⟩ x y (hwt y)
  have hxx : Function.update (Function.update w 0 x) ⟨t, ht2⟩ x = dTuple u n t := by
    ext j; simp only [Function.update_apply, w, wrapArgs, vTuple, dTuple, fin_sub_val,
      Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hxy : Function.update (Function.update w 0 x) ⟨t, ht2⟩ y = dTuple u n (t + 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, vTuple, dTuple, fin_sub_val,
      Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hyx : Function.update (Function.update w 0 y) ⟨t, ht2⟩ x =
      fun j => eTuple u n (t - 1) (j - fNat (2 * n + 1) 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, vTuple, eTuple, fin_sub_val,
      fNat_val_of_lt (by omega : 1 < 2 * n + 2), Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hyy : Function.update (Function.update w 0 y) ⟨t, ht2⟩ y =
      fun j => eTuple u n t (j - fNat (2 * n + 1) 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, vTuple, eTuple, fin_sub_val,
      fNat_val_of_lt (by omega : 1 < 2 * n + 2), Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  change φ w = _
  rw [hs0, hsx, hsy, hxx, hxy, hyx, hyy, cyclic_shift_sub hcyc 1, cyclic_shift_sub hcyc 1]; ring

private lemma phi_v_even {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) {φ : Cochain k A (2 * n + 1)} (hcyc : cyclicOp φ = φ) (u : Aˣ)
    (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < 2 * n + 2) (hev : t % 2 = 0) :
    φ (wrapArgs (fun j => vTuple u n (j - ⟨t, by omega⟩))) =
      - φ (eTuple u n t) - φ (eTuple u n (t + 1)) + φ (dTuple u n (t - 1)) + φ (dTuple u n t) := by
  let x : A := ((u⁻¹ : Aˣ) : A) - 1; let y : A := (u : A) - 1
  let w := wrapArgs (fun j => vTuple u n (j - ⟨t, by omega⟩))
  have hw0 : w 0 = -(x + y) := by
    have hL : (Fin.last (2 * n + 2) - (⟨t, by omega⟩ : Fin (2 * n + 3))).val = 2 * n + 2 - t := by
      rw [fin_sub_val]; simp; omega
    have h0 : ((0 : Fin (2 * n + 3)) - ⟨t, by omega⟩).val = 2 * n + 3 - t := by
      rw [fin_sub_val]; simp; omega
    simp only [w, wrapArgs, vTuple, hL, h0, Fin.val_zero, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact xy_mul u
  have hwt (z : A) : Function.update w 0 z ⟨t, ht2⟩ = x + y := by
    have hne : (⟨t, ht2⟩ : Fin (2 * n + 2)) ≠ 0 := by intro h; simp [Fin.ext_iff] at h; omega
    simp only [Function.update_apply, hne, ↓reduceIte, w, wrapArgs, vTuple, fin_sub_val, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hs0 := map_neg_add_at φ w 0 x y hw0
  have hsx := map_add_at φ (Function.update w 0 x) ⟨t, ht2⟩ x y (hwt x)
  have hsy := map_add_at φ (Function.update w 0 y) ⟨t, ht2⟩ x y (hwt y)
  have hxx : Function.update (Function.update w 0 x) ⟨t, ht2⟩ x =
      fun j => dTuple u n (t - 1) (j - fNat (2 * n + 1) 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, vTuple, dTuple, fin_sub_val,
      fNat_val_of_lt (by omega : 1 < 2 * n + 2), Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hxy : Function.update (Function.update w 0 x) ⟨t, ht2⟩ y =
      fun j => dTuple u n t (j - fNat (2 * n + 1) 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, vTuple, dTuple, fin_sub_val,
      fNat_val_of_lt (by omega : 1 < 2 * n + 2), Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hyx : Function.update (Function.update w 0 y) ⟨t, ht2⟩ x = eTuple u n t := by
    ext j; simp only [Function.update_apply, w, wrapArgs, vTuple, eTuple, fin_sub_val,
      Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hyy : Function.update (Function.update w 0 y) ⟨t, ht2⟩ y = eTuple u n (t + 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, vTuple, eTuple, fin_sub_val,
      Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  change φ w = _
  rw [hs0, hsx, hsy, hxx, hxy, hyx, hyy, cyclic_shift_sub hcyc 1, cyclic_shift_sub hcyc 1]; ring

private lemma phi_u_last {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) (φ : Cochain k A (2 * n + 1)) (u : Aˣ) :
    φ (wrapArgs (fun j => uTuple u n (j - Fin.last (2 * n + 2)))) =
      φ (wrapArgs (fun j => vTuple u n (j - 0))) := by
  congr 1; ext j
  have hL : (Fin.last (2 * n + 2) - Fin.last (2 * n + 2) : Fin (2 * n + 3)).val = 0 := by simp
  have h0 : ((0 : Fin (2 * n + 3)) - Fin.last (2 * n + 2)).val = 1 := by
    rw [fin_sub_val]; simp
  by_cases hj0 : j.val = 0
  · simp only [wrapArgs, sub_zero, uTuple, vTuple, hj0, ↓reduceIte, hL, h0, Fin.val_last, Fin.val_zero]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_mul, mul_add, xy_mul u, yx_mul u]
  · simp only [wrapArgs, sub_zero, uTuple, vTuple, hj0, ↓reduceIte, fin_sub_val,
      Fin.val_last, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega

private lemma phi_v_last {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) (φ : Cochain k A (2 * n + 1)) (u : Aˣ) :
    φ (wrapArgs (fun j => vTuple u n (j - Fin.last (2 * n + 2)))) =
      φ (wrapArgs (fun j => uTuple u n (j - 0))) := by
  congr 1; ext j
  have hL : (Fin.last (2 * n + 2) - Fin.last (2 * n + 2) : Fin (2 * n + 3)).val = 0 := by simp
  have h0 : ((0 : Fin (2 * n + 3)) - Fin.last (2 * n + 2)).val = 1 := by
    rw [fin_sub_val]; simp
  by_cases hj0 : j.val = 0
  · simp only [wrapArgs, sub_zero, uTuple, vTuple, hj0, ↓reduceIte, hL, h0, Fin.val_last, Fin.val_zero]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_mul, mul_add, xy_mul u, yx_mul u]
  · simp only [wrapArgs, sub_zero, uTuple, vTuple, hj0, ↓reduceIte, fin_sub_val,
      Fin.val_last, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega

private lemma phi_u_zero {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) {φ : Cochain k A (2 * n + 1)} (hφ : IsCyclicCocycle φ) (u : Aˣ) :
    φ (wrapArgs (fun j => uTuple u n (j - 0))) =
      (3 : k) * φ (altTuple u n) - φ (dTuple u n 1) := by
  let x : A := ((u⁻¹ : Aˣ) : A) - 1; let y : A := (u : A) - 1
  let w := wrapArgs (fun j => uTuple u n (j - 0))
  have h0 : w 0 = -(x + y) + y * y := by
    simp only [w, wrapArgs, sub_zero, uTuple, Fin.val_zero, Fin.val_last, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega), mul_add, yx_mul u]
  have hs1 := map_add_at φ w 0 (-(x + y)) (y * y) h0
  have hs2 := map_neg_add_at φ (Function.update w 0 (-(x + y))) 0 x y (by simp)
  have hx : Function.update (Function.update w 0 (-(x + y))) 0 x = dTuple u n 1 := by
    ext j; simp only [Function.update_apply, w, wrapArgs, sub_zero, uTuple, dTuple,
      Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hy : Function.update (Function.update w 0 (-(x + y))) 0 y =
      fun j => altTuple u n (j - fNat (2 * n + 1) 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, sub_zero, uTuple, altTuple,
      fin_sub_val, fNat_val_of_lt (by omega : 1 < 2 * n + 2), Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  have hy2 : Function.update w 0 (y * y) = fun j => altTail u n (j - fNat (2 * n + 1) 1) := by
    ext j; simp only [Function.update_apply, w, wrapArgs, sub_zero, uTuple, altTail, altTuple,
      fin_sub_val, fNat_val_of_lt (by omega : 1 < 2 * n + 2), Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
    split_ifs <;> try rfl
    all_goals omega
  change φ w = _
  rw [hs1, hs2, hx, hy, hy2, cyclic_shift_sub hφ.2 1, cyclic_shift_sub hφ.2 1, phi_altTail n hφ u]; ring

private lemma periodicityS_altTuple {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (n : ℕ) (φ : Cochain k A (2 * n + 1)) (hφ : IsCyclicCocycle φ) (u : Aˣ) :
    periodicityS φ (altTuple u (n + 1)) = ((2 * (2 * n + 3) : ℕ) : k) * φ (altTuple u n) := by
  let d (r : ℕ) : k := φ (dTuple u n r)
  let e (r : ℕ) : k := φ (eTuple u n r)
  have hd_last : d (2 * n + 2) = φ (altTuple u n) := by
    change φ (dTuple u n (2 * n + 2)) = _; congr 1; ext j; dsimp [dTuple, altTuple]
    split_ifs <;> try rfl
    all_goals omega
  have he_zero : e 0 = φ (altTuple u n) := by
    change φ (eTuple u n 0) = _; congr 1; ext j; dsimp [eTuple, altTuple]
    split_ifs <;> try rfl
    all_goals omega
  have hd_zero : d 0 = - φ (altTuple u n) := by
    have heq : dTuple u n 0 = fun j => altTuple u n (j - fNat (2 * n + 1) 1) := by
      ext j; simp only [dTuple, altTuple, fin_sub_val, fNat_val_of_lt (by omega : 1 < 2 * n + 2)]
      split_ifs <;> try rfl
      all_goals omega
    change φ (dTuple u n 0) = _; rw [heq, cyclic_shift_sub hφ.2 1]; ring
  have he_last : e (2 * n + 2) = - φ (altTuple u n) := by
    have heq : eTuple u n (2 * n + 2) = fun j => altTuple u n (j - fNat (2 * n + 1) 1) := by
      ext j; simp only [eTuple, altTuple, fin_sub_val, fNat_val_of_lt (by omega : 1 < 2 * n + 2)]
      split_ifs <;> try rfl
      all_goals omega
    change φ (eTuple u n (2 * n + 2)) = _; rw [heq, cyclic_shift_sub hφ.2 1]; ring
  have hd_refl : d (2 * n + 1) = - d 1 := by
    have heq : dTuple u n (2 * n + 1) = fun j => dTuple u n 1 (j + fNat (2 * n + 1) 1) := by
      ext j; simp only [dTuple, fin_add_val, fNat_val_of_lt (by omega : 1 < 2 * n + 2)]
      split_ifs <;> try rfl
      all_goals omega
    change φ (dTuple u n (2 * n + 1)) = _; rw [heq, cyclic_shift_add hφ.2 1]; simp [d]
  have he_refl : e (2 * n + 1) = - e 1 := by
    have heq : eTuple u n (2 * n + 1) = fun j => eTuple u n 1 (j + fNat (2 * n + 1) 1) := by
      ext j; simp only [eTuple, fin_add_val, fNat_val_of_lt (by omega : 1 < 2 * n + 2)]
      split_ifs <;> try rfl
      all_goals omega
    change φ (eTuple u n (2 * n + 1)) = _; rw [heq, cyclic_shift_add hφ.2 1]; simp [e]
  let term (t : Fin (2 * n + 3)) : k :=
    -(A_fn (n + 1) t : k) * φ (wrapArgs (fun j => uTuple u n (j - t))) +
      (A_fn (n + 1) (t - 1) : k) * φ (wrapArgs (fun j => vTuple u n (j - t)))
  let termN (i : ℕ) : k := if h : i < 2 * n + 3 then term ⟨i, h⟩ else 0
  have hsplit : ∑ t : Fin (2 * n + 3), term t =
      term 0 + term (Fin.last (2 * n + 2)) +
      (∑ j ∈ range n, (termN (2 * j + 1) + termN (2 * j + 2))) + termN (2 * n + 1) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero]
    have hmid : ∑ i : Fin (2 * n + 1), term i.succ.castSucc =
        (∑ j ∈ range n, (termN (2 * j + 1) + termN (2 * j + 2))) + termN (2 * n + 1) := by
      have hcongr : ∑ i : Fin (2 * n + 1), term i.succ.castSucc =
          ∑ i ∈ range (2 * n + 1), termN (i + 1) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : i.val + 1 < 2 * n + 3 := by omega
        simp only [termN, dif_pos hi]; rfl
      rw [hcongr, sum_range_two_mul_add_one, sum_range_succ (fun r => termN (2 * r + 1)),
        Finset.sum_add_distrib]
      have heq2 : ∑ r ∈ range n, termN (2 * r + 1 + 1) = ∑ r ∈ range n, termN (2 * r + 2) := rfl
      rw [heq2]; ring
    rw [hmid]; ring
  let A0 : k := (A_fn (n + 1) 0 : k)
  let F (j : ℕ) : k :=
    (A0 + ((n + 1 : ℕ) : k) + 1 + (j : k)) * d (2 * j) + (A0 + (j : k)) * d (2 * j + 1)
    - (A0 + (j : k)) * e (2 * j) - (A0 + ((n + 1 : ℕ) : k) + (j : k)) * e (2 * j + 1)
  have hodd_eval (j : ℕ) (hj : j < n + 1) :
      termN (2 * j + 1) =
        -(A0 + ((n + 1 : ℕ) : k) + 1 + (j : k)) * (d (2 * j) + d (2 * j + 1) - e (2 * j + 1) - e (2 * j + 2))
        + (A0 + (j : k)) * (e (2 * j) + e (2 * j + 1) - d (2 * j + 1) - d (2 * j + 2)) := by
    have hlt : 2 * j + 1 < 2 * n + 3 := by omega
    have hsub1 : (⟨2 * j + 1, hlt⟩ : Fin (2 * n + 3)) - 1 = ⟨2 * j, by omega⟩ := by
      ext; rw [fin_sub_val]; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 3)]
    simp only [termN, dif_pos hlt, term, hsub1, A_fn_odd (n + 1) j hj, A_fn_even (n + 1) j (by omega),
      phi_u_odd n hφ.2 u (2 * j + 1) (by omega) (by omega) (by omega),
      phi_v_odd n hφ.2 u (2 * j + 1) (by omega) (by omega) (by omega)]
    have hsub2 : 2 * j + 1 - 1 = 2 * j := by omega
    rw [hsub2]; push_cast; ring
  have heven_eval (j : ℕ) (hj : j < n) :
      termN (2 * j + 2) =
        -(A0 + (j : k) + 1) * (-d (2 * j + 2) - d (2 * j + 3) + e (2 * j + 1) + e (2 * j + 2))
        + (A0 + ((n + 1 : ℕ) : k) + 1 + (j : k)) * (-e (2 * j + 2) - e (2 * j + 3) + d (2 * j + 1) + d (2 * j + 2)) := by
    have hlt : 2 * j + 2 < 2 * n + 3 := by omega
    have hsub1 : (⟨2 * j + 2, hlt⟩ : Fin (2 * n + 3)) - 1 = ⟨2 * j + 1, by omega⟩ := by
      ext; rw [fin_sub_val]; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 3)]
    have hevA : A_fn (n + 1) ⟨2 * j + 2, hlt⟩ = A_fn (n + 1) 0 + (j + 1) := by
      simpa [mul_add] using A_fn_even (n + 1) (j + 1) (by omega)
    simp only [termN, dif_pos hlt, term, hsub1, hevA, A_fn_odd (n + 1) j (by omega),
      phi_u_even n hφ.2 u (2 * j + 2) (by omega) (by omega) (by omega),
      phi_v_even n hφ.2 u (2 * j + 2) (by omega) (by omega) (by omega)]
    have hsub2 : 2 * j + 2 - 1 = 2 * j + 1 := by omega
    rw [hsub2]; push_cast; ring
  have htel : ∑ j ∈ range n, (termN (2 * j + 1) + termN (2 * j + 2)) = F n - F 0 := by
    have hstep : ∀ j ∈ range n, termN (2 * j + 1) + termN (2 * j + 2) = F (j + 1) - F j := by
      intro j hj; rw [mem_range] at hj
      rw [hodd_eval j (by omega), heven_eval j hj]
      simp only [F, show 2 * (j + 1) = 2 * j + 2 by ring]
      push_cast; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub]
  have hterm0 : term 0 + term (Fin.last (2 * n + 2)) =
      (2 * ((n + 1 : ℕ) : k)) * ((3 : k) * φ (altTuple u n) - d 1) := by
    have h0sub : (0 : Fin (2 * n + 3)) - 1 = Fin.last (2 * n + 2) := by
      ext; rw [fin_sub_val]; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 3)]
    have hlsub : Fin.last (2 * n + 2) - 1 = ⟨2 * n + 1, by omega⟩ := by
      ext; rw [fin_sub_val]; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 3)]
    simp only [term, h0sub, hlsub, phi_u_last, phi_v_last, phi_u_zero n hφ u,
      A_fn_odd (n + 1) n (by omega)]
    push_cast; ring
  rw [periodicityS_eq_sum_uv n φ hφ u]
  change ∑ t : Fin (2 * n + 3), term t = _
  rw [hsplit, htel, hterm0, hodd_eval n (by omega)]
  simp only [F, mul_zero, zero_add, hd_zero, he_zero, hd_last, he_last, hd_refl, he_refl]
  push_cast; ring

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_293654.main := by
  intro k A _ _ _ _ n φ hφ u
  have hS := periodicityS_altTuple n φ hφ u
  simp only [oddPairing, hS]
  have hprod_ne : ∏ j ∈ range (n + 1), ((j : k) + 1 / 2) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j _
    rw [show (j : k) + 1 / 2 = ((2 * j + 1 : ℕ) : k) / 2 by push_cast; ring]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  have h2n3_ne : ((2 * n + 3 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlast_eq : ((n + 1 : ℕ) : k) + 1 / 2 = ((2 * n + 3 : ℕ) : k) / 2 := by push_cast; ring
  rw [prod_range_succ _ (n + 1), hlast_eq,
    show -(2 * ((↑(n + 1) : ℤ) + 1) + 1 : ℤ) = -(2 * ((n : ℤ) + 1) + 1 : ℤ) + (-2 : ℤ) by push_cast; ring,
    zpow_add₀ two_ne_zero, show (2 : k) ^ (-2 : ℤ) = 1 / 4 by norm_num]
  have h2pow : (2 : k) ^ (-(2 * ((n : ℤ) + 1) + 1 : ℤ)) ≠ 0 := zpow_ne_zero _ two_ne_zero
  field_simp [hprod_ne, h2n3_ne, h2pow]
  push_cast; ring
