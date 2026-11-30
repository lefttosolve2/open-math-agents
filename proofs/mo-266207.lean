import OMAStatements.S_mo_266207

open Polynomial Matrix
open scoped BigOperators

namespace MO266207Disproof

private def rowMask (i : Fin 19) : ℕ :=
  match i.val with
  | 0 => 40170 | 1 => 470368 | 2 => 199259 | 3 => 443954 | 4 => 379267
  | 5 => 415956 | 6 => 28568 | 7 => 218382 | 8 => 190509 | 9 => 143795
  | 10 => 105268 | 11 => 504456 | 12 => 303454 | 13 => 328893 | 14 => 278023
  | 15 => 90854 | 16 => 283497 | 17 => 128081 | 18 => 165829 | _ => 0

private def adj (i j : Fin 19) : Bool := Nat.testBit (rowMask i) j.val

private lemma adj_diag : ∀ i : Fin 19, adj i i = false := by decide
private lemma adj_asym : ∀ i j : Fin 19, i ≠ j → adj i j = !(adj j i) := by decide
private lemma adj_row_count : ∀ i : Fin 19, (List.finRange 19).countP (fun k => adj i k) = 9 := by decide
private lemma adj_col_count : ∀ i : Fin 19, (List.finRange 19).countP (fun k => adj k i) = 9 := by decide
private lemma adj_common_out :
    ∀ i j : Fin 19, i ≠ j → (List.finRange 19).countP (fun k => adj i k && adj j k) = 4 := by decide
private lemma adj_common_in :
    ∀ i j : Fin 19, i ≠ j → (List.finRange 19).countP (fun k => adj k i && adj k j) = 4 := by decide
private lemma adj_cross_count :
    ∀ i j : Fin 19, i ≠ j →
      (List.finRange 19).countP (fun k => adj i k && adj k j) +
      (List.finRange 19).countP (fun k => adj k i && adj j k) = 9 := by decide
private lemma adj_bad_zero :
    adj 0 1 = true ∧ adj 0 11 = true ∧ adj 1 11 = true ∧
      ∀ z : Fin 19, adj 0 z = true → adj 1 z = true → adj 11 z = false := by decide
private lemma adj_no_bad_one :
    ∀ u w : Fin 19, adj 1 u = true → adj 1 w = true → adj u w = true →
      ∃ z : Fin 19, adj 1 z = true ∧ adj u z = true ∧ adj w z = true := by decide

private lemma list_sum_map_ite {R : Type*} [Semiring R] {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.map (fun x => if p x then (1 : R) else 0)).sum = (l.countP p : R)
  | [] => by simp
  | a :: t => by cases h : p a <;> simp [h, list_sum_map_ite p t, add_comm]

private lemma sum_ite_one_zero {R : Type*} [Semiring R] {n : ℕ} (p : Fin n → Bool) :
    (∑ k : Fin n, if p k then (1 : R) else 0) = ((List.finRange n).countP p : R) := by
  rw [Fin.sum_univ_def, list_sum_map_ite]

private noncomputable def A : Matrix (Fin 19) (Fin 19) ℤ[X] :=
  Matrix.of fun i j => if adj i j then 1 else 0

private noncomputable def M : Matrix (Fin 19) (Fin 19) ℤ[X] := (X : ℤ[X]) • A + Aᵀ

private lemma M_apply (i j : Fin 19) :
    M i j = X * (if adj i j then 1 else 0) + (if adj j i then 1 else 0) := by simp [M, A]

private lemma M_isA : OMA.S_mo_266207.IsA 19 M := by
  intro i j; constructor
  · intro hij; subst hij; simp [M_apply, adj_diag]
  · intro hij; have ha := adj_asym i j hij; cases hji : adj j i <;> simp [M_apply, ha, hji]

private lemma M_eq_X_iff (i j : Fin 19) : M i j = X ↔ adj i j = true := by
  by_cases hij : i = j
  · subst hij; simp [M_apply, adj_diag, Polynomial.X_ne_zero.symm]
  · have ha := adj_asym i j hij
    have h1X : (1 : ℤ[X]) ≠ X := fun h => by
      have := congr_arg (Polynomial.eval 0) h; simp at this
    cases hji : adj j i <;> simp [M_apply, ha, hji, h1X]

private lemma ite_mul_ite {R : Type*} [Semiring R] (b c : Bool) :
    (if b then (1 : R) else 0) * (if c then (1 : R) else 0) = if b && c then 1 else 0 := by
  cases b <;> cases c <;> simp

private lemma M_mul_transpose :
    M * Mᵀ = (5 * (X : ℤ[X]) ^ 2 - 9 * X + 5) • (1 : Matrix (Fin 19) (Fin 19) ℤ[X]) +
      (4 * (X : ℤ[X]) ^ 2 + 9 * X + 4) • Matrix.of (fun _ _ => 1) := by
  apply Matrix.ext; intro i j
  have hmul : (M * Mᵀ) i j =
      X ^ 2 * (∑ k : Fin 19, if adj i k && adj j k then (1 : ℤ[X]) else 0) +
      X * ((∑ k : Fin 19, if adj i k && adj k j then (1 : ℤ[X]) else 0) +
           (∑ k : Fin 19, if adj k i && adj j k then (1 : ℤ[X]) else 0)) +
      (∑ k : Fin 19, if adj k i && adj k j then (1 : ℤ[X]) else 0) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← ite_mul_ite]; ring
  rw [hmul, sum_ite_one_zero, sum_ite_one_zero, sum_ite_one_zero, sum_ite_one_zero]
  by_cases hij : i = j
  · subst hij
    have h1 : (List.finRange 19).countP (fun k => adj i k && adj i k) = 9 := by
      simpa [Bool.and_self] using adj_row_count i
    have h2 : (List.finRange 19).countP (fun k => adj k i && adj k i) = 9 := by
      simpa [Bool.and_self] using adj_col_count i
    have h3 : ∀ k : Fin 19, (adj i k && adj k i) = false := fun k => by
      by_cases hik : i = k
      · subst hik; simp [adj_diag]
      · simp [adj_asym i k hik]
    have h4 : (List.finRange 19).countP (fun k => adj i k && adj k i) = 0 := by simp [h3]
    have h5 : (List.finRange 19).countP (fun k => adj k i && adj i k) = 0 := by
      have : ∀ k : Fin 19, (adj k i && adj i k) = false := fun k => by
        rw [Bool.and_comm]; exact h3 k
      simp [this]
    rw [h1, h2, h4, h5]; simp; ring
  · have h3' : ((List.finRange 19).countP (fun k => adj i k && adj k j) : ℤ[X]) +
        ((List.finRange 19).countP (fun k => adj k i && adj j k) : ℤ[X]) = 9 := by
      exact_mod_cast adj_cross_count i j hij
    rw [adj_common_out i j hij, adj_common_in i j hij, h3']; simp [hij]; ring

private lemma det_add_const {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) (a b : R) :
    (a • (1 : Matrix (Fin n) (Fin n) R) + b • Matrix.of (fun _ _ => 1)).det =
      (a + (n : R) * b) * a ^ (n - 1) := by
  let z0 : Fin n := ⟨0, hn⟩
  let E : Matrix (Fin n) (Fin n) R := a • 1 + b • Matrix.of (fun _ _ => 1)
  let L : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j => if i = j then 1 else if j = z0 then -1 else 0
  let U : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun j k => if j = k then 1 else if k = z0 then 1 else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := fun i j hij => by
    have hlt : i < j := hij
    have hj0 : j ≠ z0 := fun h => by subst h; exact Nat.not_lt_zero _ hlt
    simp [L, ne_of_lt hlt, hj0]
  have hU_tri : U.BlockTriangular OrderDual.toDual := fun i j hij => by
    have hlt : i < j := hij
    have hj0 : j ≠ z0 := fun h => by subst h; exact Nat.not_lt_zero _ hlt
    simp [U, ne_of_lt hlt, hj0]
  have hL_det : L.det = 1 := by rw [Matrix.det_of_isLowerTriangular L hL_tri]; simp [L]
  have hU_det : U.det = 1 := by rw [Matrix.det_of_isLowerTriangular U hU_tri]; simp [U]
  have hLE : ∀ i k : Fin n,
      (L * E) i k = if i = z0 then (if z0 = k then a else 0) + b
                    else (if i = k then a else 0) - (if z0 = k then a else 0) := by
    intro i k; rw [Matrix.mul_apply]
    by_cases hi : i = z0
    · subst hi; rw [Finset.sum_eq_single z0]
      · simp [L, E, Matrix.one_apply]
      · intro j _ hj; simp [L, hj.symm, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum : ∑ j : Fin n, L i j * E j k = L i i * E i k + L i z0 * E z0 k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1
        rw [Finset.sum_eq_single z0]
        · intro j hj hj0; simp [L, Ne.symm (Finset.mem_erase.mp hj).1, hj0]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ z0⟩) h
      rw [hsum]; simp [L, E, hi, Matrix.one_apply, sub_eq_add_neg]
  have hLEU : ∀ i k : Fin n,
      (L * E * U) i k =
        if k = z0 then (if i = z0 then a + (n : R) * b else 0)
        else if i = z0 then b else if i = k then a else 0 := by
    intro i k; rw [Matrix.mul_apply]
    by_cases hk : k = z0
    · subst hk
      have hUcol : ∀ j : Fin n, U j z0 = 1 := fun j => by by_cases hj : j = z0 <;> simp [U, hj]
      simp_rw [hUcol, mul_one, hLE]
      by_cases hi : i = z0
      · subst hi; simp [Finset.sum_add_distrib, Finset.sum_ite_eq]
      · simp [hi, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    · rw [Finset.sum_eq_single k]
      · simp [U, hk, Ne.symm hk, hLE]
      · intro j _ hjk; simp [U, hjk, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hT_tri : (L * E * U).BlockTriangular id := fun i k hik => by
    have hlt : k < i := hik
    have hi0 : i ≠ z0 := fun h => by subst h; exact Nat.not_lt_zero _ hlt
    rw [hLEU]; by_cases hk : k = z0 <;> simp [hk, hi0, ne_of_gt hlt]
  have hdet_eq : E.det = (L * E * U).det := by
    rw [Matrix.det_mul, Matrix.det_mul, hL_det, hU_det, one_mul, mul_one]
  rw [hdet_eq, Matrix.det_of_isUpperTriangular hT_tri,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ z0)]
  have hz0 : (L * E * U) z0 z0 = a + (n : R) * b := by simp [hLEU]
  have hrest : ∀ i ∈ Finset.univ.erase z0, (L * E * U) i i = a := fun i hi => by
    simp [hLEU, (Finset.mem_erase.mp hi).1]
  rw [hz0, Finset.prod_congr rfl hrest, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]

private lemma D5_eq :
    OMA.S_mo_266207.D 5 = (9 * (X + 1)) * (5 * X ^ 2 - 9 * X + 5) ^ 9 := by
  unfold OMA.S_mo_266207.D
  rw [show (2 * 5 - 1 : ℕ) = 9 from rfl]; simp only [Nat.cast_ofNat, map_ofNat]

private lemma det_sq_eq_of_mul_transpose {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (N : Matrix (Fin n) (Fin n) R) (a b : R)
    (h : N * Nᵀ = a • 1 + b • Matrix.of (fun _ _ => 1)) :
    N.det ^ 2 = (a + (n : R) * b) * a ^ (n - 1) := by
  have h1 : N.det ^ 2 = (N * Nᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [h1, h, det_add_const hn]

private lemma M_det_sq : M.det ^ 2 = OMA.S_mo_266207.D 5 ^ 2 := by
  rw [det_sq_eq_of_mul_transpose (by omega) M _ _ M_mul_transpose, D5_eq]
  have hlin : (5 * (X : ℤ[X]) ^ 2 - 9 * X + 5) +
      ((19 : ℕ) : ℤ[X]) * (4 * (X : ℤ[X]) ^ 2 + 9 * X + 4) = (9 * (X + 1)) ^ 2 := by
    simp only [Nat.cast_ofNat]; ring
  rw [hlin, show (19 - 1 : ℕ) = 9 * 2 by rfl, pow_mul, ← mul_pow]

private lemma M_det_eval_one : (M.det).eval 1 = 18 := by
  let ev : ℤ[X] →+* ℤ := Polynomial.evalRingHom 1
  have hevM : ev.mapMatrix M =
      (-1 : ℤ) • (1 : Matrix (Fin 19) (Fin 19) ℤ) + (1 : ℤ) • Matrix.of (fun _ _ => 1) := by
    apply Matrix.ext; intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one, ev, Polynomial.coe_evalRingHom]
    rcases M_isA i j with ⟨hdiag, hoff⟩
    by_cases hij : i = j
    · subst hij; rw [hdiag rfl]; simp
    · rcases hoff hij with ⟨h1, _⟩ | ⟨hX, _⟩
      · simp [h1, Matrix.one_apply_ne hij]
      · simp [hX, Matrix.one_apply_ne hij]
  have hmap := RingHom.map_det ev M
  simp only [ev, Polynomial.coe_evalRingHom] at hmap
  rw [hmap, hevM, det_add_const (by omega)]; norm_num

private lemma M_det_eq : M.det = OMA.S_mo_266207.D 5 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp M_det_sq with h | h
  · exact h
  · exfalso
    have hD1 : (OMA.S_mo_266207.D 5).eval 1 = 18 := by rw [D5_eq]; simp
    have hneg : (M.det).eval 1 = -18 := by rw [h, Polynomial.eval_neg, hD1]
    have hpos := M_det_eval_one
    omega

private def HasBadEdge (N : Matrix (Fin 19) (Fin 19) ℤ[X]) (v : Fin 19) : Prop :=
  ∃ u w : Fin 19, N v u = X ∧ N v w = X ∧ N u w = X ∧
    ∀ z : Fin 19, N v z = X → N u z = X → N w z ≠ X

private lemma hasBadEdge_zero : HasBadEdge M 0 := by
  rcases adj_bad_zero with ⟨h01, h011, h111, hall⟩
  refine ⟨1, 11, (M_eq_X_iff 0 1).mpr h01, (M_eq_X_iff 0 11).mpr h011,
    (M_eq_X_iff 1 11).mpr h111, fun z h0z h1z h11z => ?_⟩
  have h1 := hall z ((M_eq_X_iff 0 z).mp h0z) ((M_eq_X_iff 1 z).mp h1z)
  have h2 := (M_eq_X_iff 11 z).mp h11z
  rw [h1] at h2; exact Bool.false_ne_true h2

private lemma not_hasBadEdge_one : ¬ HasBadEdge M 1 := by
  rintro ⟨u, w, h1u, h1w, huw, hno⟩
  obtain ⟨z, h1z, huz, hwz⟩ := adj_no_bad_one u w
    ((M_eq_X_iff 1 u).mp h1u) ((M_eq_X_iff 1 w).mp h1w) ((M_eq_X_iff u w).mp huw)
  exact hno z ((M_eq_X_iff 1 z).mpr h1z) ((M_eq_X_iff u z).mpr huz) ((M_eq_X_iff w z).mpr hwz)

private lemma hasBadEdge_trans {c : Fin 19 → ℤ[X]} {σ : Equiv.Perm (Fin 19)}
    (hsub : M.submatrix σ σ = OMA.S_mo_266207.circ 19 c)
    (v₁ v₂ : Fin 19) (hv : HasBadEdge M v₁) : HasBadEdge M v₂ := by
  let d : Fin 19 := σ.symm v₂ - σ.symm v₁
  let φ : Fin 19 → Fin 19 := fun x => σ (σ.symm x + d)
  let ψ : Fin 19 → Fin 19 := fun x => σ (σ.symm x - d)
  have hφψ : ∀ x : Fin 19, φ (ψ x) = x := fun x => by simp [φ, ψ]
  have hφv : φ v₁ = v₂ := by simp [φ, d]
  have hpres : ∀ x y : Fin 19, M (φ x) (φ y) = M x y := fun x y => by
    have h1 := congr_fun (congr_fun hsub (σ.symm x + d)) (σ.symm y + d)
    have h2 := congr_fun (congr_fun hsub (σ.symm x)) (σ.symm y)
    simp only [Matrix.submatrix_apply, OMA.S_mo_266207.circ, Matrix.of_apply,
      Equiv.apply_symm_apply, add_sub_add_right_eq_sub] at h1 h2
    simpa [φ] using h1.trans h2.symm
  rcases hv with ⟨u, w, hvu, hvw, huw, hno⟩
  refine ⟨φ u, φ w, by rw [← hφv, hpres]; exact hvu, by rw [← hφv, hpres]; exact hvw,
    by rw [hpres]; exact huw, fun z h2z huz hwz => hno (ψ z)
      (by rw [← hpres, hφv, hφψ]; exact h2z) (by rw [← hpres, hφψ]; exact huz)
      (by rw [← hpres, hφψ]; exact hwz)⟩

end MO266207Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266207.main) := by
  intro hmain
  obtain ⟨_, c, hcA, _, hcUniq⟩ := hmain 5 (by omega) (by decide)
  obtain ⟨σ, τ, hsub⟩ :=
    (hcUniq MO266207Disproof.M MO266207Disproof.M_isA MO266207Disproof.M_det_eq c hcA).mpr
      (Or.inl rfl)
  have hστ : τ = σ := by
    apply Equiv.ext; intro i
    have hdiag : MO266207Disproof.M (σ i) (τ i) = 0 := by
      have h1 := congr_fun (congr_fun hsub i) i
      simp only [Matrix.submatrix_apply] at h1
      rw [h1]; exact (hcA i i).1 rfl
    by_contra hne
    rcases (MO266207Disproof.M_isA (σ i) (τ i)).2 (Ne.symm hne) with ⟨h1, _⟩ | ⟨hX, _⟩
    · rw [hdiag] at h1; exact zero_ne_one h1
    · rw [hdiag] at hX; exact Polynomial.X_ne_zero hX.symm
  subst hστ
  exact MO266207Disproof.not_hasBadEdge_one
    (MO266207Disproof.hasBadEdge_trans hsub 0 1 MO266207Disproof.hasBadEdge_zero)
