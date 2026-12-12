import OMAStatements.S_mo_389682
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix Finset OMA.S_mo_389682
namespace GramGap
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma rotate_sq (U : ι → ι → ℝ)
    (hc : ∀ k l, ∑ i, U i k * U i l = if k=l then 1 else 0) (v : ι → ℝ) :
    (∑ i, (∑ k, U i k * v k)^2) = ∑ k, v k ^ 2 := by
  calc
    _ = ∑ i, ∑ k, ∑ l, U i k * U i l * (v k * v l) := by
      simp only [pow_two, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ =>
        sum_congr rfl fun l _ => by ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      simp [← sum_mul, hc, ite_mul, pow_two]

-- Expand the shifted matrix in the actual Mathlib eigenbasis.
lemma diagonalize (H : Matrix ι ι ℝ) (h : H.IsHermitian) (a : ℝ) :
    ∃ U : ι → ι → ℝ,
    (∀ k l, ∑ i, U i k * U i l = if k=l then 1 else 0) ∧
    (∀ i j, ∑ k, U i k * U j k = if i=j then 1 else 0) ∧
    (∀ i j, H i j - (if i=j then a else 0) =
      ∑ k, U j k * (U i k * (h.eigenvalues k - a))) := by
  let U := h.eigenvectorUnitary
  have hr (i j : ι) : ∑ k, U.val i k * U.val j k = if i=j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, star_eq_conjTranspose] using
      congrArg (fun M : Matrix ι ι ℝ => M i j) U.property.2
  refine ⟨fun i j => U.val i j, ?_, hr, ?_⟩
  · intro k l
    simpa [Matrix.mul_apply, Matrix.one_apply, star_eq_conjTranspose] using
      congrArg (fun M : Matrix ι ι ℝ => M k l) U.property.1
  · intro i j
    have e : H i j = ∑ k, U.val i k * h.eigenvalues k * U.val j k := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
        star_eq_conjTranspose] using congrArg (fun M : Matrix ι ι ℝ => M i j) h.spectral_theorem
    have f : (if i=j then a else 0) = ∑ k, U.val i k * U.val j k * a := by
      simp [← sum_mul, hr, ite_mul]
    rw [e,f,← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring

-- The sum of all entries is bounded by the largest eigenvalue times the
-- dimension. This handles the cross term with the rank-one mean.
lemma perturb (U : ι → ι → ℝ)
    (hc : ∀ k l, ∑ i, U i k * U i l = if k=l then 1 else 0)
    (hr : ∀ i j, ∑ k, U i k * U j k = if i=j then 1 else 0)
    (d : ι → ℝ) (s t : ι) (hne : s ≠ t) (hs : ∀ i, d i ≤ d s)
    (b : ℝ) (hb : 0 ≤ b) :
    (d s - d t - Fintype.card ι * b)^2 ≤
      2 * ∑ i, ∑ j, ((∑ k, U j k * (U i k * d k)) - b)^2 := by
  let G (i j : ι) := ∑ k, U j k * (U i k * d k)
  have sq : ∑ i, ∑ j, (G i j)^2 = ∑ k, d k ^ 2 := by
    simp only [G, rotate_sq U hc]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    simp only [mul_pow, ← sum_mul]
    simp [pow_two, hc]
  have total : ∑ i, ∑ j, G i j ≤ Fintype.card ι * d s := by
    have e : ∑ k, (∑ i, U i k)^2 = (Fintype.card ι : ℝ) := by
      simpa using rotate_sq (fun i k => U k i) hr (fun _ => 1)
    calc
      _ = ∑ k, (∑ i, U i k)^2 * d k := by
        exact (show (∑ i, ∑ j, ∑ k, U j k * (U i k * d k)) = _ from by
          simp_rw [show ∀ i j k, U j k * (U i k * d k) = U i k * U j k * d k from
            fun i j k => by ring]
          simp_rw [show ∀ i, (∑ j, ∑ k, U i k * U j k * d k) =
              ∑ k, ∑ j, U i k * U j k * d k from fun _ => sum_comm]
          rw [sum_comm]
          simp [← sum_mul, ← mul_sum, pow_two])
      _ ≤ ∑ k, (∑ i, U i k)^2 * d s := sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hs k) (sq_nonneg _)
      _ = _ := by rw [← sum_mul, e]
  have pair : d s ^ 2 + d t ^ 2 ≤ ∑ k, d k ^ 2 := by
    simpa [hne] using sum_le_sum_of_subset_of_nonneg
      (subset_univ ({s,t} : Finset ι)) (f := fun k => d k ^ 2) (fun k _ _ => sq_nonneg _)
  have ex : (∑ i, ∑ j, (G i j - b)^2) = (∑ k, d k^2) -
      (∑ i, ∑ j, G i j)* (2*b) + (Fintype.card ι * b)^2 := by
    simp_rw [show ∀ i j, (G i j - b)^2 = (G i j)^2 - G i j * (2*b) + b^2 from
      fun i j => by ring]
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, sq, sum_const,
      card_univ, nsmul_eq_mul]
    ring
  change _ ≤ 2 * ∑ i, ∑ j, (G i j - b)^2
  rw [ex]
  nlinarith only [pair, mul_le_mul_of_nonneg_right total hb,
    sq_nonneg (d s + d t - Fintype.card ι * b)]

variable {m n : ℕ}

-- Select the top two eigenvalues by their sorted indices, including ties.
lemma bound_gap (A : Matrix (Fin (m+2)) (Fin n) ℝ) (p : ℝ) :
    (gap A - (m+2 : ℝ)*n*p^2)^2 ≤
      2 * ∑ i, ∑ j, ((∑ k, A i k * A j k) - n * (if i=j then p else p^2))^2 := by
  let h := Matrix.isHermitian_mul_conjTranspose_self A
  let a : ℝ := n * (p-p^2)
  let e : Fin (Fintype.card (Fin (m+2))) ≃ Fin (m+2) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let s : Fin (Fintype.card (Fin (m+2))) := ⟨0, by simp⟩
  let t : Fin (Fintype.card (Fin (m+2))) := ⟨1, by simp⟩
  have distinct : e s ≠ e t := e.injective.ne (by simp [s,t])
  obtain ⟨U, hc, hr, diag⟩ := diagonalize _ h a
  have hs (i : Fin (m+2)) : h.eigenvalues i - a ≤ h.eigenvalues (e s) - a := by
    apply sub_le_sub_right
    change h.eigenvalues₀ (e.symm i) ≤ h.eigenvalues₀ (e.symm (e s))
    rw [e.symm_apply_apply]
    exact h.eigenvalues₀_antitone (Nat.zero_le _)
  have b := perturb U hc hr (fun i => h.eigenvalues i - a) (e s) (e t)
    distinct hs ((n : ℝ)*p^2) (by positivity)
  have r (j) : h.eigenvalues (e j) = h.eigenvalues₀ j := by
    change h.eigenvalues₀ (e.symm (e j)) = _
    rw [e.symm_apply_apply]
  simp only [r, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, ← diag] at b
  have entry (i j : Fin (m+2)) : (A * Aᴴ) i j - (if i=j then a else 0) - n*p^2 =
      (∑ k, A i k * A j k) - n * (if i=j then p else p^2) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    dsimp [a]
    split <;> ring
  simp_rw [entry] at b
  change (h.eigenvalues₀ s - h.eigenvalues₀ t - (m+2 : ℝ)*n*p^2)^2 ≤ _
  rwa [sub_sub_sub_cancel_right, ← mul_assoc] at b

variable {Ω : Type} [Fintype Ω]

lemma variance (w : Ω → ℝ) (hw : ∑ ω, w ω = 1) (X : Ω → Fin n → ℝ) (q : ℝ)
    (h1 : ∀ k, ∑ ω, w ω * X ω k = q)
    (h2 : ∀ k l, ∑ ω, w ω * (X ω k * X ω l) = if k=l then q else q^2) :
    (∑ ω, w ω * ((∑ k, X ω k) - n*q)^2) = n*q*(1-q) := by
  have mean : ∑ ω, w ω * (∑ k, X ω k) = n*q := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp [h1]
  have second : ∑ ω, w ω * (∑ k, X ω k)^2 = n*(q-q^2+n*q^2) := by
    simp only [pow_two, sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    have aux (k : Fin n) : (∑ ω, ∑ l, w ω * (X ω k * X ω l)) = q-q^2+n*q^2 := by
      rw [sum_comm]
      simp_rw [h2, show ∀ l, (if k=l then q else q^2) =
        (if k=l then q-q^2 else 0) + q^2 from fun l => by split <;> ring]
      simp [sum_add_distrib]
    simp [aux, pow_two, mul_add]
  simp_rw [show ∀ ω, w ω * ((∑ k, X ω k) - n*q)^2 =
    w ω * (∑ k, X ω k)^2 - (w ω * (∑ k, X ω k)) * (2*n*q) + w ω * (n*q)^2 from
    fun ω => by ring]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hw, mean, second]
  ring

-- A column contributes one indicator to each Gram entry. Two different
-- columns use disjoint sets of jointly at most four input entries.
lemma entry_variance (w : Ω → ℝ) (A : Ω → Matrix (Fin m) (Fin n) ℝ) (p : ℝ)
    (hw : ∑ ω, w ω = 1) (hx : ∀ ω i j, A ω i j = 0 ∨ A ω i j = 1)
    (law : ∀ s : Finset (Fin m × Fin n), s.card ≤ 4 →
      (∑ ω, w ω * ∏ x ∈ s, A ω x.1 x.2) = p ^ s.card)
    (i j : Fin m) :
    let q := if i=j then p else p^2
    (∑ ω, w ω * ((∑ k, A ω i k * A ω j k) - n*q)^2) = n*q*(1-q) := by
  let q := if i=j then p else p^2
  let X (ω : Ω) (k : Fin n) := A ω i k * A ω j k
  let S (k : Fin n) : Finset (Fin m × Fin n) := {(i,k),(j,k)}
  have prodS (ω : Ω) (k : Fin n) : (∏ x ∈ S k, A ω x.1 x.2) = X ω k := by
    by_cases h : i=j
    · subst j
      rcases hx ω i k with e|e <;> simp [S,X,e]
    · simp [S,X,h]
  have card (k : Fin n) : (S k).card = if i=j then 1 else 2 := by
    by_cases h : i=j <;> simp [S,h]
  have powS (k : Fin n) : p ^ (S k).card = q := by
    rw [card]; unfold q; split <;> simp
  have size (k : Fin n) : (S k).card ≤ 2 := by rw [card]; split <;> decide
  have mean (k : Fin n) : ∑ ω, w ω * X ω k = q := by
    simpa only [prodS, powS] using law (S k) ((size k).trans (by decide))
  refine variance w hw X q mean ?_
  intro k l
  by_cases e : k = l
  · subst l
    have sq (ω : Ω) : X ω k * X ω k = X ω k := by
      rcases hx ω i k with u|u <;> rcases hx ω j k with v|v <;> simp [X,u,v]
    simp only [sq, if_true, mean]
  · have dis : Disjoint (S k) (S l) := by
      simp [S, Ne.symm e]
    have sz : (S k ∪ S l).card ≤ 4 := by
      rw [card_union_of_disjoint dis]
      exact Nat.add_le_add (size k) (size l)
    simpa only [prod_union dis, prodS, card_union_of_disjoint dis, pow_add, powS,
      if_neg e, pow_two] using law (S k ∪ S l) sz

end GramGap

theorem OMA.solution : type_of% @OMA.S_mo_389682.main := by
  intro m n Ω _ w A p _ _ nonneg hw hx law
  let M : ℝ := m + 2
  let err (ω : Ω) := gap (A ω) - M*n*p^2
  let bound := 2*M*n*(p*(1-p)+(M-1)*p^2*(1-p^2))
  let E (ω : Ω) (i j : Fin (m+2)) :=
    ((∑ k, A ω i k * A ω j k) - n * (if i=j then p else p^2))^2
  have row (i : Fin (m+2)) : (∑ ω, ∑ j, w ω * E ω i j) =
      n*(p*(1-p)+(M-1)*p^2*(1-p^2)) := by
    rw [sum_comm]
    have entry (j : Fin (m+2)) : ∑ ω, w ω * E ω i j =
        (if i=j then n*p*(1-p) - n*p^2*(1-p^2) else 0) + n*p^2*(1-p^2) := by
      unfold E
      rw [GramGap.entry_variance w A p hw hx law i j]
      split <;> ring
    simp_rw [entry]
    rw [sum_add_distrib, Fintype.sum_ite_eq, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    unfold M
    ring
  have mse : (∑ ω, w ω * err ω ^ 2) ≤ bound := by
    calc
      _ ≤ ∑ ω, w ω * (2 * ∑ i, ∑ j, E ω i j) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (GramGap.bound_gap (A ω) p) (nonneg ω)
      _ = 2 * ∑ ω, ∑ i, ∑ j, w ω * E ω i j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro ω _
        rw [mul_left_comm]
        simp only [mul_sum]
      _ = bound := by
        rw [sum_comm]
        simp_rw [row]
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        unfold bound M
        ring
  refine ⟨mse, ?_⟩
  intro t ht
  rw [mul_sum]
  refine le_trans ?_ mse
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun ω => t ≤ |err ω|) univ)
    (fun ω _ _ => mul_nonneg (nonneg ω) (sq_nonneg _)))
  apply sum_le_sum
  intro ω hω
  have h : t ≤ |err ω| := (mem_filter.mp hω).2
  have h' := pow_le_pow_left₀ ht.le h 2
  rw [sq_abs] at h'
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h' (nonneg ω)



