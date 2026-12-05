import OMAStatements.S_mo_392341

/-!
# Proof for mo-392341: Polyhedron coordinate bound

We prove both conjuncts of `OMA.S_mo_392341.main`:
1. For a nonempty integer polyhedron `{x : Fin n → ℤ | A x ≤ b}`, existence of a
   uniform coordinate bound is equivalent to having no nonzero integer recession vector:
   - (`→`) Adding large integer multiples of a nonzero recession direction violates any bound.
   - (`←`) Clearing denominators reduces rational recession directions to integer ones;
     Fourier-Motzkin elimination over `ℚ` by induction on `n` then produces a uniform bound
     on `{x : Fin n → ℚ | A x ≤ b}`, whose ceiling bounds integer points.
2. In dimension `n = 1`, the singleton polyhedron `{x | x 0 = |B| + 1}` witnesses
   `B < |x 0|` for every `B : ℤ`.
-/

namespace OMA.P_mo_392341

open scoped BigOperators

private lemma dot_tail_abs_le {k : ℕ} (a x : Fin k → ℚ) {B : ℚ} (hx : ∀ j, |x j| ≤ B) :
    |∑ j : Fin k, a j * x j| ≤ ∑ j : Fin k, |a j| * |B| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hx j).trans (le_abs_self B)) (abs_nonneg (a j))

private lemma rat_polyhedron_bounded :
    ∀ (n m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
      (¬ ∃ d : Fin n → ℚ, d ≠ 0 ∧ ∀ i, (∑ j, A i j * d j) ≤ 0) →
      ∃ B : ℚ, ∀ x : Fin n → ℚ, (∀ i, (∑ j, A i j * x j) ≤ b i) → ∀ j, |x j| ≤ B := by
  intro n
  induction n with
  | zero =>
    intro m A b _
    exact ⟨0, fun _ _ j => Fin.elim0 j⟩
  | succ k ih =>
    intro m A b hno
    let Ipos : Finset (Fin m) := Finset.univ.filter fun i => 0 < A i 0
    let Ineg : Finset (Fin m) := Finset.univ.filter fun i => A i 0 < 0
    have hIpos : Ipos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      refine hno ⟨Fin.cons 1 0, ?_, ?_⟩
      · intro h0
        have h1 : (Fin.cons 1 (0 : Fin k → ℚ) : Fin (k + 1) → ℚ) 0 = 0 := congrFun h0 0
        simp at h1
      · intro i
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero, mul_one]
        by_contra hlt
        have hpos : 0 < A i 0 := lt_of_not_ge hlt
        have hmem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty i hmem
    have hIneg : Ineg.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      refine hno ⟨Fin.cons (-1) 0, ?_, ?_⟩
      · intro h0
        have h1 : (Fin.cons (-1) (0 : Fin k → ℚ) : Fin (k + 1) → ℚ) 0 = 0 := congrFun h0 0
        simp at h1
      · intro i
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          add_zero, mul_neg_one]
        by_contra hlt
        have hneg : A i 0 < 0 := by linarith
        have hmem : i ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty i hmem
    let e : Fin (m + m * m) ≃ Fin m ⊕ (Fin m × Fin m) :=
      (Fintype.equivFin (Fin m ⊕ (Fin m × Fin m))).trans
        (finCongr (by simp [Fintype.card_sum, Fintype.card_prod])) |>.symm
    let A' : Matrix (Fin (m + m * m)) (Fin k) ℚ := fun r j =>
      match e r with
      | Sum.inl i => if A i 0 = 0 then A i j.succ else 0
      | Sum.inr (i, l) =>
          if 0 < A i 0 ∧ A l 0 < 0 then (-A l 0) * A i j.succ + A i 0 * A l j.succ else 0
    let b' : Fin (m + m * m) → ℚ := fun r =>
      match e r with
      | Sum.inl i => if A i 0 = 0 then b i else 0
      | Sum.inr (i, l) =>
          if 0 < A i 0 ∧ A l 0 < 0 then (-A l 0) * b i + A i 0 * b l else 0
    have hno' : ¬ ∃ d' : Fin k → ℚ, d' ≠ 0 ∧ ∀ r, (∑ j, A' r j * d' j) ≤ 0 := by
      rintro ⟨d', hd'_ne, hd'⟩
      let s : Fin m → ℚ := fun i => ∑ j : Fin k, A i j.succ * d' j
      let d₀ : ℚ := Ineg.sup' hIneg fun l => s l / (-A l 0)
      obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ := Finset.exists_mem_eq_sup' hIneg (fun l => s l / (-A l 0))
      have hl₀_neg : A l₀ 0 < 0 := (Finset.mem_filter.mp hl₀_mem).2
      refine hno ⟨Fin.cons d₀ d', ?_, ?_⟩
      · intro h0
        apply hd'_ne
        ext j
        have hj := congrFun h0 j.succ
        simpa using hj
      · intro i
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rcases lt_trichotomy (A i 0) 0 with hi_neg | hi_zero | hi_pos
        · have hi_mem : i ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_neg⟩
          have hle : s i / (-A i 0) ≤ d₀ := Finset.le_sup' (fun l => s l / (-A l 0)) hi_mem
          have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (neg_pos.mpr hi_neg))
          rw [mul_div_cancel₀ _ (neg_ne_zero.mpr hi_neg.ne)] at hmul
          change A i 0 * d₀ + s i ≤ 0
          linarith
        · have hr := hd' (e.symm (Sum.inl i))
          simp only [A', Equiv.apply_symm_apply, hi_zero, ↓reduceIte] at hr
          change A i 0 * d₀ + s i ≤ 0
          rw [hi_zero, zero_mul, zero_add]
          exact hr
        · have hr := hd' (e.symm (Sum.inr (i, l₀)))
          simp only [A', Equiv.apply_symm_apply, hi_pos, hl₀_neg, and_self, ↓reduceIte] at hr
          have hcomb : (-A l₀ 0) * s i + A i 0 * s l₀ ≤ 0 := by
            calc (-A l₀ 0) * s i + A i 0 * s l₀
                = ∑ j : Fin k, ((-A l₀ 0) * A i j.succ + A i 0 * A l₀ j.succ) * d' j := by
                  simp only [s, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  ring
              _ ≤ 0 := hr
          have hd₀_eq : d₀ = s l₀ / (-A l₀ 0) := hl₀_eq
          have hden_pos : 0 < -A l₀ 0 := neg_pos.mpr hl₀_neg
          change A i 0 * d₀ + s i ≤ 0
          rw [hd₀_eq]
          have hnum : (-A l₀ 0) * (A i 0 * (s l₀ / (-A l₀ 0)) + s i) ≤ 0 := by
            calc (-A l₀ 0) * (A i 0 * (s l₀ / (-A l₀ 0)) + s i)
                = A i 0 * ((-A l₀ 0) * (s l₀ / (-A l₀ 0))) + (-A l₀ 0) * s i := by ring
              _ = A i 0 * s l₀ + (-A l₀ 0) * s i := by rw [mul_div_cancel₀ _ hden_pos.ne']
              _ ≤ 0 := by linarith
          exact nonpos_of_mul_nonpos_right hnum hden_pos
    obtain ⟨B', hB'⟩ := ih (m + m * m) A' b' hno'
    obtain ⟨i₀, hi₀_mem⟩ := hIpos
    obtain ⟨l₀, hl₀_mem⟩ := hIneg
    have hi₀_pos : 0 < A i₀ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hl₀_neg : A l₀ 0 < 0 := (Finset.mem_filter.mp hl₀_mem).2
    let Spos : ℚ := ∑ j : Fin k, |A i₀ j.succ| * |B'|
    let Sneg : ℚ := ∑ j : Fin k, |A l₀ j.succ| * |B'|
    let B0 : ℚ := max ((b i₀ + Spos) / A i₀ 0) ((b l₀ + Sneg) / (-A l₀ 0))
    refine ⟨max B0 |B'|, fun x hx j => ?_⟩
    have hx' : ∀ r, (∑ jj, A' r jj * (Fin.tail x) jj) ≤ b' r := by
      intro r
      cases hr : e r with
      | inl i =>
        simp only [A', b', hr]
        split_ifs with hiz
        · have hi := hx i
          rw [Fin.sum_univ_succ, hiz, zero_mul, zero_add] at hi
          exact hi
        · simp
      | inr p =>
        rcases p with ⟨i, l⟩
        simp only [A', b', hr]
        split_ifs with hcond
        · have hi := hx i
          have hl := hx l
          rw [Fin.sum_univ_succ] at hi hl
          have h1 := mul_le_mul_of_nonneg_left hi (le_of_lt (neg_pos.mpr hcond.2))
          have h2 := mul_le_mul_of_nonneg_left hl (le_of_lt hcond.1)
          calc ∑ jj : Fin k, ((-A l 0) * A i jj.succ + A i 0 * A l jj.succ) * (Fin.tail x) jj
              = (-A l 0) * ∑ jj : Fin k, A i jj.succ * x jj.succ +
                  A i 0 * ∑ jj : Fin k, A l jj.succ * x jj.succ := by
                simp only [Fin.tail_def, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun jj _ => by ring
            _ = (-A l 0) * (A i 0 * x 0 + ∑ jj : Fin k, A i jj.succ * x jj.succ) +
                  A i 0 * (A l 0 * x 0 + ∑ jj : Fin k, A l jj.succ * x jj.succ) := by ring
            _ ≤ (-A l 0) * b i + A i 0 * b l := add_le_add h1 h2
        · simp
    have htail : ∀ jj : Fin k, |x jj.succ| ≤ B' := hB' (Fin.tail x) hx'
    refine Fin.cases ?_ ?_ j
    · refine le_trans ?_ (le_max_left B0 |B'|)
      rw [abs_le]
      constructor
      · have hl := hx l₀
        rw [Fin.sum_univ_succ] at hl
        have hdot := dot_tail_abs_le (fun jj => A l₀ jj.succ) (fun jj => x jj.succ) htail
        have hle_sum : ∑ jj : Fin k, A l₀ jj.succ * x jj.succ ≤ Sneg :=
          (le_abs_self _).trans hdot
        have hneg_prod : (-A l₀ 0) * (-x 0) ≤ b l₀ + Sneg := by
          have : A l₀ 0 * x 0 + (-Sneg) ≤ A l₀ 0 * x 0 + ∑ jj : Fin k, A l₀ jj.succ * x jj.succ := by
            linarith [neg_le_of_abs_le (hdot)]
          linarith
        have hdiv : -x 0 ≤ (b l₀ + Sneg) / (-A l₀ 0) :=
          (le_div_iff₀ (neg_pos.mpr hl₀_neg)).mpr (by linarith)
        have hB0 : -x 0 ≤ B0 := hdiv.trans (le_max_right _ _)
        linarith
      · have hi := hx i₀
        rw [Fin.sum_univ_succ] at hi
        have hdot := dot_tail_abs_le (fun jj => A i₀ jj.succ) (fun jj => x jj.succ) htail
        have hpos_prod : A i₀ 0 * x 0 ≤ b i₀ + Spos := by
          have hneg : -(∑ jj : Fin k, A i₀ jj.succ * x jj.succ) ≤ Spos :=
            (neg_le_abs _).trans hdot
          linarith
        have hdiv : x 0 ≤ (b i₀ + Spos) / A i₀ 0 :=
          (le_div_iff₀ hi₀_pos).mpr (by linarith)
        exact hdiv.trans (le_max_left _ _)
    · intro jj
      exact (htail jj).trans ((le_abs_self B').trans (le_max_right B0 |B'|))

private lemma no_rat_recession_of_no_int {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hno : ¬ ∃ d : Fin n → ℤ, d ≠ 0 ∧ ∀ i, (∑ j, A i j * d j) ≤ 0) :
    ¬ ∃ d : Fin n → ℚ, d ≠ 0 ∧ ∀ i, (∑ j, (A i j : ℚ) * d j) ≤ 0 := by
  rintro ⟨d, hd_ne, hd⟩
  let D : ℕ := ∏ j : Fin n, (d j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => (d j).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let dZ : Fin n → ℤ := fun j => ((D / (d j).den : ℕ) : ℤ) * (d j).num
  have hdZ_eq : ∀ j : Fin n, (dZ j : ℚ) = (D : ℚ) * d j := by
    intro j
    have hdvd : (d j).den ∣ D := Finset.dvd_prod_of_mem (fun k => (d k).den) (Finset.mem_univ j)
    have hmul : (D / (d j).den : ℕ) * (d j).den = D := Nat.div_mul_cancel hdvd
    have hden_ne : ((d j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (d j).den_nz
    simp only [dZ, Int.cast_mul, Int.cast_natCast]
    calc (((D / (d j).den : ℕ) : ℚ) * ((d j).num : ℚ))
        = (((D / (d j).den : ℕ) : ℚ) * ((d j).den : ℚ)) *
            (((d j).num : ℚ) / ((d j).den : ℚ)) := by field_simp [hden_ne]
      _ = (D : ℚ) * d j := by rw [← Nat.cast_mul, hmul, Rat.num_div_den]
  refine hno ⟨dZ, ?_, ?_⟩
  · intro h0
    apply hd_ne
    ext j
    have hj0 : (dZ j : ℚ) = 0 := by simp [congrFun h0 j]
    rw [hdZ_eq] at hj0
    exact (mul_eq_zero.mp hj0).resolve_left hD_ne
  · intro i
    have hQ : ((∑ j, A i j * dZ j : ℤ) : ℚ) ≤ 0 := by
      rw [Int.cast_sum]
      simp only [Int.cast_mul, hdZ_eq]
      calc ∑ j : Fin n, (A i j : ℚ) * ((D : ℚ) * d j)
          = (D : ℚ) * ∑ j : Fin n, (A i j : ℚ) * d j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg D) (hd i)
    exact_mod_cast hQ

end OMA.P_mo_392341

open scoped BigOperators
open OMA.P_mo_392341

/-- Full proof of `OMA.S_mo_392341.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_392341.main := by
  constructor
  · intro m n A b ⟨x₀, hx₀⟩
    constructor
    · rintro ⟨B, hB⟩ ⟨d, hd_ne, hd⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hd_ne
      let K : ℤ := |B| + |x₀ j| + 1
      have hK_pos : 0 < K := by positivity
      let x : Fin n → ℤ := fun k => x₀ k + K * d k
      have hx : ∀ i, (∑ k, A i k * x k) ≤ b i := by
        intro i
        have h1 : (∑ k, A i k * x k) = (∑ k, A i k * x₀ k) + K * (∑ k, A i k * d k) := by
          simp only [x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
        have h2 : K * (∑ k, A i k * d k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK_pos.le (hd i)
        linarith [hx₀ i]
      have hbd := hB x hx j
      have h1 : 1 ≤ |d j| := Int.one_le_abs hj
      have h2 : K ≤ |K * d j| := by
        rw [abs_mul, abs_of_pos hK_pos]
        exact le_mul_of_one_le_right hK_pos.le h1
      have h3 : |K * d j| = |(x₀ j + K * d j) - x₀ j| := by ring_nf
      have h4 : |(x₀ j + K * d j) - x₀ j| ≤ |x₀ j + K * d j| + |x₀ j| := abs_sub _ _
      have h5 : |x₀ j + K * d j| ≤ |B| := hbd.trans (le_abs_self B)
      omega
    · intro hno
      have hnoQ := no_rat_recession_of_no_int A hno
      obtain ⟨BQ, hBQ⟩ := rat_polyhedron_bounded n m (fun i j => (A i j : ℚ)) (fun i => (b i : ℚ)) hnoQ
      refine ⟨⌈BQ⌉, fun x hx j => ?_⟩
      have hxQ : ∀ i, (∑ k, (A i k : ℚ) * (x k : ℚ)) ≤ (b i : ℚ) := by
        intro i
        have h := hx i
        exact_mod_cast h
      have hj := hBQ (fun k => (x k : ℚ)) hxQ j
      have hle : ((|x j| : ℤ) : ℚ) ≤ (⌈BQ⌉ : ℚ) := by
        calc ((|x j| : ℤ) : ℚ) = |(x j : ℚ)| := by simp
          _ ≤ BQ := hj
          _ ≤ (⌈BQ⌉ : ℚ) := Int.le_ceil BQ
      exact Int.cast_le.mp hle
  · intro B
    let M : ℤ := |B| + 1
    let A : Matrix (Fin 2) (Fin 1) ℤ := !![1; -1]
    let b : Fin 2 → ℤ := ![M, -M]
    let x : Fin 1 → ℤ := ![M]
    refine ⟨A, b, x, ?_, ?_⟩
    · intro y
      constructor
      · intro hy
        have h0 := hy 0
        have h1 := hy 1
        simp only [A, b, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul, neg_mul] at h0 h1
        ext j
        fin_cases j
        change y 0 = M
        omega
      · rintro rfl i
        fin_cases i <;> simp [A, b, x]
    · simp only [x, Matrix.cons_val_zero, M]
      linarith [le_abs_self B, le_abs_self (|B| + 1)]
