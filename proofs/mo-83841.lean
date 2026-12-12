import OMAStatements.S_mo_83841

open OMA.S_mo_83841

namespace OMA.P_mo_83841

@[simp] lemma cv_add (x y : W) (n : ℤ) :
    coeffVec (x + y) n = coeffVec x n + coeffVec y n := rfl

@[simp] lemma cv_sub (x y : W) (n : ℤ) :
    coeffVec (x - y) n = coeffVec x n - coeffVec y n := rfl

@[simp] lemma cv_mono (m n : ℤ) (u : V) :
    coeffVec (monomial m u) n = if n = m then u else 0 := by
  by_cases h : n = m <;> funext i <;> simp [coeffVec, monomial, HahnSeries.coeff_single, h]

@[simp] lemma cv_shift (m : ℤ) (x : W) (n : ℤ) :
    coeffVec (shift m x) n = coeffVec x (n - m) := by
  funext i
  simp [coeffVec, shift, HahnSeries.coeff_single_mul]

@[simp] lemma cv_act (A : Mat) (x : W) (n : ℤ) :
    coeffVec (act A x) n = A.mulVec (coeffVec x n) := by
  funext i
  simp [coeffVec, act, Matrix.mulVec, dotProduct, HahnSeries.coeff_sum,
    HahnSeries.C_apply, HahnSeries.coeff_single_mul]

lemma cv_ext {x y : W} (h : ∀ n, coeffVec x n = coeffVec y n) : x = y := by
  funext i
  apply HahnSeries.ext
  funext n
  exact congrFun (h n) i

@[simp] lemma cv_loop (A : Mat) (x : W) (n : ℤ) :
    coeffVec (loop A x) n = coeffVec x n + A.mulVec (coeffVec x (n + 1)) := by
  simp [loop, sub_eq_add_neg]

lemma std_range :
    standardLattice = Set.range (fun y : Fin 2 → PowerSeries ℂ => fun i => (y i : K)) := by
  ext x
  constructor
  · intro hx
    refine ⟨fun i => PowerSeries.mk (fun n => (x i).coeff n), cv_ext fun n => ?_⟩
    funext i
    simp only [coeffVec, PowerSeries.coeff_coe, PowerSeries.coeff_mk]
    split_ifs with h
    · exact (congrFun (hx n h) i).symm
    · rw [Int.natAbs_of_nonneg (le_of_not_gt h)]
  · rintro ⟨y, rfl⟩ n hn
    funext i
    simp [coeffVec, PowerSeries.coeff_coe, hn]

lemma shift_into (x : W) (hx : x ∈ baseLattice) : shift 1 x ∈ standardLattice := by
  intro n hn
  rw [cv_shift]
  exact hx _ (by omega)

lemma graph_iff (A : Mat) (x : W) : x ∈ graphLattice A ↔
    (∀ n : ℤ, n < -2 → coeffVec x n = 0) ∧
      coeffVec x (-2) = A.mulVec (coeffVec x (-1)) := by
  constructor
  · rintro ⟨u, w, hw, rfl⟩
    constructor
    · intro n hn
      have h1 : n ≠ -1 := by omega
      have h2 : n ≠ -2 := by omega
      simp [h1, h2, hw n (by omega : n < 0)]
    · simp [hw (-2) (by decide), hw (-1) (by decide)]
  · rintro ⟨hl, he⟩
    let u := coeffVec x (-1)
    refine ⟨u, x - monomial (-1) u - monomial (-2) (A.mulVec u), ?_, by abel⟩
    intro n hn
    rcases (by omega : n = -1 ∨ n = -2 ∨ n < -2) with h | h | h
    · subst n
      simp [u]
    · subst n
      simp [u, he]
    · have h1 : n ≠ -1 := by omega
      have h2 : n ≠ -2 := by omega
      simp only [cv_sub, cv_mono, hl n h, if_neg h1, if_neg h2, sub_zero]

end OMA.P_mo_83841

open OMA.P_mo_83841

theorem OMA.solution : type_of% @OMA.S_mo_83841.main := by
  refine ⟨std_range, ?_, ?_, ?_, shift_into, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have hs := shift_into x hx
      rw [std_range] at hs
      obtain ⟨y, hy⟩ := hs
      refine ⟨y, cv_ext fun n => ?_⟩
      calc
        _ = coeffVec (shift (-1) (shift 1 x)) n :=
          congrArg (fun z : W => coeffVec (shift (-1) z) n) hy
        _ = coeffVec x n := by
          rw [cv_shift, cv_shift]
          congr 1
          omega
    · rintro ⟨y, rfl⟩ n hn
      rw [cv_shift]
      have hs : (fun i => (y i : K)) ∈ standardLattice := by
        rw [std_range]
        exact ⟨y, rfl⟩
      exact hs _ (by omega)
  · intro x hx u
    constructor
    · intro h
      simpa [sub_eq_zero] using h (-1) (by decide)
    · intro h n hn
      by_cases he : n = -1
      · subst n
        simp [h]
      · simp [he, hx n (by omega : n < -1)]
  · intro u
    refine ⟨fun n hn => ?_, by simp⟩
    have h : n ≠ -1 := by omega
    rw [cv_mono, if_neg h]
  · intro u
    simp [quotientT]
  · intro A hA
    have hp : A.charpoly = Polynomial.X ^ Fintype.card (Fin 2) :=
      sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA).eq_zero
    have hpow : A ^ 2 = 0 := by simpa [hp] using A.aeval_self_charpoly
    have hAA : A * A = 0 := by simpa [pow_two] using hpow
    have hsq (u : V) : A.mulVec (A.mulVec u) = 0 := by
      rw [Matrix.mulVec_mulVec, hAA, Matrix.zero_mulVec]
    have inv (x : W) : loop (-A) (loop A x) = x ∧ loop A (loop (-A) x) = x := by
      constructor <;> apply cv_ext <;> intro n <;>
        simp only [cv_loop, Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg,
          hsq, neg_zero, add_zero] <;> abel
    have ambient (k : ℕ) (x : W) (n : ℤ) :
        A.mulVec (coeffVec (ambientPower A x k) n) =
          A.mulVec (coeffVec x (n - (k : ℤ))) := by
      induction k generalizing n with
      | zero => simp [ambientPower]
      | succ k ih =>
        simp only [ambientPower, cv_add, cv_shift, cv_act, Matrix.mulVec_add, hsq, add_zero, Nat.cast_succ, ih]
        congr 2 <;> omega
    have hamb (k : ℕ) (x : W) : ambientTerm A k x = shift (-1) (act A x) := by
      apply cv_ext
      intro n
      simp only [ambientTerm, cv_shift, cv_act, ambient]
      congr 2 <;> omega
    refine ⟨?_, ?_, inv, graph_iff A, ?_, ?_, hamb, ?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨hl, he⟩ := (graph_iff A x).mp hx
        refine ⟨loop (-A) x, ?_, (inv x).2⟩
        intro n hn
        by_cases hn2 : n = -2
        · subst n
          simpa [Matrix.neg_mulVec, he]
        · rw [cv_loop, hl n (by omega), zero_add, Matrix.neg_mulVec]
          by_cases hn3 : n = -3
          · subst n
            change -(A.mulVec (coeffVec x (-2))) = 0
            rw [he, hsq, neg_zero]
          · rw [hl (n + 1) (by omega), Matrix.mulVec_zero, neg_zero]
      · rintro ⟨y, hy, rfl⟩
        refine (graph_iff A _).mpr ⟨fun n hn => ?_, ?_⟩
        · simp only [cv_loop, hy n (by omega), hy (n + 1) (by omega), Matrix.mulVec_zero, add_zero]
        · rw [cv_loop, cv_loop, hy (-2) (by decide), zero_add,
            Matrix.mulVec_add, hsq, add_zero]
          rfl
    · intro x
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      rfl
    · intro x hx
      obtain ⟨hl, he⟩ := (graph_iff A x).mp hx
      refine ⟨(graph_iff A _).mpr ⟨fun n hn => ?_, ?_⟩, ?_⟩
      · rw [cv_shift]
        exact hl _ (by omega)
      · rw [cv_shift, cv_shift]
        change coeffVec x (-3) = A.mulVec (coeffVec x (-2))
        rw [hl (-3) (by decide), he, hsq]
      · simpa using he
    · intro u
      refine ⟨by simp [graphTerm], fun k => ?_⟩
      have hz : A * A ^ (k + 1) = 0 := by rw [pow_succ', ← mul_assoc, hAA, zero_mul]
      funext i
      simp [graphTerm, hz, monomial]
    · intro u i hi hs
      simp only [hamb] at hs
      have h : (shift (-1) (act A (monomial 0 u)) i).coeff (-1) = A.mulVec u i := by
        change coeffVec (shift (-1) (act A (monomial 0 u))) (-1) i = _
        simp
      rw [show (fun _ : ℕ => (shift (-1) (act A (monomial 0 u)) i).coeff (-1)) =
        (fun _ : ℕ => A.mulVec u i) from funext fun _ => h] at hs
      exact hi (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
