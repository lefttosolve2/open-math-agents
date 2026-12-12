import OMAStatements.S_mo_83841

open OMA.S_mo_83841
open Matrix

private theorem coeff_ext {x y : W} (h : ∀ n, coeffVec x n = coeffVec y n) : x = y := by
  funext i
  exact HahnSeries.ext (funext fun n => congrFun (h n) i)

private theorem coeff_shift (m n : ℤ) (x : W) :
    coeffVec (shift m x) n = coeffVec x (n - m) := by
  funext i
  simp [coeffVec, shift, HahnSeries.coeff_single_mul]

private theorem coeff_act (A : Mat) (x : W) (n : ℤ) :
    coeffVec (act A x) n = A.mulVec (coeffVec x n) := by
  funext i
  simp [coeffVec, act, Matrix.mulVec, dotProduct, HahnSeries.C_apply]

private theorem coeff_add_vec (x y : W) (n : ℤ) :
    coeffVec (x + y) n = coeffVec x n + coeffVec y n := by
  rfl

private theorem coeff_sub_vec (x y : W) (n : ℤ) :
    coeffVec (x - y) n = coeffVec x n - coeffVec y n := by
  rfl

private theorem coeff_monomial (m n : ℤ) (u : V) :
    coeffVec (monomial m u) n = if n = m then u else 0 := by
  funext i
  by_cases h : n = m <;> simp [coeffVec, monomial, h]

private theorem coeff_loop (A : Mat) (x : W) (n : ℤ) :
    coeffVec (loop A x) n = coeffVec x n + A.mulVec (coeffVec x (n + 1)) := by
  simp [loop, coeff_add_vec, coeff_shift, coeff_act]

private theorem sq_zero (A : Mat) (hA : IsNilpotent A) : A * A = 0 := by
  have hn := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have hc : A.charpoly = Polynomial.X ^ 2 := by
    simpa [sub_eq_zero] using hn.eq_zero
  simpa [hc, pow_two] using A.aeval_self_charpoly

private theorem double_act (A : Mat) (hA : A * A = 0) (u : V) :
    A.mulVec (A.mulVec u) = 0 := by
  rw [mulVec_mulVec, hA, zero_mulVec]

private theorem inverse_loop (A : Mat) (hA : A * A = 0) (x : W) :
    loop (-A) (loop A x) = x := by
  apply coeff_ext
  intro n
  simp only [coeff_loop]
  rw [Matrix.neg_mulVec, Matrix.mulVec_add, double_act A hA, add_zero]
  abel

private theorem standard_range :
    standardLattice = Set.range (fun y : Fin 2 → PowerSeries ℂ => fun i => (y i : K)) := by
  ext x
  constructor
  · intro hx
    refine ⟨fun i => PowerSeries.mk (fun n => (x i).coeff n), ?_⟩
    apply coeff_ext
    intro n
    funext i
    change ((PowerSeries.mk _ : PowerSeries ℂ) : K).coeff n = (x i).coeff n
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · exact (congrFun (hx n h) i).symm
    · rw [PowerSeries.coeff_mk, Int.natCast_natAbs]
      rw [abs_of_nonneg (le_of_not_gt h)]
  · rintro ⟨y, rfl⟩
    intro n hn
    funext i
    simp [coeffVec, PowerSeries.coeff_coe, hn]

private theorem base_range :
    baseLattice = Set.range
      (fun y : Fin 2 → PowerSeries ℂ => shift (-1) (fun i => (y i : K))) := by
  ext x
  constructor
  · intro hx
    have hs : shift 1 x ∈ standardLattice := by
      intro n hn
      rw [coeff_shift]
      exact hx _ (by omega)
    rw [standard_range] at hs
    obtain ⟨y, hy⟩ := hs
    refine ⟨y, ?_⟩
    change (fun i => (y i : K)) = shift 1 x at hy
    change shift (-1) (fun i => (y i : K)) = x
    rw [hy]
    apply coeff_ext
    intro n
    rw [coeff_shift, coeff_shift]
    congr 1
    omega
  · rintro ⟨y, rfl⟩
    intro n hn
    rw [coeff_shift]
    have hs : (fun i => (y i : K)) ∈ standardLattice := by
      rw [standard_range]
      exact ⟨y, rfl⟩
    exact hs _ (by omega)

private theorem graph_iff (A : Mat) (x : W) :
    x ∈ graphLattice A ↔
      (∀ n : ℤ, n < -2 → coeffVec x n = 0) ∧
        coeffVec x (-2) = A.mulVec (coeffVec x (-1)) := by
  constructor
  · rintro ⟨u, w, hw, rfl⟩
    constructor
    · intro n hn
      rw [coeff_add_vec, coeff_add_vec, coeff_monomial, coeff_monomial, hw n (by omega)]
      have h₁ : n ≠ -1 := by omega
      have h₂ : n ≠ -2 := by omega
      simp [h₁, h₂]
    · simp [coeff_add_vec, coeff_monomial, hw (-1) (by norm_num), hw (-2) (by norm_num)]
  · rintro ⟨hbound, hgraph⟩
    let u := coeffVec x (-1)
    let w := x - monomial (-1) u - monomial (-2) (A.mulVec u)
    refine ⟨u, w, ?_, ?_⟩
    · intro n hn
      by_cases h₁ : n = -1
      · subst n
        simp [w, u, coeff_sub_vec, coeff_monomial]
      by_cases h₂ : n = -2
      · subst n
        simp [w, u, coeff_sub_vec, coeff_monomial, hgraph]
      simp [w, coeff_sub_vec, coeff_monomial, h₁, h₂, hbound n (by omega)]
    · dsimp [w]
      abel

private theorem graph_image (A : Mat) (hA : A * A = 0) :
    graphLattice A = loop A '' baseLattice := by
  ext x
  rw [graph_iff]
  constructor
  · rintro ⟨hbound, hgraph⟩
    refine ⟨loop (-A) x, ?_, ?_⟩
    · intro n hn
      rw [coeff_loop, neg_mulVec]
      by_cases he : n = -2
      · subst n
        change coeffVec x (-2) + -(A.mulVec (coeffVec x (-1))) = 0
        rw [hgraph, add_neg_cancel]
      · have hn₂ : n < -2 := by omega
        rw [hbound n hn₂]
        by_cases he' : n = -3
        · subst n
          change 0 + -(A.mulVec (coeffVec x (-2))) = 0
          rw [hgraph, double_act A hA, neg_zero, add_zero]
        rw [hbound (n + 1) (by omega), mulVec_zero, neg_zero, add_zero]
    · have hneg : (-A) * (-A) = 0 := by simpa using hA
      simpa using inverse_loop (-A) hneg x
  · rintro ⟨y, hy, rfl⟩
    constructor
    · intro n hn
      rw [coeff_loop, hy n (by omega), hy (n + 1) (by omega), mulVec_zero, add_zero]
    · rw [coeff_loop, coeff_loop]
      change coeffVec y (-2) + A.mulVec (coeffVec y (-1)) =
        A.mulVec (coeffVec y (-1) + A.mulVec (coeffVec y 0))
      rw [hy (-2) (by norm_num), zero_add, mulVec_add, double_act A hA, add_zero]

private theorem graph_shift (A : Mat) (hA : A * A = 0) (x : W)
    (hx : x ∈ graphLattice A) :
    shift 1 x ∈ graphLattice A ∧
      coeffVec (shift 1 x) (-1) = A.mulVec (coeffVec x (-1)) := by
  obtain ⟨hbound, hgraph⟩ := (graph_iff A x).mp hx
  refine ⟨(graph_iff A _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro n hn
    rw [coeff_shift]
    exact hbound _ (by omega)
  · rw [coeff_shift, coeff_shift]
    change coeffVec x (-3) = A.mulVec (coeffVec x (-2))
    rw [hbound (-3) (by norm_num), hgraph, double_act A hA]
  · simpa [coeff_shift] using hgraph

private theorem ambient_coeff (A : Mat) (hA : A * A = 0) (x : W) (k : ℕ) (n : ℤ) :
    coeffVec (act A (ambientPower A x k)) n = A.mulVec (coeffVec x (n - (k : ℤ))) := by
  induction k generalizing n with
  | zero => simp [ambientPower, coeff_act]
  | succ k ih =>
    rw [ambientPower, coeff_act, coeff_add_vec, coeff_shift, mulVec_add, coeff_act,
      double_act A hA, add_zero]
    rw [← coeff_act, ih]
    congr 2
    omega

private theorem ambient_constant (A : Mat) (hA : A * A = 0) (k : ℕ) (x : W) :
    ambientTerm A k x = shift (-1) (act A x) := by
  apply coeff_ext
  intro n
  rw [ambientTerm, coeff_shift, ambient_coeff A hA, coeff_shift, coeff_act]
  congr 2
  omega

theorem OMA.solution : type_of% @OMA.S_mo_83841.main := by
  refine ⟨standard_range, base_range, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx u
    constructor
    · intro h
      have he := h (-1) (by norm_num)
      simpa [coeff_sub_vec, coeff_monomial, sub_eq_zero] using he
    · intro h n hn
      rw [coeff_sub_vec, coeff_monomial]
      by_cases he : n = -1
      · simp [he, h]
      · simp [he, hx n (by omega)]
  · intro u
    constructor
    · intro n hn
      have he : n ≠ -1 := by omega
      simp [coeff_monomial, he]
    · simp [coeff_monomial]
  · intro x hx n hn
    rw [coeff_shift]
    exact hx _ (by omega)
  · intro u
    simp [quotientT, coeff_shift, coeff_monomial]
  · intro A hnil
    have hA := sq_zero A hnil
    have hneg : (-A) * (-A) = 0 := by simpa using hA
    refine ⟨graph_image A hA, ?_, ?_, graph_iff A, fun x => graph_shift A hA x,
      ?_, ambient_constant A hA, ?_⟩
    · intro x
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      rfl
    · intro x
      exact ⟨inverse_loop A hA x, by simpa using inverse_loop (-A) hneg x⟩
    · intro u
      refine ⟨by simp [graphTerm], ?_⟩
      intro k
      have hpow : A * A ^ (k + 1) = 0 := by
        rw [pow_succ', ← mul_assoc, hA, zero_mul]
      funext i
      simp [graphTerm, hpow, monomial]
    · intro u i hne hs
      have he (k : ℕ) :
          (ambientTerm A k (monomial 0 u) i).coeff (-1) = A.mulVec u i := by
        have h : coeffVec (ambientTerm A k (monomial 0 u)) (-1) = A.mulVec u := by
          rw [ambient_constant A hA, coeff_shift, coeff_act, coeff_monomial]
          norm_num
        exact congrFun h i
      simp_rw [he] at hs
      exact hne (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
