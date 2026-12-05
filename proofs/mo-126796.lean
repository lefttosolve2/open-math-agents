import OMAStatements.S_mo_126796

-- Problem: Master theorem for probabilistically inspired recurrences
-- Upstream: formal-conjectures statements/mo-126796.lean:0 (declaration OMA.S_mo_126796.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_126796.Proof126796

open OMA.S_mo_126796 OMA.S_mo_126796.GridWalk Finset
open scoped Matrix

/-! ### Basic facts about points -/

theorem height_retreat_lt {s : Point} (hs : interior s) (m : Move) :
    height (retreat s m) < height s := by
  obtain ⟨a, b, c⟩ := s
  simp only [GridWalk.interior] at hs
  cases m <;> simp [retreat, step, height] <;> omega

theorem not_interior_of_height_le {s : Point} (h : height s ≤ 2) : ¬ interior s := by
  obtain ⟨a, b, c⟩ := s
  simp only [GridWalk.interior, height] at *
  omega

theorem height_pos_of_interior {s : Point} (h : interior s) : 3 ≤ height s := by
  obtain ⟨a, b, c⟩ := s
  simp only [GridWalk.interior, height] at *
  omega

/-! ### Conjunct 1: existence and uniqueness -/

theorem value_succ_eq (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) (s : Point) :
    value p b (N + 1) s =
      if interior s then ∑ m, p s m * value p b N (retreat s m) else b s := rfl

theorem value_succ (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∀ N (t : Point), height t ≤ N → value p b (N + 1) t = value p b N t := by
  intro N
  induction N with
  | zero =>
    intro t ht
    have hi : ¬ interior t := not_interior_of_height_le (by omega)
    simp [value, hi]
  | succ N ih =>
    intro t ht
    by_cases hi : interior t
    · rw [value_succ_eq p b (N + 1) t, value_succ_eq p b N t, if_pos hi, if_pos hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih _ (by have := height_retreat_lt hi m; omega)]
    · rw [value_succ_eq p b (N + 1) t, value_succ_eq p b N t, if_neg hi, if_neg hi]

theorem value_eq_solution (p : Point → Move → ℝ) (b : Point → ℝ) {N : ℕ} {t : Point}
    (h : height t ≤ N) : value p b N t = solution p b t := by
  unfold solution
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [value_succ p b N t hN, ih]

theorem isSolution_solution (p : Point → Move → ℝ) (b : Point → ℝ) :
    IsSolution p b (solution p b) := by
  constructor
  · intro s hs
    unfold solution
    cases h : height s with
    | zero => simp [value]
    | succ n => simp [value, hs]
  · intro s hs
    unfold solution
    obtain ⟨n, hn⟩ : ∃ n, height s = n + 1 :=
      ⟨height s - 1, by have := height_pos_of_interior hs; omega⟩
    rw [hn, value_succ_eq, if_pos hs]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [value_eq_solution p b (by have := height_retreat_lt hs m; omega)]
    rfl

theorem isSolution_eq (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) :
    ∀ N (s : Point), height s ≤ N → f s = value p b N s := by
  intro N
  induction N with
  | zero =>
    intro s hs
    rw [hf.1 s (not_interior_of_height_le (by omega))]
    rfl
  | succ N ih =>
    intro s hs
    by_cases hi : interior s
    · rw [hf.2 s hi, value_succ_eq p b N s, if_pos hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih _ (by have := height_retreat_lt hi m; omega)]
    · rw [hf.1 s hi, value_succ_eq p b N s, if_neg hi]

theorem isSolution_eq_solution {p : Point → Move → ℝ} {b f : Point → ℝ}
    (hf : IsSolution p b f) (s : Point) : f s = solution p b s := by
  rw [isSolution_eq p b f hf _ s le_rfl]
  rfl

theorem conj1 (p : Point → Move → ℝ) (b : Point → ℝ) : ∃! f, IsSolution p b f :=
  ⟨solution p b, isSolution_solution p b,
    fun g hg => funext fun s => isSolution_eq_solution hg s⟩

/-! ### Conjunct 2: path sums, exits, matrix form -/

theorem sum_fin_succ_fun {M : Type*} [AddCommMonoid M] (N : ℕ)
    (g : (Fin (N + 1) → Move) → M) :
    ∑ w, g w = ∑ m, ∑ w' : Fin N → Move, g (Fin.cons m w') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Move) _ _ (fun _ => rfl)).symm

noncomputable def F (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) (s : Point) : ℝ :=
  ∑ w : Fin N → Move, weight p N s w * b (endpoint N s w)

theorem F_succ (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) (s : Point) :
    F p b (N + 1) s = ∑ m, coefficient p s m * F p b N (next s m) := by
  unfold F
  rw [sum_fin_succ_fun]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [weight, endpoint, mul_assoc]

theorem F_not_interior (p : Point → Move → ℝ) (b : Point → ℝ) {s : Point} (hs : ¬ interior s) :
    ∀ N, F p b N s = b s := by
  intro N
  induction N with
  | zero => simp [F, weight, endpoint]
  | succ N ih =>
    rw [F_succ]
    simp only [next, coefficient, if_neg hs, ih]
    simp

theorem F_eq (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) :
    ∀ N (s : Point), height s ≤ N → F p b N s = f s := by
  intro N
  induction N with
  | zero =>
    intro s hs
    have hi : ¬ interior s := not_interior_of_height_le (by omega)
    rw [F_not_interior p b hi, hf.1 s hi]
  | succ N ih =>
    intro s hs
    by_cases hi : interior s
    · rw [F_succ, hf.2 s hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [next, coefficient, if_pos hi]
      rw [ih _ (by have := height_retreat_lt hi m; omega)]
    · rw [F_not_interior p b hi, hf.1 s hi]

theorem sum_exits (p : Point → Move → ℝ) (g : Point → ℝ) (s : Point) :
    ∑ z ∈ exits s, hit p s z * g z =
      ∑ w : Fin (height s) → Move, weight p (height s) s w * g (endpoint (height s) s w) := by
  unfold hit exits
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (endpoint (height s) s))
      (g := endpoint (height s) s) (fun w _ => Finset.mem_image_of_mem _ (Finset.mem_univ w))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with h
  · rw [h]
  · simp

theorem cell_interior {top : Point} (u : GridMatrix.Cell top) : interior u.val := by
  obtain ⟨⟨a, b, c⟩, hu⟩ := u
  simp only [Finset.mem_Icc, Prod.mk_le_mk] at hu
  simp only [GridWalk.interior]
  omega

theorem retreat_mem_iff {top : Point} (u : GridMatrix.Cell top) (m : Move) :
    retreat u.val m ∈ Finset.Icc ((1, 1, 1) : Point) top ↔ interior (retreat u.val m) := by
  obtain ⟨⟨a, b, c⟩, hu⟩ := u
  obtain ⟨t1, t2, t3⟩ := top
  simp only [Finset.mem_Icc, Prod.mk_le_mk] at hu
  cases m <;> simp [retreat, step, GridWalk.interior, Finset.mem_Icc, Prod.mk_le_mk] <;> omega

theorem transition_mulVec (top : Point) (p : Point → Move → ℝ) (v : Point → ℝ)
    (u : GridMatrix.Cell top) :
    (GridMatrix.transition top p *ᵥ (fun t : GridMatrix.Cell top => v t.val)) u =
      ∑ m, p u.val m * (if interior (retreat u.val m) then v (retreat u.val m) else 0) := by
  simp only [Matrix.mulVec, dotProduct, GridMatrix.transition, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := Finset.sum_coe_sort (Finset.Icc ((1, 1, 1) : Point) top)
    (fun t => if retreat u.val m = t then p u.val m * v t else 0)
  simp only [ite_mul, zero_mul]
  rw [h, Finset.sum_ite_eq]
  by_cases hr : interior (retreat u.val m)
  · rw [if_pos ((retreat_mem_iff u m).2 hr), if_pos hr]
  · rw [if_neg (fun h' => hr ((retreat_mem_iff u m).1 h')), if_neg hr, mul_zero]

theorem transition_injective (top : Point) (p : Point → Move → ℝ) :
    Function.Injective (1 - GridMatrix.transition top p).mulVec := by
  intro x y hxy
  have hz : ∀ u, (x - y) u = (GridMatrix.transition top p *ᵥ (x - y)) u := by
    intro u
    have := congrFun hxy u
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec_sub] at this ⊢
    linarith
  suffices H : ∀ N (u : GridMatrix.Cell top), height u.val ≤ N → (x - y) u = 0 by
    funext u
    have := H _ u le_rfl
    simpa [sub_eq_zero] using this
  intro N
  induction N with
  | zero =>
    intro u hu
    exact absurd (cell_interior u) (not_interior_of_height_le (by omega))
  | succ N ih =>
    intro u hu
    rw [hz u]
    simp only [Matrix.mulVec, dotProduct, GridMatrix.transition, Matrix.of_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : height t.val < height u.val
    · rw [ih t (by omega), mul_zero]
    · rw [Finset.sum_eq_zero, zero_mul]
      intro m _
      rw [if_neg]
      intro h
      exact ht (h ▸ height_retreat_lt (cell_interior u) m)

theorem conj2c (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) (s : Point) :
    (fun u : GridMatrix.Cell s => f u.val) =
      (1 - GridMatrix.transition s p)⁻¹ *ᵥ GridMatrix.boundaryTerm s p b := by
  set A := 1 - GridMatrix.transition s p with hAdef
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).1
      (Matrix.mulVec_injective_iff_isUnit.1 (transition_injective s p))
  have key : A *ᵥ (fun u : GridMatrix.Cell s => f u.val) = GridMatrix.boundaryTerm s p b := by
    funext u
    rw [hAdef, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, transition_mulVec]
    rw [hf.2 _ (cell_interior u), GridMatrix.boundaryTerm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hr : interior (retreat u.val m)
    · simp [hr]
    · simp [hr, hf.1 _ hr]
  rw [← key, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]

theorem conj2 (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) (s : Point) :
    f s = ∑ w : Fin (height s) → Move, weight p (height s) s w * b (endpoint (height s) s w) ∧
      f s = ∑ z ∈ exits s, hit p s z * b z ∧
      (fun u : GridMatrix.Cell s => f u.val) =
        (1 - GridMatrix.transition s p)⁻¹ *ᵥ GridMatrix.boundaryTerm s p b := by
  have h1 : f s = ∑ w : Fin (height s) → Move,
      weight p (height s) s w * b (endpoint (height s) s w) :=
    (F_eq p b f hf _ s le_rfl).symm
  exact ⟨h1, by rw [sum_exits]; exact h1, conj2c p b f hf s⟩

/-! ### Conjunct 3: probabilistic facts -/

theorem coefficient_nonneg (p : Point → Move → ℝ) (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m)
    (s : Point) (m : Move) : 0 ≤ coefficient p s m := by
  unfold coefficient
  split_ifs with h1 h2
  · exact hp s h1 m
  · norm_num
  · norm_num

theorem weight_nonneg (p : Point → Move → ℝ) (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m) :
    ∀ N (s : Point) (w : Fin N → Move), 0 ≤ weight p N s w := by
  intro N
  induction N with
  | zero => intro s w; simp [weight]
  | succ N ih =>
    intro s w
    simp only [weight]
    exact mul_nonneg (coefficient_nonneg p hp _ _) (ih _ _)

theorem sum_weight (p : Point → Move → ℝ) (hsum : ∀ s, interior s → ∑ m, p s m = 1) :
    ∀ N (s : Point), ∑ w : Fin N → Move, weight p N s w = 1 := by
  intro N
  induction N with
  | zero => intro s; simp [weight]
  | succ N ih =>
    intro s
    rw [sum_fin_succ_fun]
    simp only [weight, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih, mul_one]
    by_cases h : interior s
    · simp only [coefficient, if_pos h]
      exact hsum s h
    · simp [coefficient, h]

theorem endpoint_self {s : Point} (hs : ¬ interior s) :
    ∀ N (w : Fin N → Move), endpoint N s w = s := by
  intro N
  induction N with
  | zero => intro w; rfl
  | succ N ih =>
    intro w
    simp only [endpoint, next, if_neg hs]
    exact ih _

theorem endpoint_not_interior :
    ∀ N (s : Point) (w : Fin N → Move), height s ≤ N → ¬ interior (endpoint N s w) := by
  intro N
  induction N with
  | zero =>
    intro s w hs
    exact not_interior_of_height_le (s := s) (by omega)
  | succ N ih =>
    intro s w hs
    by_cases hi : interior s
    · simp only [endpoint, next, if_pos hi]
      exact ih _ _ (by have := height_retreat_lt hi (w 0); omega)
    · rw [endpoint_self hi]
      exact hi

theorem solution_bounds (p : Point → Move → ℝ) (b : Point → ℝ)
    (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m) (hsum : ∀ s, interior s → ∑ m, p s m = 1)
    (hb : ∀ z, ¬ interior z → 0 ≤ b z ∧ b z ≤ 1) :
    ∀ N (s : Point), height s ≤ N → 0 ≤ solution p b s ∧ solution p b s ≤ 1 := by
  have hf := isSolution_solution p b
  intro N
  induction N with
  | zero =>
    intro s hs
    have hi : ¬ interior s := not_interior_of_height_le (by omega)
    rw [hf.1 s hi]
    exact hb s hi
  | succ N ih =>
    intro s hs
    by_cases hi : interior s
    · rw [hf.2 s hi]
      have hr : ∀ m, 0 ≤ solution p b (retreat s m) ∧ solution p b (retreat s m) ≤ 1 :=
        fun m => ih _ (by have := height_retreat_lt hi m; omega)
      constructor
      · exact Finset.sum_nonneg fun m _ => mul_nonneg (hp s hi m) (hr m).1
      · calc ∑ m, p s m * solution p b (retreat s m) ≤ ∑ m, p s m * 1 :=
              Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hr m).2 (hp s hi m)
          _ = 1 := by simp [hsum s hi]
    · rw [hf.1 s hi]
      exact hb s hi

theorem conj3 (p : Point → Move → ℝ) (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m)
    (hsum : ∀ s, interior s → ∑ m, p s m = 1) (s : Point) :
    (∀ z, 0 ≤ hit p s z) ∧ (∑ z ∈ exits s, hit p s z) = 1 ∧
      (∀ z ∈ exits s, ¬ interior z) ∧
      ∀ b : Point → ℝ, (∀ z, ¬ interior z → 0 ≤ b z ∧ b z ≤ 1) →
        0 ≤ solution p b s ∧ solution p b s ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    unfold hit
    refine Finset.sum_nonneg fun w _ => ?_
    split_ifs
    · exact weight_nonneg p hp _ _ _
    · exact le_rfl
  · have := sum_exits p (fun _ => 1) s
    simp only [mul_one] at this
    rw [this, sum_weight p hsum]
  · intro z hz
    unfold exits at hz
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hz
    exact endpoint_not_interior _ s w le_rfl
  · intro b hb
    exact solution_bounds p b hp hsum hb _ s le_rfl

/-! ### Conjunct 5: multinomial expansion -/

theorem conj5 (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ j).coeff d = ∑ k ∈ piAntidiag univ j,
      if GridGreen.displacement k = d then GridGreen.weight p k else 0 := by
  unfold GridGreen.stepPolynomial
  rw [Finset.sum_pow_eq_sum_piAntidiag, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
    GridGreen.displacement, GridGreen.weight]
  rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single, zero_add,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp_all

/-! ### Conjunct 6 and 7: affine functions -/

theorem zero_of_bounded (a : ℝ) (h : ∀ n : ℕ, a * n ≤ 1 ∧ -1 ≤ a * n) : a = 0 := by
  by_contra ha
  have hpos : 0 < |a| := abs_pos.2 ha
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / |a|)
  have h2 : 2 < |a| * n := by
    rw [div_lt_iff₀ hpos] at hn
    linarith
  rcases le_or_gt 0 a with h0 | h0
  · rw [abs_of_nonneg h0] at h2
    linarith [(h n).1]
  · rw [abs_of_neg h0] at h2
    linarith [(h n).2]

theorem conj6 (c : ℝ) (a : ℝ × ℝ × ℝ)
    (h : ∀ s, interior s → 0 ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ 1) :
    a = (0, 0, 0) := by
  obtain ⟨a1, a2, a3⟩ := a
  have key : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      0 ≤ c + a1 * x + a2 * y + a3 * z ∧ c + a1 * x + a2 * y + a3 * z ≤ 1 := by
    intro x y z hx hy hz
    have := h (x, y, z) ⟨hx, hy, hz⟩
    simpa [GridAffine.affine] using this
  have e1 : a1 = 0 := zero_of_bounded a1 fun n => by
    have h1 := key (n + 1) 1 1 (by omega) one_pos one_pos
    have h2 := key 1 1 1 one_pos one_pos one_pos
    push_cast at h1 h2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have e2 : a2 = 0 := zero_of_bounded a2 fun n => by
    have h1 := key 1 (n + 1) 1 one_pos (by omega) one_pos
    have h2 := key 1 1 1 one_pos one_pos one_pos
    push_cast at h1 h2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have e3 : a3 = 0 := zero_of_bounded a3 fun n => by
    have h1 := key 1 1 (n + 1) one_pos one_pos (by omega)
    have h2 := key 1 1 1 one_pos one_pos one_pos
    push_cast at h1 h2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  rw [e1, e2, e3]

theorem coord (a : ℝ) (x t : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ t) :
    a * x ≤ a * (((if 0 ≤ a then t else 1 : ℕ)) : ℝ) ∧
      a * (((if 0 ≤ a then 1 else t : ℕ)) : ℝ) ≤ a * x := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast h1
  have hxt : (x : ℝ) ≤ t := by exact_mod_cast h2
  split_ifs with ha
  · push_cast
    constructor <;> nlinarith
  · push_cast
    constructor <;> nlinarith

theorem conj7 (top : Point) (htop : interior top) (c : ℝ) (a : ℝ × ℝ × ℝ) (l h : ℝ) :
    (∀ s, GridAffine.inBox top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) ↔
      (∀ s, GridAffine.corner top s →
        l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) := by
  obtain ⟨t1, t2, t3⟩ := top
  obtain ⟨a1, a2, a3⟩ := a
  simp only [GridWalk.interior] at htop
  constructor
  · intro H s hs
    apply H
    obtain ⟨s1, s2, s3⟩ := s
    simp only [GridAffine.corner, GridAffine.inBox, GridWalk.interior] at hs ⊢
    omega
  · intro H s hs
    obtain ⟨s1, s2, s3⟩ := s
    simp only [GridAffine.inBox, GridWalk.interior] at hs
    have hhi := (H ((if 0 ≤ a1 then t1 else 1 : ℕ), (if 0 ≤ a2 then t2 else 1 : ℕ),
      (if 0 ≤ a3 then t3 else 1 : ℕ)) (by
        simp only [GridAffine.corner]
        refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp)).2
    have hlo := (H ((if 0 ≤ a1 then 1 else t1 : ℕ), (if 0 ≤ a2 then 1 else t2 : ℕ),
      (if 0 ≤ a3 then 1 else t3 : ℕ)) (by
        simp only [GridAffine.corner]
        refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp)).1
    have c1 := coord a1 s1 t1 (by omega) (by omega)
    have c2 := coord a2 s2 t2 (by omega) (by omega)
    have c3 := coord a3 s3 t3 (by omega) (by omega)
    simp only [GridAffine.affine] at hhi hlo ⊢
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2]

end OMA.S_mo_126796.Proof126796

namespace OMA.S_mo_126796.Proof126796

open OMA.S_mo_126796 OMA.S_mo_126796.GridWalk Finset

/-! ### Conjunct 4: the Green-function formula for constant step probabilities -/

theorem height_sub_step_lt {d : Point} {m : Move} (h : step m ≤ d) :
    height (d - step m) < height d := by
  obtain ⟨a, b, c⟩ := d
  cases m <;> simp_all [step, height, Prod.mk_le_mk] <;> omega

theorem step_le_of_interior {t : Point} (ht : interior t) (m : Move) : step m ≤ t := by
  obtain ⟨a, b, c⟩ := t
  simp only [GridWalk.interior] at ht
  cases m <;> simp [step, Prod.mk_le_mk] <;> omega

theorem sub_step_eq_retreat (t : Point) (m : Move) : t - step m = retreat t m := rfl

theorem coeff_P_mul (p : Move → ℝ) (Q : GridGreen.Polynomial) (d : Point) :
    (GridGreen.stepPolynomial p * Q).coeff d =
      ∑ m, if step m ≤ d then p m * Q.coeff (d - step m) else 0 := by
  unfold GridGreen.stepPolynomial
  rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · have hd : d = step m + (d - step m) := by
      generalize step m = e at h ⊢
      obtain ⟨a, b, c⟩ := d
      obtain ⟨x, y, z⟩ := e
      simp only [Prod.mk_le_mk] at h
      simp only [Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
      omega
    conv_lhs => rw [hd]
    exact AddMonoidAlgebra.coeff_single_mul_add _ _ _ _
  · apply AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne
    intro x hx
    apply h
    rw [← hx]
    generalize step m = e
    obtain ⟨a, b, c⟩ := x
    obtain ⟨x, y, z⟩ := e
    simp only [Prod.mk_add_mk, Prod.mk_le_mk]
    omega

theorem coeff_pow_zero (p : Move → ℝ) (d : Point) :
    (GridGreen.stepPolynomial p ^ 0).coeff d = if d = 0 then 1 else 0 := by
  rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem coeff_pow_vanish (p : Move → ℝ) :
    ∀ j (d : Point), height d < j → (GridGreen.stepPolynomial p ^ j).coeff d = 0 := by
  intro j
  induction j with
  | zero => intro d h; omega
  | succ j ih =>
    intro d h
    rw [pow_succ', coeff_P_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hm
    · rw [ih _ (by have := height_sub_step_lt hm; omega), mul_zero]
    · rfl

theorem green_eq (p : Move → ℝ) (d : Point) :
    ∀ H, height d ≤ H →
      ∑ j ∈ range (H + 1), (GridGreen.stepPolynomial p ^ j).coeff d = GridGreen.green p d := by
  intro H hH
  induction H, hH using Nat.le_induction with
  | base => rfl
  | succ H hH ih =>
    rw [Finset.sum_range_succ, ih, coeff_pow_vanish p _ d (by omega), add_zero]

theorem green_rec (p : Move → ℝ) (d : Point) :
    GridGreen.green p d = (if d = 0 then 1 else 0) +
      ∑ m, if step m ≤ d then p m * GridGreen.green p (d - step m) else 0 := by
  have h1 : GridGreen.green p d =
      ∑ j ∈ range (height d + 1), (GridGreen.stepPolynomial p ^ j).coeff d := rfl
  rw [h1, Finset.sum_range_succ', coeff_pow_zero, add_comm]
  congr 1
  simp_rw [pow_succ', coeff_P_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : step m ≤ d
  · simp only [if_pos hm]
    rw [← Finset.mul_sum]
    congr 1
    obtain ⟨H, hH⟩ : ∃ H, height d = H + 1 :=
      ⟨height d - 1, by have := height_sub_step_lt hm; omega⟩
    rw [hH]
    exact green_eq p _ H (by have := height_sub_step_lt hm; omega)
  · simp [hm]

noncomputable def S (p : Move → ℝ) (b : Point → ℝ) (t : Point) : ℝ :=
  ∑ d ∈ Iic t, GridGreen.green p d * GridGreen.lastStep p b (t - d)

theorem S_not_interior (p : Move → ℝ) (b : Point → ℝ) {t : Point} (ht : ¬ interior t) :
    S p b t = 0 := by
  unfold S
  refine Finset.sum_eq_zero fun d hd => ?_
  have : ¬ interior (t - d) := by
    obtain ⟨a, b', c⟩ := t
    obtain ⟨x, y, z⟩ := d
    simp only [Finset.mem_Iic, Prod.mk_le_mk] at hd
    simp only [GridWalk.interior, Prod.mk_sub_mk] at ht ⊢
    omega
  simp [GridGreen.lastStep, this]

theorem reindex (g h : Point → ℝ) {e t : Point} (he : e ≤ t) :
    ∑ d ∈ Iic t, (if e ≤ d then g (d - e) * h (t - d) else 0) =
      ∑ d ∈ Iic (t - e), g d * h ((t - e) - d) := by
  rw [← Finset.sum_filter]
  obtain ⟨e1, e2, e3⟩ := e
  obtain ⟨t1, t2, t3⟩ := t
  simp only [Prod.mk_le_mk] at he
  apply Finset.sum_nbij' (fun d => d - (e1, e2, e3)) (fun d => d + (e1, e2, e3))
  · rintro ⟨x, y, z⟩ hd
    simp only [Finset.mem_filter, Finset.mem_Iic, Prod.mk_le_mk] at hd
    simp only [Finset.mem_Iic, Prod.mk_sub_mk, Prod.mk_le_mk]
    omega
  · rintro ⟨x, y, z⟩ hd
    simp only [Finset.mem_Iic, Prod.mk_sub_mk, Prod.mk_le_mk] at hd
    simp only [Finset.mem_filter, Finset.mem_Iic, Prod.mk_add_mk, Prod.mk_le_mk]
    omega
  · rintro ⟨x, y, z⟩ hd
    simp only [Finset.mem_filter, Finset.mem_Iic, Prod.mk_le_mk] at hd
    simp only [Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  · rintro ⟨x, y, z⟩ _
    simp only [Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  · rintro ⟨x, y, z⟩ hd
    simp only [Finset.mem_filter, Finset.mem_Iic, Prod.mk_le_mk] at hd
    congr 2
    simp only [Prod.mk_sub_mk, Prod.mk.injEq]
    omega

theorem S_eq (p : Move → ℝ) (b f : Point → ℝ) (hf : IsSolution (fun _ => p) b f) :
    ∀ N (t : Point), height t ≤ N → S p b t = if interior t then f t else 0 := by
  intro N
  induction N with
  | zero =>
    intro t ht
    have hi : ¬ interior t := not_interior_of_height_le (by omega)
    rw [S_not_interior p b hi, if_neg hi]
  | succ N ih =>
    intro t ht
    by_cases hi : interior t
    · rw [if_pos hi]
      have hft : f t = ∑ m, p m * f (retreat t m) := hf.2 t hi
      unfold S
      rw [Finset.sum_congr rfl (fun d _ => by rw [green_rec p d])]
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_mul]
      rw [Finset.sum_ite_eq' (Iic t) 0, if_pos (Finset.mem_Iic.2 (by
        obtain ⟨a, b', c⟩ := t
        exact Prod.mk_le_mk.2 ⟨Nat.zero_le _, Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩⟩))]
      rw [show t - 0 = t from Prod.ext (Nat.sub_zero _) (Prod.ext (Nat.sub_zero _) (Nat.sub_zero _))]
      rw [Finset.sum_comm]
      have hstep : ∀ m, ∑ d ∈ Iic t, (if step m ≤ d then
          p m * GridGreen.green p (d - step m) * GridGreen.lastStep p b (t - d) else 0) =
          p m * (if interior (retreat t m) then f (retreat t m) else 0) := by
        intro m
        have := reindex (GridGreen.green p) (GridGreen.lastStep p b) (step_le_of_interior hi m)
        rw [sub_step_eq_retreat] at this
        rw [← ih _ (by have := height_retreat_lt hi m; omega), S, ← this, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
      simp only [hstep]
      rw [hft, GridGreen.lastStep, if_pos hi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hr : interior (retreat t m)
      · simp [hr]
      · simp [hr, hf.1 _ hr]
    · rw [S_not_interior p b hi, if_neg hi]

theorem conj4 (p : Move → ℝ) (b f : Point → ℝ) (hf : IsSolution (fun _ => p) b f)
    (s : Point) (hs : interior s) :
    f s = ∑ d ∈ Iic s, GridGreen.green p d * GridGreen.lastStep p b (s - d) := by
  have := S_eq p b f hf _ s le_rfl
  rw [if_pos hs] at this
  exact this.symm

end OMA.S_mo_126796.Proof126796

theorem OMA.solution : type_of% @OMA.S_mo_126796.main :=
  ⟨OMA.S_mo_126796.Proof126796.conj1,
    fun p b f hf s => OMA.S_mo_126796.Proof126796.conj2 p b f hf s,
    fun p hp hsum s => OMA.S_mo_126796.Proof126796.conj3 p hp hsum s,
    fun p b f hf s hs => OMA.S_mo_126796.Proof126796.conj4 p b f hf s hs,
    OMA.S_mo_126796.Proof126796.conj5,
    OMA.S_mo_126796.Proof126796.conj6,
    fun top htop c a l h => OMA.S_mo_126796.Proof126796.conj7 top htop c a l h⟩

