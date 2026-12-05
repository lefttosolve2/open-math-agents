import OMAStatements.S_mo_126796

namespace OMA.S_mo_126796
open Finset GridWalk
open scoped Matrix

lemma height_retreat {s : Point} (hs : interior s) (m : Move) :
    height (retreat s m) < height s := by
  obtain ⟨a, b, c⟩ := s
  simp only [GridWalk.interior] at hs
  cases m <;> simp [retreat, step, height] <;> omega

lemma not_interior_of_height {s : Point} (h : height s ≤ 2) : ¬ interior s := by
  obtain ⟨a, b, c⟩ := s
  simp only [GridWalk.interior, height] at *
  omega

lemma uniq (p : Point → Move → ℝ) (b f g : Point → ℝ) (hf : IsSolution p b f)
    (hg : IsSolution p b g) : f = g := by
  have key : ∀ n, ∀ s, height s ≤ n → f s = g s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have := not_interior_of_height (s := s) (by omega)
      rw [hf.1 s this, hg.1 s this]
    | succ n ih =>
      intro s hs
      by_cases hi : interior s
      · rw [hf.2 s hi, hg.2 s hi]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [ih _ (by have := height_retreat hi m; omega)]
      · rw [hf.1 s hi, hg.1 s hi]
  funext s
  exact key _ s le_rfl

lemma value_succ (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∀ N s, height s ≤ N → value p b (N+1) s = value p b N s := by
  intro N
  induction N with
  | zero =>
    intro s hs
    have := not_interior_of_height (s := s) (by omega)
    simp [value, this]
  | succ n ih =>
    intro s hs
    rw [value, value]
    split_ifs with hi
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [ih _ (by have := height_retreat hi m; omega)]
    · rfl

lemma value_eq (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∀ N s, height s ≤ N → value p b N s = solution p b s := by
  intro N
  induction N with
  | zero =>
    intro s hs
    have : height s = 0 := by omega
    simp [solution, this]
  | succ n ih =>
    intro s hs
    rcases Nat.lt_or_ge (height s) (n+1) with h | h
    · rw [value_succ p b n s (by omega), ih s (by omega)]
    · have : height s = n+1 := by omega
      simp [solution, this]

lemma solution_isSolution (p : Point → Move → ℝ) (b : Point → ℝ) :
    IsSolution p b (solution p b) := by
  constructor
  · intro s hs
    unfold solution
    cases h : height s with
    | zero => rfl
    | succ n => simp [value, hs]
  · intro s hs
    unfold solution
    obtain ⟨n, hn⟩ : ∃ n, height s = n + 1 := ⟨height s - 1, by
      have : 0 < height s := by
        obtain ⟨a, b, c⟩ := s; simp only [GridWalk.interior, height] at *; omega
      omega⟩
    rw [hn, value, if_pos hs]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [value_eq p b n _ (by have := height_retreat hs m; omega)]
    rfl

/-! path sums -/

lemma sum_succ (N : ℕ) (g : (Fin (N+1) → Move) → ℝ) :
    ∑ w, g w = ∑ m, ∑ w : Fin N → Move, g (Fin.cons m w) := by
  rw [← (Fin.consEquiv (fun _ => Move)).sum_comp, Fintype.sum_prod_type]
  rfl

def F (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) (s : Point) : ℝ :=
  ∑ w : Fin N → Move, GridWalk.weight p N s w * b (endpoint N s w)

lemma F_succ (p : Point → Move → ℝ) (b : Point → ℝ) (N : ℕ) (s : Point) :
    F p b (N+1) s = ∑ m, coefficient p s m * F p b N (next s m) := by
  unfold F
  rw [sum_succ]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [GridWalk.weight, endpoint, Fin.tail_cons, mul_assoc]

lemma sum_x (g : Move → ℝ) : ∑ m, (if m = Move.x then (1:ℝ) else 0) * g m = g .x := by
  simp

lemma F_bdry (p : Point → Move → ℝ) (b : Point → ℝ) (s : Point) (hs : ¬ interior s) :
    ∀ N, F p b N s = b s := by
  intro N
  induction N with
  | zero => simp [F, GridWalk.weight, endpoint]
  | succ n ih =>
    rw [F_succ]
    simp [coefficient, next, hs, ih]

lemma F_eq (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) :
    ∀ N s, height s ≤ N → F p b N s = f s := by
  intro N
  induction N with
  | zero =>
    intro s hs
    have := not_interior_of_height (s := s) (by omega)
    rw [F_bdry p b s this, hf.1 s this]
  | succ n ih =>
    intro s hs
    by_cases hi : interior s
    · rw [F_succ, hf.2 s hi]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [coefficient, next, if_pos hi]
      rw [ih _ (by have := height_retreat hi m; omega)]
    · rw [F_bdry p b s hi, hf.1 s hi]


lemma regroup (p : Point → Move → ℝ) (b : Point → ℝ) (s : Point) :
    ∑ z ∈ exits s, hit p s z * b z =
      ∑ w : Fin (height s) → Move, GridWalk.weight p (height s) s w * b (endpoint (height s) s w) := by
  unfold hit
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_eq]
  rw [if_pos (by simp [exits])]

lemma endpoint_bdry (s : Point) (hs : ¬ interior s) :
    ∀ N (w : Fin N → Move), endpoint N s w = s := by
  intro N
  induction N with
  | zero => intro w; rfl
  | succ n ih => intro w; simp [endpoint, next, hs, ih]

lemma endpoint_not_interior : ∀ N (s : Point) (w : Fin N → Move), height s ≤ N →
    ¬ interior (endpoint N s w) := by
  intro N
  induction N with
  | zero =>
    intro s w hs
    exact not_interior_of_height (by simp [endpoint]; omega)
  | succ n ih =>
    intro s w hs
    by_cases hi : interior s
    · simp only [endpoint, next, if_pos hi]
      exact ih _ _ (by have := height_retreat hi (w 0); omega)
    · rw [endpoint_bdry s hi]; exact hi

lemma weight_nonneg (p : Point → Move → ℝ) (hp : ∀ s, GridWalk.interior s → ∀ m, 0 ≤ p s m) :
    ∀ N (s : Point) (w : Fin N → Move), 0 ≤ GridWalk.weight p N s w := by
  intro N
  induction N with
  | zero => intro s w; simp [GridWalk.weight]
  | succ n ih =>
    intro s w
    simp only [GridWalk.weight]
    refine mul_nonneg ?_ (ih _ _)
    unfold coefficient
    split_ifs with h1 h2
    · exact hp s h1 _
    · norm_num
    · norm_num

lemma one_isSolution (p : Point → Move → ℝ) (hp : ∀ s, GridWalk.interior s → ∑ m, p s m = 1) :
    IsSolution p (fun _ => 1) (fun _ => 1) := by
  refine ⟨fun s _ => rfl, fun s hs => ?_⟩
  simp [hp s hs]

/-! matrix -/

lemma T_mulVec (top : Point) (p : Point → Move → ℝ) (v : GridMatrix.Cell top → ℝ)
    (u : GridMatrix.Cell top) :
    (GridMatrix.transition top p *ᵥ v) u =
      ∑ m, if h : retreat u.val m ∈ Finset.Icc (1,1,1) top then p u m * v ⟨_, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, GridMatrix.transition, Matrix.of_apply, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨_, h⟩]
    · simp
    · intro t ht
      rw [if_neg]
      intro e; apply ht; exact Subtype.ext e.symm
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [if_neg]
    intro e; apply h; rw [e]; exact t.2

lemma mem_cell_iff (top : Point) (u : GridMatrix.Cell top) (m : Move) :
    retreat u.val m ∈ Finset.Icc (1,1,1) top ↔ interior (retreat u.val m) := by
  obtain ⟨⟨a, b, c⟩, hu⟩ := u
  obtain ⟨x, y, z⟩ := top
  simp only [Finset.mem_Icc, Prod.mk_le_mk] at hu
  simp only [Finset.mem_Icc, GridWalk.interior]
  cases m <;> simp [retreat, step] <;> omega

lemma cell_interior (top : Point) (u : GridMatrix.Cell top) : interior u.val := by
  obtain ⟨⟨a, b, c⟩, hu⟩ := u
  simp only [Finset.mem_Icc, Prod.mk_le_mk] at hu
  simp only [GridWalk.interior]
  omega

lemma A_inj (top : Point) (p : Point → Move → ℝ) :
    Function.Injective (1 - GridMatrix.transition top p).mulVec := by
  intro v₁ v₂ hv
  have h0 : (1 - GridMatrix.transition top p) *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  set v := v₁ - v₂ with hvdef
  have key : ∀ n, ∀ u : GridMatrix.Cell top, height u.val ≤ n → v u = 0 := by
    intro n
    induction n with
    | zero =>
      intro u hu
      exact absurd (cell_interior top u) (not_interior_of_height (by omega))
    | succ n ih =>
      intro u hu
      have := congrFun h0 u
      rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, T_mulVec] at this
      have hz : ∑ m, (if h : retreat u.val m ∈ Finset.Icc (1,1,1) top
          then p u m * v ⟨_, h⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with h
        · rw [ih ⟨_, h⟩ (by have := height_retreat (cell_interior top u) m; simp; omega)]
          simp
        · rfl
      rw [hz, sub_zero] at this
      exact this
  have : v = 0 := funext fun u => key _ u le_rfl
  exact sub_eq_zero.mp this

lemma matrix_part (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) (s : Point) :
    (fun u : GridMatrix.Cell s => f u.val) =
        (1-GridMatrix.transition s p)⁻¹ *ᵥ GridMatrix.boundaryTerm s p b := by
  set A := 1 - GridMatrix.transition s p
  have hA : A *ᵥ (fun u : GridMatrix.Cell s => f u.val) = GridMatrix.boundaryTerm s p b := by
    funext u
    simp only [A, Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, T_mulVec,
      GridMatrix.boundaryTerm]
    rw [hf.2 _ (cell_interior s u), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : interior (retreat u.val m)
    · rw [dif_pos ((mem_cell_iff s u m).2 h), if_pos h]; simp
    · rw [dif_neg (fun h' => h ((mem_cell_iff s u m).1 h')), if_neg h, hf.1 _ h]; simp
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1
    (Matrix.mulVec_injective_iff_isUnit.1 (A_inj s p))
  rw [← hA, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

lemma coeff_single_mul_zero (e d : Point) (r : ℝ) (x : GridGreen.Polynomial) (h : ¬∃ d', d = e + d') :
    (AddMonoidAlgebra.single e r * x).coeff d = 0 := by
  classical
  by_contra hne
  have := AddMonoidAlgebra.support_coeff_single_mul_subset x r e (Finsupp.mem_support_iff.2 hne)
  simp only [Finset.mem_image] at this
  obtain ⟨y, _, hy⟩ := this
  exact h ⟨y, hy.symm⟩

lemma prod_single {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → Point) (r : ι → ℝ) :
    ∏ i ∈ s, (AddMonoidAlgebra.single (a i) (r i) : GridGreen.Polynomial) =
      AddMonoidAlgebra.single (∑ i ∈ s, a i) (∏ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi, ih, AddMonoidAlgebra.single_mul_single]

lemma part5 (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ j).coeff d = ∑ k ∈ piAntidiag univ j,
        if GridGreen.displacement k = d then GridGreen.weight p k else 0 := by
  unfold GridGreen.stepPolynomial
  rw [Finset.sum_pow_eq_sum_piAntidiag, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [AddMonoidAlgebra.single_pow, prod_single, AddMonoidAlgebra.natCast_def,
    AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, GridGreen.displacement, GridGreen.weight]
  congr 1

lemma c_zero (p : Move → ℝ) (d : Point) :
    (GridGreen.stepPolynomial p ^ 0).coeff d = if d = 0 then 1 else 0 := by
  rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : d = 0
  · simp [h]
  · simp [h, Ne.symm h]

lemma c_succ (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ (j+1)).coeff d = ∑ m, p m *
      (if step m ≤ d then (GridGreen.stepPolynomial p ^ j).coeff (d - step m) else 0) := by
  rw [pow_succ']
  conv_lhs => rw [GridGreen.stepPolynomial]
  rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · have : d = step m + (d - step m) := (add_tsub_cancel_of_le h).symm
    conv_lhs => rw [this]
    rw [AddMonoidAlgebra.coeff_single_mul_add]
    rfl
  · rw [coeff_single_mul_zero, mul_zero]
    rintro ⟨d', rfl⟩; exact h le_self_add

lemma height_sub_step {d : Point} {m : Move} (h : step m ≤ d) :
    height (d - step m) + 1 ≤ height d := by
  obtain ⟨a, b, c⟩ := d
  cases m <;> simp [step, height, Prod.le_def] at h ⊢ <;> omega

lemma vanish (p : Move → ℝ) : ∀ j d, height d < j →
    (GridGreen.stepPolynomial p ^ j).coeff d = 0 := by
  intro j
  induction j with
  | zero => intro d h; omega
  | succ j ih =>
    intro d h
    rw [c_succ]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hm
    · rw [ih _ (by have := height_sub_step hm; omega), mul_zero]
    · rw [mul_zero]

lemma green_range (p : Move → ℝ) (d : Point) : ∀ N, height d + 1 ≤ N →
    GridGreen.green p d = ∑ j ∈ range N, (GridGreen.stepPolynomial p ^ j).coeff d := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro h
    rcases Nat.lt_or_ge (height d + 1) (N+1) with h' | h'
    · rw [Finset.sum_range_succ, vanish p N d (by omega), add_zero, ih (by omega)]
    · have : height d = N := by omega
      rw [GridGreen.green, this]

lemma green_rec (p : Move → ℝ) (d : Point) :
    GridGreen.green p d = (if d = 0 then 1 else 0) +
      ∑ m, p m * (if step m ≤ d then GridGreen.green p (d - step m) else 0) := by
  conv_lhs => rw [GridGreen.green]
  rw [Finset.sum_range_succ', c_zero, add_comm]
  congr 1
  simp_rw [c_succ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [green_range p (d - step m) (height d) (by have := height_sub_step hm; omega),
      Finset.mul_sum]
  · simp

lemma reindex (s e : Point) (he : e ≤ s) (K : Point → ℝ) :
    ∑ d ∈ Iic s, (if e ≤ d then K d else 0) = ∑ d ∈ Iic (s - e), K (d + e) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun d => d - e) (fun d => d + e) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, mem_Iic] at hd ⊢
    exact tsub_le_tsub_right hd.1 e
  · intro d hd
    simp only [mem_filter, mem_Iic] at hd ⊢
    exact ⟨(le_tsub_iff_right he).1 hd, le_add_self⟩
  · intro d hd
    simp only [mem_filter, mem_Iic] at hd
    exact tsub_add_cancel_of_le hd.2
  · intro d _
    exact add_tsub_cancel_right d e
  · intro d hd
    simp only [mem_filter, mem_Iic] at hd
    rw [tsub_add_cancel_of_le hd.2]

lemma retreat_eq (s : Point) (m : Move) : retreat s m = s - step m := rfl

lemma step_le {s : Point} (hs : interior s) (m : Move) : step m ≤ s := by
  obtain ⟨a, b, c⟩ := s
  simp only [GridWalk.interior] at hs
  cases m <;> simp [step, Prod.le_def] <;> omega

lemma S_bdry (p : Move → ℝ) (b : Point → ℝ) (t : Point) (ht : ¬ interior t) :
    ∑ d ∈ Iic t, GridGreen.green p d * GridGreen.lastStep p b (t - d) = 0 := by
  refine Finset.sum_eq_zero fun d _ => ?_
  have : ¬ interior (t - d) := by
    obtain ⟨a, b, c⟩ := t
    obtain ⟨x, y, z⟩ := d
    simp only [GridWalk.interior] at ht ⊢
    simp only [Prod.mk_sub_mk]
    omega
  simp [GridGreen.lastStep, this]

lemma part4 (p : Move → ℝ) (b f : Point → ℝ) (hf : IsSolution (fun _ => p) b f) :
    ∀ n, ∀ s, height s ≤ n → interior s →
      f s = ∑ d ∈ Iic s, GridGreen.green p d * GridGreen.lastStep p b (s-d) := by
  intro n
  induction n with
  | zero => intro s hs hi; exact absurd hi (not_interior_of_height (by omega))
  | succ n ih =>
    intro s hs hi
    have piece : ∀ m, ∑ d ∈ Iic s, (if step m ≤ d then GridGreen.green p (d - step m) *
        GridGreen.lastStep p b (s - d) else 0) =
        ∑ d ∈ Iic (retreat s m), GridGreen.green p d * GridGreen.lastStep p b (retreat s m - d) := by
      intro m
      rw [reindex s (step m) (step_le hi m), retreat_eq]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [add_tsub_cancel_right, tsub_add_eq_tsub_tsub_swap]
    rw [Finset.sum_congr rfl (fun d _ => by rw [green_rec p d])]
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_ite_eq' (Iic s) (0 : Point), if_pos (by simp), tsub_zero]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, piece]
    rw [hf.2 s hi, GridGreen.lastStep, if_pos hi, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : interior (retreat s m)
    · rw [← ih (retreat s m) (by have := height_retreat hi m; omega) h]
      simp [h]
    · rw [hf.1 _ h, S_bdry p b _ h]
      simp [h]

lemma lin_bound (x C : ℝ) (H : ∀ n : ℕ, 0 ≤ C + x * ((n:ℝ)+1) ∧ C + x * ((n:ℝ)+1) ≤ 1) :
    x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / |x|)
  have hpos : 0 < |x| := abs_pos.2 hx
  have h2 : 2 < (n:ℝ) * |x| := by rwa [div_lt_iff₀ hpos] at hn
  have h1 := H n
  have h0 := H 0
  push_cast at h0
  rcases lt_or_gt_of_ne hx with h | h
  · rw [abs_of_neg h] at h2
    nlinarith
  · rw [abs_of_pos h] at h2
    nlinarith

lemma part6 (c : ℝ) (a : ℝ × ℝ × ℝ) (h : ∀ s, GridWalk.interior s →
      0 ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ 1) : a = (0,0,0) := by
  obtain ⟨a1, a2, a3⟩ := a
  have e1 : a1 = 0 := lin_bound a1 (c + a2 + a3) fun n => by
    have := h (n+1, 1, 1) (by simp [GridWalk.interior])
    simp only [GridAffine.affine] at this
    push_cast at this
    constructor <;> linarith [this.1, this.2]
  have e2 : a2 = 0 := lin_bound a2 (c + a1 + a3) fun n => by
    have := h (1, n+1, 1) (by simp [GridWalk.interior])
    simp only [GridAffine.affine] at this
    push_cast at this
    constructor <;> linarith [this.1, this.2]
  have e3 : a3 = 0 := lin_bound a3 (c + a1 + a2) fun n => by
    have := h (1, 1, n+1) (by simp [GridWalk.interior])
    simp only [GridAffine.affine] at this
    push_cast at this
    constructor <;> linarith [this.1, this.2]
  simp [e1, e2, e3]

noncomputable def hiC (a : ℝ) (t : ℕ) : ℕ := if 0 ≤ a then t else 1
noncomputable def loC (a : ℝ) (t : ℕ) : ℕ := if 0 ≤ a then 1 else t

lemma hiC_le (a : ℝ) (s t : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ t) : a * s ≤ a * (hiC a t) := by
  have h1' : (1:ℝ) ≤ s := by exact_mod_cast h1
  have h2' : (s:ℝ) ≤ t := by exact_mod_cast h2
  unfold hiC
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h2' h
  · push_cast; nlinarith

lemma loC_le (a : ℝ) (s t : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ t) : a * (loC a t) ≤ a * s := by
  have h1' : (1:ℝ) ≤ s := by exact_mod_cast h1
  have h2' : (s:ℝ) ≤ t := by exact_mod_cast h2
  unfold loC
  split_ifs with h
  · push_cast; nlinarith
  · nlinarith

lemma hiC_mem (a : ℝ) (t : ℕ) : hiC a t = 1 ∨ hiC a t = t := by
  unfold hiC; split_ifs <;> simp

lemma loC_mem (a : ℝ) (t : ℕ) : loC a t = 1 ∨ loC a t = t := by
  unfold loC; split_ifs <;> simp

lemma part7 (top : Point) (ht : GridWalk.interior top) (c : ℝ) (a : ℝ × ℝ × ℝ) (l h : ℝ) :
    (∀ s, GridAffine.inBox top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) ↔
      (∀ s, GridAffine.corner top s → l ≤ GridAffine.affine c a s ∧
        GridAffine.affine c a s ≤ h) := by
  obtain ⟨t1, t2, t3⟩ := top
  obtain ⟨a1, a2, a3⟩ := a
  simp only [GridWalk.interior] at ht
  constructor
  · intro H s hs
    apply H
    obtain ⟨x, y, z⟩ := s
    simp only [GridAffine.corner] at hs
    simp only [GridAffine.inBox, GridWalk.interior]
    omega
  · intro H s hs
    obtain ⟨x, y, z⟩ := s
    simp only [GridAffine.inBox, GridWalk.interior] at hs
    have hu := (H (hiC a1 t1, hiC a2 t2, hiC a3 t3)
      ⟨hiC_mem a1 t1, hiC_mem a2 t2, hiC_mem a3 t3⟩).2
    have hl := (H (loC a1 t1, loC a2 t2, loC a3 t3)
      ⟨loC_mem a1 t1, loC_mem a2 t2, loC_mem a3 t3⟩).1
    simp only [GridAffine.affine] at hu hl ⊢
    have := hiC_le a1 x t1 (by omega) (by omega)
    have := hiC_le a2 y t2 (by omega) (by omega)
    have := hiC_le a3 z t3 (by omega) (by omega)
    have := loC_le a1 x t1 (by omega) (by omega)
    have := loC_le a2 y t2 (by omega) (by omega)
    have := loC_le a3 z t3 (by omega) (by omega)
    constructor <;> linarith

lemma hit_nonneg (p : Point → Move → ℝ) (hp : ∀ s, GridWalk.interior s → ∀ m, 0 ≤ p s m)
    (s z : Point) : 0 ≤ hit p s z := by
  unfold hit
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact weight_nonneg p hp _ _ _
  · exact le_refl _

lemma exits_bdry (s z : Point) (hz : z ∈ exits s) : ¬ interior z := by
  simp only [exits, Finset.mem_image] at hz
  obtain ⟨w, _, rfl⟩ := hz
  exact endpoint_not_interior _ _ _ le_rfl

lemma regroup' (p : Point → Move → ℝ) (b f : Point → ℝ) (hf : IsSolution p b f) (s : Point) :
    f s = ∑ z ∈ exits s, hit p s z * b z := by
  rw [regroup]; exact (F_eq p b f hf _ s le_rfl).symm


end OMA.S_mo_126796

open OMA.S_mo_126796 GridWalk in
theorem OMA.solution : type_of% @OMA.S_mo_126796.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p b
    exact ⟨GridWalk.solution p b, OMA.S_mo_126796.solution_isSolution p b,
      fun g hg => uniq p b g _ hg (OMA.S_mo_126796.solution_isSolution p b)⟩
  · intro p b f hf s
    exact ⟨(F_eq p b f hf _ s le_rfl).symm, regroup' p b f hf s, matrix_part p b f hf s⟩
  · intro p hp hsum s
    have hs1 := regroup' p (fun _ => 1) (fun _ => 1) (one_isSolution p hsum) s
    simp only [mul_one] at hs1
    refine ⟨hit_nonneg p hp s, hs1.symm, fun z hz => exits_bdry s z hz, ?_⟩
    intro b hb
    rw [regroup' p b _ (OMA.S_mo_126796.solution_isSolution p b) s]
    constructor
    · exact Finset.sum_nonneg fun z hz =>
        mul_nonneg (hit_nonneg p hp s z) (hb z (exits_bdry s z hz)).1
    · exact (Finset.sum_le_sum fun z hz =>
        mul_le_of_le_one_right (hit_nonneg p hp s z) (hb z (exits_bdry s z hz)).2).trans hs1.symm.le
  · intro p b f hf s hi
    exact part4 p b f hf _ s le_rfl hi
  · exact part5
  · exact part6
  · exact part7

