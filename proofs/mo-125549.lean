import OMAStatements.S_mo_125549

/-! Disproof: for `Λ = E8(-1) ⊕ E8(-1)` (no copy of `U`), the swap of the two copies has spinor norm 1 but is not a product of reflections in `(-2)`-vectors, since every `(-2)`-vector lies in one copy. -/

namespace OMA.P_mo_125549
open Matrix hiding gram
open OMA.S_mo_125549

abbrev I := Idx 0 2

lemma gram_apply (i j : Fin 8) (k l : Fin 2) :
    gram 0 2 (Sum.inr (i, k)) (Sum.inr (j, l)) = if k = l then -CartanMatrix.E₈ i j else 0 := by
  simp [gram, Matrix.blockDiagonal_apply]

def e : I ≃ I := Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.swap 0 1))

lemma e_e (p : I) : e (e p) = p := by
  rcases p with ⟨a, b⟩ | ⟨i, c⟩
  · exact b.elim0
  · simp [e]

lemma gram_e (p q : I) : gram 0 2 (e p) (e q) = gram 0 2 p q := by
  rcases p with ⟨a, b⟩ | ⟨i, c⟩
  · exact b.elim0
  rcases q with ⟨a, b⟩ | ⟨j, d⟩
  · exact b.elim0
  simp [e, gram_apply]

def σ (R : Type) [Zero R] [One R] : Matrix I I R := Matrix.of fun p q => if q = e p then 1 else 0

lemma σ_mulVec {R : Type} [CommRing R] (v : I → R) : σ R *ᵥ v = v ∘ e := by
  ext p; simp [σ, Matrix.mulVec, dotProduct]

lemma σ_transpose {R : Type} [Zero R] [One R] : (σ R)ᵀ = σ R := by
  ext p q
  simp only [σ, Matrix.transpose_apply, Matrix.of_apply]
  have : (p = e q) ↔ (q = e p) := ⟨fun h => h ▸ (e_e q).symm, fun h => h ▸ (e_e p).symm⟩
  simp [this]

lemma σ_orth : (σ ℤ)ᵀ * gram 0 2 * σ ℤ = gram 0 2 := by
  rw [Matrix.ext_iff_mulVec]; intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, σ_transpose, σ_mulVec, σ_mulVec]
  ext p
  simp only [Function.comp, Matrix.mulVec, dotProduct]
  rw [← e.sum_comp]
  simp [gram_e, e_e]

lemma σ_map : (σ ℤ).map (Int.cast : ℤ → ℝ) = σ ℝ := by
  ext p q; simp only [σ, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp

lemma gram_symm : (gram 0 2)ᵀ = gram 0 2 := by
  ext p q
  rcases p with ⟨a, b⟩ | ⟨i, c⟩
  · exact b.elim0
  rcases q with ⟨a, b⟩ | ⟨j, d⟩
  · exact b.elim0
  have := congrFun (congrFun CartanMatrix.E₈_transpose i) j
  simp only [Matrix.transpose_apply] at this ⊢
  simp [gram_apply, this, eq_comm]

lemma form_eq {R : Type} [CommRing R] (x y : I → R) :
    form ((gram 0 2).map (Int.cast : ℤ → R)) x y =
      ∑ c : Fin 2, ∑ i : Fin 8, ∑ j : Fin 8,
        x (Sum.inr (i, c)) * (-(CartanMatrix.E₈ i j : R)) * y (Sum.inr (j, c)) := by
  simp only [form, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.map_apply,
    gram_apply]
  simp [Finset.mul_sum, Finset.sum_comm (γ := Fin 2), mul_assoc]

lemma refl_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) (hG : Gᵀ = G)
    (v y : ι → ℝ) : refl G v *ᵥ y = y - (2 * form G y v / form G v v) • v := by
  have h1 : (G *ᵥ v) ⬝ᵥ y = form G y v := by
    rw [form, dotProduct_comm, ← vecMul_transpose, hG]
  rw [S_mo_125549.refl, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, h1]
  ext i; simp [Pi.smul_apply, smul_eq_mul]; ring

lemma form_symm {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (hG : Gᵀ = G) (a b : ι → ℝ) :
    form G a b = form G b a := by
  rw [form, form, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hG]

lemma form_sum_zero {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (v : ι → ℝ) (f : (ι → ℝ) → ℝ) :
    ∀ l : List (ι → ℝ), (∀ w ∈ l, form G w v = 0) → form G (l.map fun w => f w • w).sum v = 0
  | [], _ => by simp [form]
  | a :: l, h => by
    have ih := form_sum_zero G v f l (fun w hw => h w (List.mem_cons_of_mem a hw))
    have ha := h a List.mem_cons_self
    simp only [form] at ih ha ⊢
    rw [List.map_cons, List.sum_cons, add_dotProduct, smul_dotProduct, ih, ha]; simp

lemma prod_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ) (hG : Gᵀ = G)
    (l : List (ι → ℝ)) (hl : l.Pairwise fun v w => form G v w = 0) (x : ι → ℝ) :
    (l.map (refl G)).prod *ᵥ x = x - (l.map fun v => (2 * form G x v / form G v v) • v).sum := by
  induction l generalizing x with
  | nil => simp
  | cons v l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih hl.2, refl_mulVec G hG]
    have hx : form G (x - (List.map (fun v => (2 * form G x v / form G v v) • v) l).sum) v = form G x v := by
      have h0 := form_sum_zero G v (fun v => 2 * form G x v / form G v v) l
        (fun w hw => by rw [form_symm G hG]; exact hl.1 w hw)
      simp only [form] at h0 ⊢
      rw [sub_dotProduct, h0, sub_zero]
    rw [hx, List.map_cons, List.sum_cons]; abel

def wZ : Fin 8 → Fin 8 → ℤ :=
  ![![0, 1, -1, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0], ![0, 1, 1, 2, 0, 0, 0, 0],
    ![0, 1, 1, 2, 2, 0, 0, 0], ![0, 1, 1, 2, 2, 2, 0, 0], ![0, 1, 1, 2, 2, 2, 2, 0],
    ![0, 1, 1, 2, 2, 2, 2, 2], ![4, 5, 7, 10, 8, 6, 4, 2]]

lemma wZ_orth : ∀ k m : Fin 8, ∑ i, ∑ j, wZ k i * CartanMatrix.E₈ i j * wZ m j =
    if k = m then 4 else 0 := by decide

lemma wZ_compl : ∀ i a : Fin 8, ∑ k, ∑ b, wZ k i * wZ k b * CartanMatrix.E₈ b a =
    if i = a then 4 else 0 := by decide

noncomputable abbrev GR : Matrix I I ℝ := (gram 0 2).map (Int.cast : ℤ → ℝ)

lemma GR_symm : GRᵀ = GR := by rw [GR, ← transpose_map, gram_symm]

noncomputable def v (k : Fin 8) : I → ℝ :=
  Sum.elim 0 fun ic => if ic.2 = 0 then (wZ k ic.1 : ℝ) / 2 else -((wZ k ic.1 : ℝ) / 2)

lemma form_v (x : I → ℝ) (k : Fin 8) :
    form GR x (v k) = (1 / 2) * ∑ a, ∑ b, (x (Sum.inr (a, 1)) - x (Sum.inr (a, 0))) *
      (CartanMatrix.E₈ a b : ℝ) * (wZ k b : ℝ) := by
  rw [form_eq, Fin.sum_univ_two, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [v]; ring

lemma form_vv (k m : Fin 8) : form GR (v k) (v m) = if k = m then -2 else 0 := by
  have h : (∑ i, ∑ j, (wZ k i : ℝ) * (CartanMatrix.E₈ i j : ℝ) * (wZ m j : ℝ)) =
      if k = m then 4 else 0 := by
    have := wZ_orth k m
    split_ifs at this ⊢ <;> exact_mod_cast this
  rw [form_v]
  have h2 : (∑ a, ∑ b, (v k (Sum.inr (a, 1)) - v k (Sum.inr (a, 0))) *
      (CartanMatrix.E₈ a b : ℝ) * (wZ m b : ℝ)) =
      -∑ i, ∑ j, (wZ k i : ℝ) * (CartanMatrix.E₈ i j : ℝ) * (wZ m j : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [v]; ring
  rw [h2, h]; split_ifs <;> norm_num

lemma key (y : Fin 8 → ℝ) (i : Fin 8) :
    ∑ k, (∑ a, ∑ b, y a * (CartanMatrix.E₈ a b : ℝ) * (wZ k b : ℝ)) * (wZ k i : ℝ) = 4 * y i := by
  fin_cases i <;> simp [Fin.sum_univ_succ, wZ, CartanMatrix.E₈] <;> ring

lemma pair_v : (List.ofFn v).Pairwise fun a b => form GR a b = 0 := by
  rw [List.pairwise_ofFn]
  intro i j hij
  rw [form_vv, if_neg (ne_of_lt hij)]

lemma spinor : HasSpinorNormOne GR (σ ℝ) := by
  refine ⟨List.ofFn v, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw
    rw [form_vv, if_pos rfl]; norm_num
  · rw [ext_iff_mulVec]; intro x
    rw [prod_mulVec GR GR_symm _ pair_v, σ_mulVec, List.map_ofFn, List.sum_ofFn]
    ext p
    rcases p with ⟨a, b⟩ | ⟨i, c⟩
    · exact b.elim0
    have hk : ∀ k, (2 * form GR x (v k) / form GR (v k) (v k)) = -form GR x (v k) := by
      intro k; rw [form_vv, if_pos rfl]; ring
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    simp only [hk]
    simp only [form_v]
    have K := key (fun a => x (Sum.inr (a, 1)) - x (Sum.inr (a, 0))) i
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · simp only [e, v, Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply, Prod.map,
        Equiv.refl_apply, Fin.isValue, Equiv.swap_apply_left, Sum.elim_inr, if_true]
      have h : ∀ k : Fin 8, -(1 / 2 * ∑ a, ∑ b, (x (Sum.inr (a, 1)) - x (Sum.inr (a, 0))) *
          (CartanMatrix.E₈ a b : ℝ) * (wZ k b : ℝ)) * ((wZ k i : ℝ) / 2) =
          -(1/4) * ((∑ a, ∑ b, (x (Sum.inr (a, 1)) - x (Sum.inr (a, 0))) *
          (CartanMatrix.E₈ a b : ℝ) * (wZ k b : ℝ)) * (wZ k i : ℝ)) := fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => h k, ← Finset.mul_sum, K]; ring
    · simp only [e, v, Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply, Prod.map,
        Equiv.refl_apply, Fin.isValue, Equiv.swap_apply_right, Sum.elim_inr, if_true]
      have h : ∀ k : Fin 8, -(1 / 2 * ∑ a, ∑ b, (x (Sum.inr (a, 1)) - x (Sum.inr (a, 0))) *
          (CartanMatrix.E₈ a b : ℝ) * (wZ k b : ℝ)) * (-((wZ k i : ℝ) / 2)) =
          (1/4) * ((∑ a, ∑ b, (x (Sum.inr (a, 1)) - x (Sum.inr (a, 0))) *
          (CartanMatrix.E₈ a b : ℝ) * (wZ k b : ℝ)) * (wZ k i : ℝ)) := fun k => by ring
      simp only [one_ne_zero, if_false]
      rw [Finset.sum_congr rfl fun k _ => h k, ← Finset.mul_sum, K]; ring
  · have : (List.ofFn v).filter (fun w => decide (0 < form GR w w)) = [] := by
      rw [List.filter_eq_nil_iff]; intro w hw; obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw
      simp [form_vv]
    rw [this]; exact ⟨0, rfl⟩

/-- `p(x) = xᵀ E₈ x / 2` as a sum of squares. -/
lemma p_sos (x : Fin 8 → ℤ) :
    ∑ i, ∑ j, x i * CartanMatrix.E₈ i j * x j = 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2
      + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 - x 0 * x 2 - x 1 * x 3 - x 2 * x 3 - x 3 * x 4 - x 4 * x 5
      - x 5 * x 6 - x 6 * x 7) := by
  simp [Fin.sum_univ_succ, CartanMatrix.E₈]; ring

lemma p_nonneg (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) :
    0 ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 + a7 ^ 2 - a0 * a2 - a1 * a3
      - a2 * a3 - a3 * a4 - a4 * a5 - a5 * a6 - a6 * a7 := by
  nlinarith [sq_nonneg (2*a7 - a6), sq_nonneg (3*a6 - 2*a5), sq_nonneg (4*a5 - 3*a4),
    sq_nonneg (5*a4 - 4*a3), sq_nonneg (6*a3 - 5*a1 - 5*a2), sq_nonneg (7*a2 - 6*a0 - 5*a1),
    sq_nonneg (4*a1 - 5*a0), sq_nonneg a0]

lemma p_zero (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ)
    (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 + a7 ^ 2 - a0 * a2 - a1 * a3
      - a2 * a3 - a3 * a4 - a4 * a5 - a5 * a6 - a6 * a7 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 0 := by
  have ha0 : a0 = 0 := by
    nlinarith [sq_nonneg (2*a7 - a6), sq_nonneg (3*a6 - 2*a5), sq_nonneg (4*a5 - 3*a4), sq_nonneg (5*a4 - 4*a3), sq_nonneg (6*a3 - 5*a1 - 5*a2), sq_nonneg (7*a2 - 6*a0 - 5*a1), sq_nonneg (4*a1 - 5*a0), sq_nonneg (a0)]
  subst ha0
  have ha1 : a1 = 0 := by
    nlinarith [sq_nonneg (2*a7 - a6), sq_nonneg (3*a6 - 2*a5), sq_nonneg (4*a5 - 3*a4), sq_nonneg (5*a4 - 4*a3), sq_nonneg (6*a3 - 5*a1 - 5*a2), sq_nonneg (7*a2 - 6*0 - 5*a1), sq_nonneg (4*a1 - 5*0), sq_nonneg (0)]
  subst ha1
  have ha2 : a2 = 0 := by
    nlinarith [sq_nonneg (2*a7 - a6), sq_nonneg (3*a6 - 2*a5), sq_nonneg (4*a5 - 3*a4), sq_nonneg (5*a4 - 4*a3), sq_nonneg (6*a3 - 5*0 - 5*a2), sq_nonneg (7*a2 - 6*0 - 5*0), sq_nonneg (4*0 - 5*0), sq_nonneg (0)]
  subst ha2
  have ha3 : a3 = 0 := by
    nlinarith [sq_nonneg (2*a7 - a6), sq_nonneg (3*a6 - 2*a5), sq_nonneg (4*a5 - 3*a4), sq_nonneg (5*a4 - 4*a3), sq_nonneg (6*a3 - 5*0 - 5*0), sq_nonneg (7*0 - 6*0 - 5*0), sq_nonneg (4*0 - 5*0), sq_nonneg (0)]
  subst ha3
  have ha4 : a4 = 0 := by
    nlinarith [sq_nonneg (2*a7 - a6), sq_nonneg (3*a6 - 2*a5), sq_nonneg (4*a5 - 3*a4), sq_nonneg (5*a4 - 4*0), sq_nonneg (6*0 - 5*0 - 5*0), sq_nonneg (7*0 - 6*0 - 5*0), sq_nonneg (4*0 - 5*0), sq_nonneg (0)]
  subst ha4
  have ha5 : a5 = 0 := by
    nlinarith [sq_nonneg (2*a7 - a6), sq_nonneg (3*a6 - 2*a5), sq_nonneg (4*a5 - 3*0), sq_nonneg (5*0 - 4*0), sq_nonneg (6*0 - 5*0 - 5*0), sq_nonneg (7*0 - 6*0 - 5*0), sq_nonneg (4*0 - 5*0), sq_nonneg (0)]
  subst ha5
  have ha6 : a6 = 0 := by
    nlinarith [sq_nonneg (2*a7 - a6), sq_nonneg (3*a6 - 2*0), sq_nonneg (4*0 - 3*0), sq_nonneg (5*0 - 4*0), sq_nonneg (6*0 - 5*0 - 5*0), sq_nonneg (7*0 - 6*0 - 5*0), sq_nonneg (4*0 - 5*0), sq_nonneg (0)]
  subst ha6
  have ha7 : a7 = 0 := by
    nlinarith [sq_nonneg (2*a7 - 0), sq_nonneg (3*0 - 2*0), sq_nonneg (4*0 - 3*0), sq_nonneg (5*0 - 4*0), sq_nonneg (6*0 - 5*0 - 5*0), sq_nonneg (7*0 - 6*0 - 5*0), sq_nonneg (4*0 - 5*0), sq_nonneg (0)]
  subst ha7
  simp

lemma form_eqZ (x y : I → ℤ) :
    form (gram 0 2) x y =
      ∑ c : Fin 2, ∑ i : Fin 8, ∑ j : Fin 8,
        x (Sum.inr (i, c)) * (-(CartanMatrix.E₈ i j)) * y (Sum.inr (j, c)) := by
  simp only [form, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type, gram_apply]
  simp [Finset.mul_sum, Finset.sum_comm (γ := Fin 2), mul_assoc]

lemma or_zero (A B : ℤ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : -(2 * A) + -(2 * B) = -2) :
    A = 0 ∨ B = 0 := by omega

lemma neg2 (w : I → ℤ) (hw : form (gram 0 2) w w = -2) :
    (∀ i, w (Sum.inr (i, 1)) = 0) ∨ (∀ i, w (Sum.inr (i, 0)) = 0) := by
  rw [form_eqZ, Fin.sum_univ_two] at hw
  have h0 := p_sos (fun i => w (Sum.inr (i, 0)))
  have h1 := p_sos (fun i => w (Sum.inr (i, 1)))
  have e0 : (∑ i : Fin 8, ∑ j : Fin 8, w (Sum.inr (i, 0)) * (-(CartanMatrix.E₈ i j)) *
      w (Sum.inr (j, 0))) = -∑ i : Fin 8, ∑ j : Fin 8, w (Sum.inr (i, 0)) * CartanMatrix.E₈ i j *
      w (Sum.inr (j, 0)) := by simp [Finset.sum_neg_distrib]
  have e1 : (∑ i : Fin 8, ∑ j : Fin 8, w (Sum.inr (i, 1)) * (-(CartanMatrix.E₈ i j)) *
      w (Sum.inr (j, 1))) = -∑ i : Fin 8, ∑ j : Fin 8, w (Sum.inr (i, 1)) * CartanMatrix.E₈ i j *
      w (Sum.inr (j, 1)) := by simp [Finset.sum_neg_distrib]
  rw [e0, e1, h0, h1] at hw
  have n0 := p_nonneg (w (Sum.inr (0, 0))) (w (Sum.inr (1, 0))) (w (Sum.inr (2, 0)))
    (w (Sum.inr (3, 0))) (w (Sum.inr (4, 0))) (w (Sum.inr (5, 0))) (w (Sum.inr (6, 0)))
    (w (Sum.inr (7, 0)))
  have n1 := p_nonneg (w (Sum.inr (0, 1))) (w (Sum.inr (1, 1))) (w (Sum.inr (2, 1)))
    (w (Sum.inr (3, 1))) (w (Sum.inr (4, 1))) (w (Sum.inr (5, 1))) (w (Sum.inr (6, 1)))
    (w (Sum.inr (7, 1)))
  rcases or_zero _ _ n0 n1 (by linarith) with hz | hz
  · right
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7⟩ := p_zero _ _ _ _ _ _ _ _ hz
    intro i; fin_cases i <;> assumption
  · left
    obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7⟩ := p_zero _ _ _ _ _ _ _ _ hz
    intro i; fin_cases i <;> assumption

def P (x : I → ℝ) : Prop := ∀ i, x (Sum.inr (i, 1)) = 0

lemma refl_P (w : I → ℤ) (hw : form (gram 0 2) w w = -2) (x : I → ℝ) (hx : P x) :
    P (refl GR (fun i => (w i : ℝ)) *ᵥ x) := by
  rw [refl_mulVec GR GR_symm]
  intro i
  rcases neg2 w hw with h | h
  · simp [hx i, h i]
  · have : form GR x (fun i => (w i : ℝ)) = 0 := by
      rw [form_eq, Fin.sum_univ_two]
      have hx' : ∀ i, x (Sum.inr (i, 1)) = 0 := hx
      simp [h, hx']
    simp [hx i, this]

lemma prod_P : ∀ (l : List (I → ℤ)), (∀ w ∈ l, form (gram 0 2) w w = -2) → ∀ x, P x →
    P ((l.map fun w => refl GR fun i => (w i : ℝ)).prod *ᵥ x)
  | [], _, x, hx => by simpa using hx
  | w :: l, hl, x, hx => by
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]
    exact refl_P w (hl w List.mem_cons_self) _
      (prod_P l (fun u hu => hl u (List.mem_cons_of_mem w hu)) x hx)

end OMA.P_mo_125549

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_125549.main) := by
  intro h
  obtain ⟨l, hl, heq⟩ := h 0 2 (OMA.P_mo_125549.σ ℤ) OMA.P_mo_125549.σ_orth
    (by rw [OMA.P_mo_125549.σ_map]; exact OMA.P_mo_125549.spinor)
  rw [OMA.P_mo_125549.σ_map] at heq
  have h1 := congrArg (fun M => Matrix.mulVec M (Pi.single (Sum.inr ((0 : Fin 8), (0 : Fin 2))) (1 : ℝ))) heq
  have h2 := OMA.P_mo_125549.prod_P l hl (Pi.single (Sum.inr ((0 : Fin 8), (0 : Fin 2))) (1 : ℝ))
    (by intro i; simp [Pi.single_apply])
  rw [← h1, OMA.P_mo_125549.σ_mulVec] at h2
  have := h2 0
  simp [OMA.P_mo_125549.e, Pi.single_apply] at this

