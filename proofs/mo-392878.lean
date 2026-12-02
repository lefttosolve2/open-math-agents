import OMAStatements.S_mo_392878
import Mathlib

namespace OMA.S_mo_392878.Sol
open Matrix

abbrev V := Fin 6 → ℚ

lemma skew_dot (A : Matrix (Fin 6) (Fin 6) ℚ) (h1 : Aᵀ * A = 1) (h2 : A * A = -1) (x y : V) :
    (A *ᵥ x) ⬝ᵥ y = -(x ⬝ᵥ (A *ᵥ y)) := by
  have hT : Aᵀ = -A := by
    calc Aᵀ = Aᵀ * (-(A * A)) := by rw [h2]; try simp
      _ = -(Aᵀ * A) * A := by noncomm_ring
      _ = -A := by rw [h1]; try simp
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT]
  rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]

lemma sq_vec (A : Matrix (Fin 6) (Fin 6) ℚ) (h2 : A * A = -1) (x : V) : A *ᵥ (A *ᵥ x) = -x := by
  rw [Matrix.mulVec_mulVec, h2, Matrix.neg_mulVec, Matrix.one_mulVec]

def q (A B : Matrix (Fin 6) (Fin 6) ℚ) (x : V) : Fin 4 → V :=
  ![x, A *ᵥ x, B *ᵥ x, A *ᵥ (B *ᵥ x)]

structure Hyp (A B : Matrix (Fin 6) (Fin 6) ℚ) : Prop where
  a1 : Aᵀ * A = 1
  a2 : A * A = -1
  b1 : Bᵀ * B = 1
  b2 : B * B = -1
  ab : A * B + B * A = 0

lemma ba_vec {A B : Matrix (Fin 6) (Fin 6) ℚ} (h : Hyp A B) (x : V) :
    B *ᵥ (A *ᵥ x) = -(A *ᵥ (B *ᵥ x)) := by
  have : (A * B + B * A) *ᵥ x = 0 := by rw [h.ab]; try simp
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
  exact eq_neg_of_add_eq_zero_right this

lemma quad_orth {A B : Matrix (Fin 6) (Fin 6) ℚ} (h : Hyp A B) (x : V) :
    ∀ i j, i ≠ j → q A B x i ⬝ᵥ q A B x j = 0 := by
  have sA := skew_dot A h.a1 h.a2
  have sB := skew_dot B h.b1 h.b2
  have hA := sq_vec A h.a2
  have hB := sq_vec B h.b2
  have hba := ba_vec h
  have e1 : x ⬝ᵥ (A *ᵥ x) = 0 := by
    have := sA x x; rw [dotProduct_comm] at this; linarith
  have e2 : x ⬝ᵥ (B *ᵥ x) = 0 := by
    have := sB x x; rw [dotProduct_comm] at this; linarith
  have e3 : (A *ᵥ x) ⬝ᵥ (B *ᵥ x) = 0 := by
    have c1 := sA x (B *ᵥ x)
    have c2 := sB (A *ᵥ x) x
    rw [hba] at c2
    simp only [neg_dotProduct] at c2
    rw [dotProduct_comm (A *ᵥ B *ᵥ x) x] at c2
    linarith
  have e4 : x ⬝ᵥ (A *ᵥ (B *ᵥ x)) = 0 := by
    have c := sA x (B *ᵥ x)
    have : x ⬝ᵥ (A *ᵥ (B *ᵥ x)) = -((A *ᵥ x) ⬝ᵥ (B *ᵥ x)) := by linarith
    linarith
  have e5 : (A *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) = 0 := by
    rw [sA, hA]; try simp [dotProduct_neg, e2]
  have e6 : (B *ᵥ x) ⬝ᵥ (A *ᵥ (B *ᵥ x)) = 0 := by
    have := sA (B *ᵥ x) (B *ᵥ x)
    rw [dotProduct_comm] at this; linarith
  intro i j hij
  have s : ∀ a b : V, a ⬝ᵥ b = 0 → b ⬝ᵥ a = 0 := fun a b h => by rw [dotProduct_comm]; exact h
  simp only [Matrix.mulVec_mulVec] at e4 e5 e6
  fin_cases i <;> fin_cases j <;> simp [q] at hij ⊢ <;>
    first | assumption | (apply s; assumption)

lemma quad_norm {A B : Matrix (Fin 6) (Fin 6) ℚ} (h : Hyp A B) (x : V) (i : Fin 4) :
    q A B x i ⬝ᵥ q A B x i = x ⬝ᵥ x := by
  have sA := skew_dot A h.a1 h.a2
  have sB := skew_dot B h.b1 h.b2
  have hA := sq_vec A h.a2
  have hB := sq_vec B h.b2
  have nA : ∀ y : V, (A *ᵥ y) ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ y := fun y => by
    rw [sA, hA]; try simp
  have nB : ∀ y : V, (B *ᵥ y) ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ y := fun y => by
    rw [sB, hB]; try simp
  fin_cases i <;> simp [q, nA, nB, -Matrix.mulVec_mulVec]

lemma inv_A {A B : Matrix (Fin 6) (Fin 6) ℚ} (h : Hyp A B) (v x : V)
    (hx : ∀ i, x ⬝ᵥ q A B v i = 0) : ∀ i, (A *ᵥ x) ⬝ᵥ q A B v i = 0 := by
  have sA := skew_dot A h.a1 h.a2
  have hA := sq_vec A h.a2
  have hba := ba_vec h
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  try simp [q, -Matrix.mulVec_mulVec] at h0 h1 h2 h3
  intro i
  fin_cases i <;> try simp [q, -Matrix.mulVec_mulVec]
  · rw [sA]; try simp [h1, -Matrix.mulVec_mulVec]
  · rw [sA, hA]; try simp [h0, -Matrix.mulVec_mulVec]
  · rw [sA]; try simp [h3, -Matrix.mulVec_mulVec]
  · rw [sA, hA]; try simp [h2, -Matrix.mulVec_mulVec]

lemma inv_B {A B : Matrix (Fin 6) (Fin 6) ℚ} (h : Hyp A B) (v x : V)
    (hx : ∀ i, x ⬝ᵥ q A B v i = 0) : ∀ i, (B *ᵥ x) ⬝ᵥ q A B v i = 0 := by
  have sA := skew_dot A h.a1 h.a2
  have sB := skew_dot B h.b1 h.b2
  have hA := sq_vec A h.a2
  have hB := sq_vec B h.b2
  have hba := ba_vec h
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  try simp [q, -Matrix.mulVec_mulVec] at h0 h1 h2 h3
  intro i
  fin_cases i <;> try simp [q, -Matrix.mulVec_mulVec]
  · rw [sB]; try simp [h2, -Matrix.mulVec_mulVec]
  · rw [sB, hba]; try simp [h3, -Matrix.mulVec_mulVec]
  · rw [sB, hB]; try simp [h0, -Matrix.mulVec_mulVec]
  · rw [sB, hba, hB]; simp [dotProduct_neg, Matrix.mulVec_neg, h1, -Matrix.mulVec_mulVec]

lemma indep {ι : Type*} [Fintype ι] (f : ι → V) (h0 : ∀ i, f i ⬝ᵥ f i ≠ 0)
    (h : ∀ i j, i ≠ j → f i ⬝ᵥ f j = 0) : LinearIndependent ℚ f := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let L : V →ₗ[ℚ] ℚ :=
    { toFun := fun y => y ⬝ᵥ f j
      map_add' := fun a b => add_dotProduct a b _
      map_smul' := fun r a => smul_dotProduct r a _ }
  have := congrArg L hc
  rw [map_sum, map_zero] at this
  simp only [map_smul, smul_eq_mul] at this
  change ∑ i, c i * (f i ⬝ᵥ f j) = 0 at this
  rw [Finset.sum_eq_single j] at this
  · rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' (h0 j)
  · intro b _ hb; rw [h b j hb]; simp
  · simp

lemma no_two (A B : Matrix (Fin 6) (Fin 6) ℚ) (h : Hyp A B) : False := by
  set v : V := Pi.single 0 1 with hv
  have hvv : v ⬝ᵥ v ≠ 0 := by try simp [hv]
  let N : Matrix (Fin 4) (Fin 6) ℚ := fun i j => q A B v i j
  have hk : LinearMap.ker N.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    try simp
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hk
  have hwN : N *ᵥ w = 0 := hw
  have hx : ∀ i, w ⬝ᵥ q A B v i = 0 := by
    intro i
    have := congrFun hwN i
    try simp only [Matrix.mulVec, Pi.zero_apply] at this
    rw [dotProduct_comm]; exact this
  have hww : w ⬝ᵥ w ≠ 0 := fun hh => hw0 (dotProduct_self_eq_zero.mp hh)
  have hS : ∀ j, ∀ i, q A B w j ⬝ᵥ q A B v i = 0 := by
    intro j i
    have a := inv_A h v w hx
    have b := inv_B h v w hx
    have ab := inv_A h v _ b
    fin_cases j <;> try simp [q, -Matrix.mulVec_mulVec] <;> first | exact hx i | exact a i | exact b i | exact ab i
  let f : Fin 4 ⊕ Fin 4 → V := Sum.elim (q A B v) (q A B w)
  have hli : LinearIndependent ℚ f := by
    apply indep
    · rintro (i | i) <;> try simp [f, quad_norm h, hvv, hww]
    · rintro (i | i) (j | j) hij
      · try simp only [f, Sum.elim_inl]; exact quad_orth h v i j (fun e => hij (by rw [e]))
      · try simp only [f, Sum.elim_inl, Sum.elim_inr]; rw [dotProduct_comm]; exact hS j i
      · try simp only [f, Sum.elim_inl, Sum.elim_inr]; exact hS i j
      · try simp only [f, Sum.elim_inr]; exact quad_orth h w i j (fun e => hij (by rw [e]))
  have := hli.fintype_card_le_finrank
  try simp at this

theorem ub (m : ℕ) (hm : m ∈ HRSet) : m ≤ 1 := by
  obtain ⟨A, h1, h2, h3⟩ := hm
  by_contra hlt
  push_neg at hlt
  have i0 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, hlt⟩ := by
    intro e; have := congrArg Fin.val e; try simp at this
  exact no_two (A ⟨0, by omega⟩) (A ⟨1, hlt⟩)
    ⟨h1 _, h2 _, h1 _, h2 _, h3 _ _ i0⟩

def J : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0,-1,0,0,0,0; 1,0,0,0,0,0; 0,0,0,-1,0,0; 0,0,1,0,0,0; 0,0,0,0,0,-1; 0,0,0,0,1,0]

lemma one_mem : 1 ∈ HRSet := by
  refine ⟨fun _ => J, ?_, ?_, ?_⟩
  · intro i; ext a b; fin_cases a <;> fin_cases b <;> try simp [J, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i; ext a b; fin_cases a <;> fin_cases b <;> try simp [J, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij

end OMA.S_mo_392878.Sol

theorem OMA.solution : type_of% @OMA.S_mo_392878.main :=
  ⟨OMA.S_mo_392878.Sol.one_mem, fun m hm => OMA.S_mo_392878.Sol.ub m hm⟩
