import OMAStatements.S_mo_470476
import Mathlib.Tactic

open OMA.S_mo_470476

namespace OMA.P_mo_470476

def e8inv : Fin 8 → Fin 8 → Int :=
  ![![-4, -7, -10, -8, -6, -4, -2, -5], ![-7, -14, -20, -16, -12, -8, -4, -10],
    ![-10, -20, -30, -24, -18, -12, -6, -15], ![-8, -16, -24, -20, -15, -10, -5, -12],
    ![-6, -12, -18, -15, -12, -8, -4, -9], ![-4, -8, -12, -10, -8, -6, -3, -6],
    ![-2, -4, -6, -5, -4, -3, -2, -3], ![-5, -10, -15, -12, -9, -6, -3, -8]]

def k3Inv : Fin 22 → Fin 22 → Int :=
  fun i j =>
    if i.val < 6 ∧ j.val < 6 then
      if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
         (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
         (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then 1
      else 0
    else if h1 : 6 ≤ i.val ∧ i.val < 14 ∧ 6 ≤ j.val ∧ j.val < 14 then
      e8inv ⟨i.val - 6, by omega⟩ ⟨j.val - 6, by omega⟩
    else if h2 : 14 ≤ i.val ∧ 14 ≤ j.val then
      e8inv ⟨i.val - 14, by omega⟩ ⟨j.val - 14, by omega⟩
    else 0

theorem k3_unimod : IsUnimodular 22 k3LatticeMat :=
  ⟨k3Inv, by decide +kernel, by decide +kernel⟩

theorem k3_symm : IsSymmetric 22 k3LatticeMat := by unfold IsSymmetric; decide +kernel

theorem t_symm : IsSymmetric 4 targetMat := by unfold IsSymmetric; decide

theorem t_det : det4 targetMat = -12 := by decide

lemma finSum_eq : ∀ (n : ℕ) (f : Fin n → Int), finSum n f = ∑ i : Fin n, f i
  | 0, f => by simp [finSum]
  | n + 1, f => by rw [finSum, finSum_eq n, Fin.sum_univ_castSucc]; rfl

lemma even_quad (n : ℕ) (M : Fin n → Fin n → Int) (hs : IsSymmetric n M)
    (hd : ∀ i, 2 ∣ M i i) : IsEvenLattice n M := by
  intro v
  suffices hz : ((quadForm n M v : ℤ) : ZMod 2) = 0 by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz
    exact_mod_cast this
  simp only [quadForm, bilinForm, finSum_eq, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => ((v i : ZMod 2) * ((M i j : ZMod 2) * (v j : ZMod 2))))]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p : Fin n × Fin n => p.1 = p.2)]
  have h1 : ∑ x ∈ Finset.filter (fun p : Fin n × Fin n => p.1 = p.2) (Finset.univ ×ˢ Finset.univ),
      ((v x.1 : ZMod 2) * ((M x.1 x.2 : ZMod 2) * (v x.2 : ZMod 2))) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    simp only [Finset.mem_filter] at hij
    obtain ⟨-, rfl⟩ := hij
    have : ((M i i : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast hd i)
    simp [this]
  have h2 : ∑ x ∈ Finset.filter (fun p : Fin n × Fin n => ¬ p.1 = p.2) (Finset.univ ×ˢ Finset.univ),
      ((v x.1 : ZMod 2) * ((M x.1 x.2 : ZMod 2) * (v x.2 : ZMod 2))) = 0 := by
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ _
      simp only
      rw [hs j i]
      have : ((v j : ZMod 2) * ((M i j : ZMod 2) * (v i : ZMod 2)))
          = ((v i : ZMod 2) * ((M i j : ZMod 2) * (v j : ZMod 2))) := by ring
      rw [this]
      exact CharTwo.add_self_eq_zero _
    · rintro ⟨i, j⟩ hij _
      simp only [Finset.mem_filter] at hij
      intro h
      apply hij.2
      simp only [Prod.mk.injEq] at h
      exact h.2
    · rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hij ⊢
      exact fun h => hij (h.symm)
    · rintro ⟨i, j⟩ _
      rfl
  rw [h1, h2, add_zero]

def tm : Matrix (Fin 4) (Fin 4) Int := !![0, 1, 1, 1; 1, 0, 2, 2; 1, 2, 0, 2; 1, 2, 2, 0]

lemma tm_eq : targetMat = fun i j => tm i j := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

lemma bil_e (v : Fin 4 → Int) :
    bilinForm 4 targetMat (fun _ => 1) v = 3 * v 0 + 5 * v 1 + 5 * v 2 + 5 * v 3 := by
  simp [bilinForm, finSum_eq, Fin.sum_univ_four, tm_eq, tm]; ring

lemma quad_t (v : Fin 4 → Int) :
    quadForm 4 targetMat v = 2 * v 0 * (v 1 + v 2 + v 3) + 4 * (v 1 * v 2 + v 1 * v 3 + v 2 * v 3) := by
  simp [quadForm, bilinForm, finSum_eq, Fin.sum_univ_four, tm_eq, tm]; ring

def Pm : Fin 4 → Fin 4 → Int := ![![1, 0, 0, -5], ![1, 1, 1, 1], ![1, -1, 1, 1], ![1, 0, -2, 1]]
def Qm : Fin 4 → Fin 4 → Int :=
  ![![6, 10, 10, 10], ![0, 18, -18, 0], ![0, 6, 6, -12], ![-6, 2, 2, 2]]
def dm : Fin 4 → Int := ![18, -4, -12, -18]

theorem t_hodge : HasHodgeSignature 4 targetMat :=
  ⟨Pm, Qm, 36, dm, by norm_num, by decide, by decide, by decide, by decide⟩

theorem t_neg : ∀ v : Fin 4 → Int, bilinForm 4 targetMat (fun _ => 1) v = 0 →
    (∃ i : Fin 4, v i ≠ 0) → quadForm 4 targetMat v < 0 := by
  intro v hb hne
  rw [bil_e] at hb
  rw [quad_t]
  have key : 3 * (2 * v 0 * (v 1 + v 2 + v 3) + 4 * (v 1 * v 2 + v 1 * v 3 + v 2 * v 3))
      = -4 * (v 1 + v 2 + v 3) ^ 2 - 6 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    have h0 : 3 * v 0 = -5 * (v 1 + v 2 + v 3) := by linarith
    linear_combination (2 * (v 1 + v 2 + v 3)) * h0
  by_cases h : v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0
  · exfalso
    obtain ⟨h1, h2, h3⟩ := h
    have h0 : v 0 = 0 := by rw [h1, h2, h3] at hb; linarith
    obtain ⟨i, hi⟩ := hne
    fin_cases i <;> simp_all
  · have hpos : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
      by_contra hc
      push Not at hc
      apply h
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    nlinarith [sq_nonneg (v 1 + v 2 + v 3)]

def qcols : Fin 4 → Fin 8 → Int :=
  ![![1, 0, 0, 0, 0, 0, 0, 0], ![1, 1, -1, -1, 0, 0, 0, 0], ![1, 1, 0, 0, -1, -1, 0, 0],
    ![1, 1, 0, 0, 0, 0, -1, -1]]
def pcols : Fin 4 → Fin 8 → Int :=
  ![![1, -1, 0, 0, 0, 0, 0, 0], ![2, -1, -1, -1, -1, 0, 0, 0], ![2, -1, -1, 0, 0, -1, -1, 0],
    ![2, -1, 0, -1, 0, -1, 0, -1]]
def kcols : Fin 4 → Fin 22 → Int := fun i r =>
  match i.val, r.val with
  | 0, 0 => 1
  | 1, 1 => 1 | 1, 2 => 1 | 1, 4 => 1
  | 2, 1 => 1 | 2, 3 => 1 | 2, 5 => 1
  | 3, 1 => 1 | 3, 2 => 2 | 3, 5 => 2
  | _, _ => 0

lemma dvd_of_four (k : Int) (v : Fin 4 → Int) (a0 : k ∣ v 0) (a1 : k ∣ v 1) (a2 : k ∣ v 2)
    (a3 : k ∣ v 3) : ∀ i : Fin 4, k ∣ v i := by
  intro i; fin_cases i <;> assumption

theorem q_emb : IsPrimitiveIsometricEmbedding 4 8 targetMat (blQuadMat 6) qcols := by
  refine ⟨by decide, ?_⟩
  intro k v _ h
  have h0 := h 0; have h2 := h 2; have h4 := h 4; have h6 := h 6
  simp [finSum_eq, Fin.sum_univ_four, qcols] at h0 h2 h4 h6
  apply dvd_of_four k v _ h2 h4 h6
  have e : v 0 = (v 0 + v 1 + v 2 + v 3) - v 1 - v 2 - v 3 := by ring
  rw [e]
  exact dvd_sub (dvd_sub (dvd_sub h0 h2) h4) h6

theorem p_emb : IsPrimitiveIsometricEmbedding 4 8 targetMat (blP2Mat 7) pcols := by
  refine ⟨by decide, ?_⟩
  intro k v _ h
  have h0 := h 0; have h4 := h 4; have h6 := h 6; have h7 := h 7
  simp [finSum_eq, Fin.sum_univ_four, pcols] at h0 h4 h6 h7
  apply dvd_of_four k v _ h4 h6 h7
  have e : v 0 = (v 0 + v 1 * 2 + v 2 * 2 + v 3 * 2) - v 1 * 2 - v 2 * 2 - v 3 * 2 := by ring
  rw [e]
  exact dvd_sub (dvd_sub (dvd_sub h0 (dvd_mul_of_dvd_left h4 2)) (dvd_mul_of_dvd_left h6 2))
    (dvd_mul_of_dvd_left h7 2)

theorem k_emb : IsPrimitiveIsometricEmbedding 4 22 targetMat k3LatticeMat kcols := by
  refine ⟨by decide +kernel, ?_⟩
  intro k v _ h
  have h0 := h 0; have h1 := h 1; have h3 := h 3; have h4 := h 4
  simp [finSum_eq, Fin.sum_univ_four, kcols] at h0 h1 h3 h4
  refine dvd_of_four k v h0 h4 h3 ?_
  have e : v 3 = (v 1 + v 2 + v 3) - v 1 - v 2 := by ring
  rw [e]
  exact dvd_sub (dvd_sub h1 h4) h3


theorem t_even : IsEvenLattice 4 targetMat := even_quad 4 targetMat t_symm (by decide)

theorem k3_even : IsEvenLattice 22 k3LatticeMat := even_quad 22 k3LatticeMat k3_symm (by decide +kernel)

lemma sa1 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
lemma sa2 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
lemma sa3 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide

lemma det4_eq (A : Fin 4 → Fin 4 → Int) : det4 A = (Matrix.of A).det := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, det4, det3]
  simp only [sa1, sa2, sa3]
  ring

lemma of_matMul (A B : Fin 4 → Fin 4 → Int) :
    Matrix.of (matMul 4 A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp [matMul, finSum_eq, Matrix.mul_apply]

theorem unimod_det (M : Fin 4 → Fin 4 → Int) (h : IsUnimodular 4 M) :
    det4 M = 1 ∨ det4 M = -1 := by
  obtain ⟨N, h1, -⟩ := h
  have hd : det4 M * det4 N = 1 := by
    rw [det4_eq, det4_eq, ← Matrix.det_mul, ← of_matMul, h1]
    have : Matrix.of (matId 4) = (1 : Matrix (Fin 4) (Fin 4) Int) := by
      ext i j; simp [matId, Matrix.one_apply]
    rw [this, Matrix.det_one]
  exact Int.eq_one_or_neg_one_of_mul_eq_one hd

theorem t_not_unimod : ¬ IsUnimodular 4 targetMat := by
  intro h
  rcases unimod_det _ h with h | h <;> rw [t_det] at h <;> norm_num at h

lemma matMul_id_left (n : ℕ) (A : Fin n → Fin n → Int) : matMul n (matId n) A = A := by
  funext i j
  simp only [matMul, finSum_eq, matId]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma matMul_id_right (n : ℕ) (A : Fin n → Fin n → Int) : matMul n A (matId n) = A := by
  funext i j
  simp only [matMul, finSum_eq, matId]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem bl_symm (r : ℕ) : IsSymmetric (r + 1) (blP2Mat r) := by
  intro i j
  by_cases h : i = j
  · subst h; rfl
  · simp [blP2Mat, h, Ne.symm h]

theorem bl_unimod (r : ℕ) : IsUnimodular (r + 1) (blP2Mat r) := by
  refine ⟨blP2Mat r, ?_, ?_⟩ <;>
  · funext i j
    simp only [matMul, finSum_eq, matId]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        by_cases h0 : i.val = 0 <;> simp [blP2Mat, h0]
      · simp [blP2Mat, hij]
    · intro b _ hb; simp [blP2Mat, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem bl_hodge (r : ℕ) : HasHodgeSignature (r + 1) (blP2Mat r) := by
  refine ⟨matId (r + 1), matId (r + 1), 1, fun i => if i.val = 0 then 1 else -1, one_ne_zero,
    ?_, ?_, ?_, ?_⟩
  · rw [matMul_id_left]; funext i j; simp [matScale]
  · rw [matMul_id_left]; funext i j; simp [matScale]
  · have ht : matTranspose (r + 1) (matId (r + 1)) = matId (r + 1) := by
      funext i j; simp [matTranspose, matId, eq_comm]
    rw [ht, matMul_id_left, matMul_id_right]
    funext i j
    by_cases h : i = j
    · subst h; simp [blP2Mat, matDiag]
    · simp [blP2Mat, matDiag, h]
  · intro i
    split_ifs with h <;> simp [h]

end OMA.P_mo_470476

open OMA.P_mo_470476 in
theorem OMA.solution : type_of% @OMA.S_mo_470476.main :=
  ⟨⟨t_symm, t_even, t_det, t_not_unimod, t_hodge, by decide, t_neg⟩,
    ⟨qcols, q_emb, by decide⟩,
    ⟨pcols, p_emb, by decide⟩,
    ⟨k3_symm, k3_even, k3_unimod, kcols, k_emb⟩,
    ⟨unimod_det, fun r => ⟨bl_symm r, bl_unimod r, bl_hodge r⟩⟩⟩
