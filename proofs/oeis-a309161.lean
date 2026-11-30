import OMAStatements.S_oeis_a309161

namespace OMA.S_oeis_a309161.Proof

open OMA.S_oeis_a309161

/-! ### 1. Elementary 2x2 integer matrices and Cayley-Hamilton -/

structure Mat where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Mat

lemma ext {X Y : Mat} (ha : X.a = Y.a) (hb : X.b = Y.b) (hc : X.c = Y.c) (hd : X.d = Y.d) :
    X = Y := by
  cases X; cases Y; simp_all

def I : Mat := ⟨1, 0, 0, 1⟩
def A1 : Mat := ⟨1, 1, 1, 2⟩
def B2 : Mat := ⟨1, 2, 2, 5⟩

def mul (M N : Mat) : Mat :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def det (M : Mat) : ℤ := M.a * M.d - M.b * M.c
def tr (M : Mat) : ℤ := M.a + M.d

lemma mul_assoc (X Y Z : Mat) : (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  cases X; cases Y; cases Z; simp only [mul, Mat.mk.injEq]; exact ⟨by ring, by ring, by ring, by ring⟩

lemma I_mul (X : Mat) : I.mul X = X := by
  cases X; simp [I, mul]

lemma mul_I (X : Mat) : X.mul I = X := by
  cases X; simp [I, mul]

lemma det_mul (X Y : Mat) : (X.mul Y).det = X.det * Y.det := by
  cases X; cases Y; simp only [mul, det]; ring

lemma mul_self_mul (P Q : Mat) (hP : P.det = 1) :
    (P.mul (P.mul Q)).a = P.tr * (P.mul Q).a - Q.a ∧
    (P.mul (P.mul Q)).b = P.tr * (P.mul Q).b - Q.b ∧
    (P.mul (P.mul Q)).c = P.tr * (P.mul Q).c - Q.c ∧
    (P.mul (P.mul Q)).d = P.tr * (P.mul Q).d - Q.d := by
  cases P with | mk pa pb pc pd =>
  cases Q with | mk qa qb qc qd =>
  simp only [det] at hP
  simp only [mul, tr]
  exact ⟨by linear_combination -qa * hP, by linear_combination -qb * hP,
         by linear_combination -qc * hP, by linear_combination -qd * hP⟩

lemma mul_mul_self (P Q : Mat) (hQ : Q.det = 1) :
    ((P.mul Q).mul Q).a = Q.tr * (P.mul Q).a - P.a ∧
    ((P.mul Q).mul Q).b = Q.tr * (P.mul Q).b - P.b ∧
    ((P.mul Q).mul Q).c = Q.tr * (P.mul Q).c - P.c ∧
    ((P.mul Q).mul Q).d = Q.tr * (P.mul Q).d - P.d := by
  cases P with | mk pa pb pc pd =>
  cases Q with | mk qa qb qc qd =>
  simp only [det] at hQ
  simp only [mul, tr]
  exact ⟨by linear_combination -pa * hQ, by linear_combination -pb * hQ,
         by linear_combination -pc * hQ, by linear_combination -pd * hQ⟩

lemma A1_mul_inj {X Y : Mat} (h : A1.mul X = A1.mul Y) : X = Y := by
  cases X; cases Y
  simp only [A1, mul, Mat.mk.injEq] at h
  refine Mat.ext ?_ ?_ ?_ ?_ <;> dsimp only <;> omega

lemma B2_mul_inj {X Y : Mat} (h : B2.mul X = B2.mul Y) : X = Y := by
  cases X; cases Y
  simp only [B2, mul, Mat.mk.injEq] at h
  refine Mat.ext ?_ ?_ ?_ ?_ <;> dsimp only <;> omega

end Mat

/-! ### 2. Free monoid `{A1, B2}*` -/

def eval : List Bool → Mat
  | [] => Mat.I
  | false :: xs => Mat.A1.mul (eval xs)
  | true :: xs => Mat.B2.mul (eval xs)

lemma eval_append (w₁ w₂ : List Bool) : eval (w₁ ++ w₂) = (eval w₁).mul (eval w₂) := by
  induction w₁ with
  | nil => simp [eval, Mat.I_mul]
  | cons b xs ih =>
    cases b <;> simp only [List.cons_append, eval, ih, Mat.mul_assoc]

lemma eval_bounds (w : List Bool) :
    1 ≤ (eval w).a ∧ 0 ≤ (eval w).b ∧ 0 ≤ (eval w).c ∧ 1 ≤ (eval w).d := by
  induction w with
  | nil => simp [eval, Mat.I]
  | cons b xs ih =>
    cases b <;> simp only [eval, Mat.A1, Mat.B2, Mat.mul] <;> omega

lemma eval_inj : Function.Injective eval := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons b ys =>
      have hb := eval_bounds ys
      cases b <;> simp only [eval, Mat.I, Mat.A1, Mat.B2, Mat.mul, Mat.mk.injEq] at h <;> omega
  | cons b₁ xs ih =>
    intro w₂ h
    cases w₂ with
    | nil =>
      have hb := eval_bounds xs
      cases b₁ <;> simp only [eval, Mat.I, Mat.A1, Mat.B2, Mat.mul, Mat.mk.injEq] at h <;> omega
    | cons b₂ ys =>
      have hx := eval_bounds xs
      have hy := eval_bounds ys
      cases b₁ <;> cases b₂
      · exact congr_arg (List.cons false) (ih (Mat.A1_mul_inj h))
      · simp only [eval, Mat.A1, Mat.B2, Mat.mul, Mat.mk.injEq] at h; omega
      · simp only [eval, Mat.A1, Mat.B2, Mat.mul, Mat.mk.injEq] at h; omega
      · exact congr_arg (List.cons true) (ih (Mat.B2_mul_inj h))

/-! ### 3. Cohn tree and Stern-Brocot path uniqueness -/

def cohnWordsFrom (u v : List Bool) : List Bool → List Bool × List Bool
  | [] => (u, v)
  | false :: π => cohnWordsFrom u (u ++ v) π
  | true :: π => cohnWordsFrom (u ++ v) v π

def cohnWords (π : List Bool) : List Bool × List Bool :=
  cohnWordsFrom [false] [true] π

lemma cohnWordsFrom_append (u v : List Bool) (π₁ π₂ : List Bool) :
    cohnWordsFrom u v (π₁ ++ π₂) =
      cohnWordsFrom (cohnWordsFrom u v π₁).1 (cohnWordsFrom u v π₁).2 π₂ := by
  induction π₁ generalizing u v with
  | nil => rfl
  | cons b π ih =>
    cases b <;> exact ih _ _

def sbMat : List Bool → Mat
  | [] => Mat.I
  | false :: π => (⟨1, 1, 0, 1⟩ : Mat).mul (sbMat π)
  | true :: π => (⟨1, 0, 1, 1⟩ : Mat).mul (sbMat π)

lemma sbMat_bounds (π : List Bool) :
    0 ≤ (sbMat π).a ∧ 0 ≤ (sbMat π).b ∧ 0 ≤ (sbMat π).c ∧ 0 ≤ (sbMat π).d ∧
    1 ≤ (sbMat π).a + (sbMat π).b ∧ 1 ≤ (sbMat π).c + (sbMat π).d := by
  induction π with
  | nil => simp [sbMat, Mat.I]
  | cons b π ih =>
    cases b <;> simp only [sbMat, Mat.mul] <;> omega

lemma sbMat_vec_inj {π₁ π₂ : List Bool}
    (ha : (sbMat π₁).a + (sbMat π₁).b = (sbMat π₂).a + (sbMat π₂).b)
    (hc : (sbMat π₁).c + (sbMat π₁).d = (sbMat π₂).c + (sbMat π₂).d) :
    π₁ = π₂ := by
  induction π₁ generalizing π₂ with
  | nil =>
    cases π₂ with
    | nil => rfl
    | cons b π₂ =>
      have h2 := sbMat_bounds π₂
      cases b <;> simp only [sbMat, Mat.I, Mat.mul] at ha hc <;> omega
  | cons b₁ π₁ ih =>
    cases π₂ with
    | nil =>
      have h1 := sbMat_bounds π₁
      cases b₁ <;> simp only [sbMat, Mat.I, Mat.mul] at ha hc <;> omega
    | cons b₂ π₂ =>
      have h1 := sbMat_bounds π₁
      have h2 := sbMat_bounds π₂
      cases b₁ <;> cases b₂
      · simp only [sbMat, Mat.mul] at ha hc
        exact congr_arg (List.cons false) (ih (by omega) (by omega))
      · simp only [sbMat, Mat.mul] at ha hc; omega
      · simp only [sbMat, Mat.mul] at ha hc; omega
      · simp only [sbMat, Mat.mul] at ha hc
        exact congr_arg (List.cons true) (ih (by omega) (by omega))

lemma cohnWordsFrom_counts (u v : List Bool) (π : List Bool) :
    let (u', v') := cohnWordsFrom u v π
    let M := sbMat π
    ((u'.count false : ℤ) = (u.count false : ℤ) * M.a + (v.count false : ℤ) * M.c ∧
     (v'.count false : ℤ) = (u.count false : ℤ) * M.b + (v.count false : ℤ) * M.d ∧
     (u'.count true : ℤ) = (u.count true : ℤ) * M.a + (v.count true : ℤ) * M.c ∧
     (v'.count true : ℤ) = (u.count true : ℤ) * M.b + (v.count true : ℤ) * M.d) := by
  induction π generalizing u v with
  | nil =>
    simp [cohnWordsFrom, sbMat, Mat.I]
  | cons b π ih =>
    cases b
    · have h := ih u (u ++ v)
      dsimp only [cohnWordsFrom, sbMat, Mat.mul]
      simp only [List.count_append, Nat.cast_add] at h
      rcases h with ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have h := ih (u ++ v) v
      dsimp only [cohnWordsFrom, sbMat, Mat.mul]
      simp only [List.count_append, Nat.cast_add] at h
      rcases h with ⟨h1, h2, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma cohnWords_prod_inj {π₁ π₂ : List Bool}
    (h : eval ((cohnWords π₁).1 ++ (cohnWords π₁).2) =
         eval ((cohnWords π₂).1 ++ (cohnWords π₂).2)) : π₁ = π₂ := by
  have hw := eval_inj h
  have hc1 := cohnWordsFrom_counts [false] [true] π₁
  have hc2 := cohnWordsFrom_counts [false] [true] π₂
  dsimp only [cohnWords] at hw hc1 hc2
  have hf : (((cohnWordsFrom [false] [true] π₁).1 ++ (cohnWordsFrom [false] [true] π₁).2).count false : ℤ) =
            (((cohnWordsFrom [false] [true] π₂).1 ++ (cohnWordsFrom [false] [true] π₂).2).count false : ℤ) := by
    rw [hw]
  have ht : (((cohnWordsFrom [false] [true] π₁).1 ++ (cohnWordsFrom [false] [true] π₁).2).count true : ℤ) =
            (((cohnWordsFrom [false] [true] π₂).1 ++ (cohnWordsFrom [false] [true] π₂).2).count true : ℤ) := by
    rw [hw]
  simp only [List.count_append, Nat.cast_add] at hf ht
  have hc1' : ((cohnWordsFrom [false] [true] π₁).1.count false : ℤ) = (sbMat π₁).a ∧
      ((cohnWordsFrom [false] [true] π₁).2.count false : ℤ) = (sbMat π₁).b ∧
      ((cohnWordsFrom [false] [true] π₁).1.count true : ℤ) = (sbMat π₁).c ∧
      ((cohnWordsFrom [false] [true] π₁).2.count true : ℤ) = (sbMat π₁).d := by
    simpa using hc1
  have hc2' : ((cohnWordsFrom [false] [true] π₂).1.count false : ℤ) = (sbMat π₂).a ∧
      ((cohnWordsFrom [false] [true] π₂).2.count false : ℤ) = (sbMat π₂).b ∧
      ((cohnWordsFrom [false] [true] π₂).1.count true : ℤ) = (sbMat π₂).c ∧
      ((cohnWordsFrom [false] [true] π₂).2.count true : ℤ) = (sbMat π₂).d := by
    simpa using hc2
  exact sbMat_vec_inj (by linarith) (by linarith)

/-! ### 4. Cohn invariants along the tree -/

def CohnInv (P Q : Mat) : Prop :=
  P.det = 1 ∧ Q.det = 1 ∧
  P.tr = 3 * P.c ∧ Q.tr = 3 * Q.c ∧ (P.mul Q).tr = 3 * (P.mul Q).c ∧
  1 ≤ P.c ∧ 1 ≤ Q.c ∧ P.c ≤ (P.mul Q).c ∧ Q.c ≤ (P.mul Q).c ∧
  0 ≤ 2 * P.a - P.c ∧ 0 ≤ 2 * Q.a - Q.c ∧ 1 ≤ 2 * (P.mul Q).a - (P.mul Q).c ∧
  2 * P.a - P.c ≤ 2 * (P.mul Q).a - (P.mul Q).c ∧
  2 * Q.a - Q.c ≤ 2 * (P.mul Q).a - (P.mul Q).c ∧
  0 ≤ P.c - P.a ∧ 0 ≤ Q.c - Q.a ∧ 1 ≤ (P.mul Q).c - (P.mul Q).a ∧
  P.c - P.a ≤ (P.mul Q).c - (P.mul Q).a ∧
  Q.c - Q.a ≤ (P.mul Q).c - (P.mul Q).a

lemma cohnInv_root : CohnInv Mat.A1 Mat.B2 := by
  simp [CohnInv, Mat.A1, Mat.B2, Mat.mul, Mat.det, Mat.tr]

lemma cohnInv_left {P Q : Mat} (h : CohnInv P Q) : CohnInv P (P.mul Q) := by
  rcases h with ⟨hdP, hdQ, htP, htQ, htPQ, hcP, hcQ, hcP_le, hcQ_le,
    hfP, hfQ, hfPQ, hfP_le, hfQ_le, hgP, hgQ, hgPQ, hgP_le, hgQ_le⟩
  rcases Mat.mul_self_mul P Q hdP with ⟨ha, _, hc, hd⟩
  have hdPQ : (P.mul Q).det = 1 := by rw [Mat.det_mul, hdP, hdQ, mul_one]
  have htr : (P.mul (P.mul Q)).tr = 3 * (P.mul (P.mul Q)).c := by
    simp only [Mat.tr] at htQ htPQ ⊢; rw [ha, hd, hc]; linear_combination P.tr * htPQ - htQ
  have hP3 : 3 ≤ P.tr := by omega
  have hc_new : (P.mul Q).c ≤ (P.mul (P.mul Q)).c := by rw [hc]; nlinarith
  have hf_new : 2 * (P.mul (P.mul Q)).a - (P.mul (P.mul Q)).c =
      P.tr * (2 * (P.mul Q).a - (P.mul Q).c) - (2 * Q.a - Q.c) := by rw [ha, hc]; ring
  have hg_new : (P.mul (P.mul Q)).c - (P.mul (P.mul Q)).a =
      P.tr * ((P.mul Q).c - (P.mul Q).a) - (Q.c - Q.a) := by rw [ha, hc]; ring
  refine ⟨hdP, hdPQ, htP, htPQ, htr, hcP, by omega, by omega, hc_new,
    hfP, by omega, by nlinarith, by nlinarith, by nlinarith,
    hgP, by omega, by nlinarith, by nlinarith, by nlinarith⟩

lemma cohnInv_right {P Q : Mat} (h : CohnInv P Q) : CohnInv (P.mul Q) Q := by
  rcases h with ⟨hdP, hdQ, htP, htQ, htPQ, hcP, hcQ, hcP_le, hcQ_le,
    hfP, hfQ, hfPQ, hfP_le, hfQ_le, hgP, hgQ, hgPQ, hgP_le, hgQ_le⟩
  rcases Mat.mul_mul_self P Q hdQ with ⟨ha, _, hc, hd⟩
  have hdPQ : (P.mul Q).det = 1 := by rw [Mat.det_mul, hdP, hdQ, mul_one]
  have htr : ((P.mul Q).mul Q).tr = 3 * ((P.mul Q).mul Q).c := by
    simp only [Mat.tr] at htP htPQ ⊢; rw [ha, hd, hc]; linear_combination Q.tr * htPQ - htP
  have hQ3 : 3 ≤ Q.tr := by omega
  have hc_new : (P.mul Q).c ≤ ((P.mul Q).mul Q).c := by rw [hc]; nlinarith
  have hf_new : 2 * ((P.mul Q).mul Q).a - ((P.mul Q).mul Q).c =
      Q.tr * (2 * (P.mul Q).a - (P.mul Q).c) - (2 * P.a - P.c) := by rw [ha, hc]; ring
  have hg_new : ((P.mul Q).mul Q).c - ((P.mul Q).mul Q).a =
      Q.tr * ((P.mul Q).c - (P.mul Q).a) - (P.c - P.a) := by rw [ha, hc]; ring
  refine ⟨hdPQ, hdQ, htPQ, htQ, htr, by omega, hcQ, hc_new, by omega,
    by omega, hfQ, by nlinarith, by nlinarith, by nlinarith,
    by omega, hgQ, by nlinarith, by nlinarith, by nlinarith⟩

lemma cohnInv_wordsFrom (u v : List Bool) (π : List Bool) (h : CohnInv (eval u) (eval v)) :
    CohnInv (eval (cohnWordsFrom u v π).1) (eval (cohnWordsFrom u v π).2) := by
  induction π generalizing u v with
  | nil => exact h
  | cons b π ih =>
    cases b
    · exact ih u (u ++ v) (by rw [eval_append]; exact cohnInv_left h)
    · exact ih (u ++ v) v (by rw [eval_append]; exact cohnInv_right h)

lemma cohnInv_words (π : List Bool) :
    CohnInv (eval (cohnWords π).1) (eval (cohnWords π).2) :=
  cohnInv_wordsFrom [false] [true] π (by simpa [eval, Mat.mul_I] using cohnInv_root)

/-! ### 5. Markoff descent and surjectivity of the Cohn tree -/

lemma no_markoff_scaled (d : ℕ) (hd : 2 ≤ d) :
    ∀ s a b c : ℕ, a + b + c = s → 0 < a → a ≤ b → b ≤ c →
      a ^ 2 + b ^ 2 + c ^ 2 ≠ 3 * d * a * b * c := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b c hs ha hab hbc heq
    have hlt_fb : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 < 3 * (d : ℤ) * a * b ^ 2 := by
      have : (a : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 := by nlinarith
      have : (b : ℤ) ^ 2 ≤ (a : ℤ) * (b : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hc_gt_b : b < c := by
      by_contra hle
      have hcb : c = b := by omega
      rw [hcb] at heq
      have : (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 = 3 * (d : ℤ) * a * b ^ 2 := by
        have h1 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (b : ℤ) ^ 2 = 3 * (d : ℤ) * a * b * b := by exact_mod_cast heq
        linarith
      linarith
    have h3ab : c < 3 * d * a * b := by
      have : c ^ 2 < 3 * d * a * b * c := by nlinarith
      nlinarith
    set c' := 3 * d * a * b - c
    have hcc' : c * c' = a ^ 2 + b ^ 2 := by
      have : (c : ℤ) * ((3 * d * a * b : ℤ) - c) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
        have h1 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (d : ℤ) * a * b * c := by exact_mod_cast heq
        linarith
      have h2 : ((c * c' : ℕ) : ℤ) = (c : ℤ) * ((3 * d * a * b : ℤ) - c) := by
        simp only [c', Nat.cast_mul, Nat.cast_sub (le_of_lt h3ab)]; push_cast; ring
      exact_mod_cast (h2.trans this)
    have hc'_pos : 0 < c' := by nlinarith
    have hc'_lt_b : c' < b := by
      have hprod : ((b : ℤ) - c) * ((b : ℤ) - c') = (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - 3 * (d : ℤ) * a * b ^ 2 := by
        have h1 : (c : ℤ) + (c' : ℤ) = 3 * (d : ℤ) * a * b := by
          dsimp only [c']; rw [Nat.cast_sub (le_of_lt h3ab)]; push_cast; ring
        have h2 : (c : ℤ) * (c' : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hcc'
        nlinarith
      have hneg : ((b : ℤ) - c) * ((b : ℤ) - c') < 0 := by linarith
      nlinarith
    have heq' : a ^ 2 + c' ^ 2 + b ^ 2 = 3 * d * a * c' * b := by
      have h1 : (c : ℤ) + (c' : ℤ) = 3 * (d : ℤ) * a * b := by
        dsimp only [c']; rw [Nat.cast_sub (le_of_lt h3ab)]; push_cast; ring
      have h2 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (d : ℤ) * a * b * c := by exact_mod_cast heq
      have : (a : ℤ) ^ 2 + (c' : ℤ) ^ 2 + (b : ℤ) ^ 2 = 3 * (d : ℤ) * a * c' * b := by nlinarith
      exact_mod_cast this
    by_cases hac : a ≤ c'
    · exact ih (a + c' + b) (by omega) a c' b rfl ha hac (le_of_lt hc'_lt_b) heq'
    · exact ih (c' + a + b) (by omega) c' a b rfl hc'_pos (by omega) hab (by linarith)

lemma strict_of_markoff_ge5 {p q c : ℕ} (h : IsOrderedMarkoffTriple p q c) (hc5 : 5 ≤ c) :
    p < q ∧ q < c := by
  rcases h with ⟨hp, hpq, hqc, heq⟩
  constructor
  · by_contra hge
    have hpeq : p = q := by omega
    rw [← hpeq] at heq hqc
    have hdiv : p ∣ c := by
      have hsub : p ^ 2 * (3 * c - 2) = c ^ 2 := by
        have h1 : p ^ 2 * (3 * c - 2) + 2 * p ^ 2 = p ^ 2 * (3 * c) := by
          have : 3 * c - 2 + 2 = 3 * c := by omega
          calc p ^ 2 * (3 * c - 2) + 2 * p ^ 2 = p ^ 2 * (3 * c - 2 + 2) := by ring
            _ = p ^ 2 * (3 * c) := by rw [this]
        nlinarith
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp ⟨3 * c - 2, hsub.symm⟩
    rcases hdiv with ⟨k, rfl⟩
    by_cases hp1 : p = 1
    · subst hp1; nlinarith
    · have hk1 : 1 ≤ k := by nlinarith
      have hsc : 1 ^ 2 + 1 ^ 2 + k ^ 2 = 3 * p * 1 * 1 * k := by
        have : p ^ 2 * (1 ^ 2 + 1 ^ 2 + k ^ 2) = p ^ 2 * (3 * p * 1 * 1 * k) := by nlinarith
        exact Nat.eq_of_mul_eq_mul_left (by positivity) this
      exact no_markoff_scaled p (by omega) (1 + 1 + k) 1 1 k rfl (by omega) le_rfl hk1 hsc
  · by_contra hge
    have hqeq : q = c := by omega
    rw [hqeq] at heq hpq
    have hdiv : c ∣ p := by
      have hsub : c ^ 2 * (3 * p - 2) = p ^ 2 := by
        have h1 : c ^ 2 * (3 * p - 2) + 2 * c ^ 2 = c ^ 2 * (3 * p) := by
          have : 3 * p - 2 + 2 = 3 * p := by omega
          calc c ^ 2 * (3 * p - 2) + 2 * c ^ 2 = c ^ 2 * (3 * p - 2 + 2) := by ring
            _ = c ^ 2 * (3 * p) := by rw [this]
        nlinarith
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp ⟨3 * p - 2, hsub.symm⟩
    rcases hdiv with ⟨k, hpk⟩
    have hk0 : k = 0 := by
      have : c * k ≤ c := by omega
      have hkle1 : k ≤ 1 := by nlinarith
      interval_cases k
      · rfl
      · simp at hpk; subst hpk; nlinarith
    subst hk0; omega

lemma markoff_ge5_of_ge3 {p q c : ℕ} (h : IsOrderedMarkoffTriple p q c) (hc3 : 3 ≤ c) :
    5 ≤ c := by
  rcases h with ⟨hp, hpq, hqc, heq⟩
  by_contra hlt
  interval_cases c <;> interval_cases q <;> interval_cases p <;> omega

lemma exists_cohn_of_markoff :
    ∀ s p q c : ℕ, p + q + c = s → IsOrderedMarkoffTriple p q c → 5 ≤ c →
      ∃ π : List Bool,
        let P := eval (cohnWords π).1
        let Q := eval (cohnWords π).2
        ((P.c = p ∧ Q.c = q) ∨ (P.c = q ∧ Q.c = p)) ∧ (P.mul Q).c = c := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro p q c hs hm hc5
    have ⟨hpq, hqc⟩ := strict_of_markoff_ge5 hm hc5
    rcases hm with ⟨hp, _, _, heq⟩
    by_cases hq2 : q = 2
    · subst hq2
      have hp1 : p = 1 := by omega
      subst hp1
      have hc_eq : c = 5 := by nlinarith
      subst hc_eq
      exact ⟨[], Or.inl ⟨rfl, rfl⟩, rfl⟩
    · have hq3 : 3 ≤ q := by omega
      have h3pq : c < 3 * p * q := by nlinarith
      set c' := 3 * p * q - c
      have hcc' : c * c' = p ^ 2 + q ^ 2 := by
        have h1 : (c : ℤ) * ((3 * p * q : ℤ) - c) = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 := by
          have : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (p : ℤ) * q * c := by exact_mod_cast heq
          linarith
        have h2 : ((c * c' : ℕ) : ℤ) = (c : ℤ) * ((3 * p * q : ℤ) - c) := by
          simp only [c', Nat.cast_mul, Nat.cast_sub (le_of_lt h3pq)]; push_cast; ring
        exact_mod_cast (h2.trans h1)
      have hc'_pos : 0 < c' := by nlinarith
      have hc'_lt_q : c' < q := by
        have hfb : (p : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 < 3 * (p : ℤ) * (q : ℤ) ^ 2 := by
          have hq3z : (3 : ℤ) ≤ q := by exact_mod_cast hq3
          by_cases hp1 : p = 1
          · subst hp1; push_cast; nlinarith
          · have hp2z : (2 : ℤ) ≤ p := by omega
            have hpqz : (p : ℤ) < q := by exact_mod_cast hpq
            nlinarith
        have hprod : ((q : ℤ) - c) * ((q : ℤ) - c') = (p : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 - 3 * (p : ℤ) * (q : ℤ) ^ 2 := by
          have h1 : (c : ℤ) + (c' : ℤ) = 3 * (p : ℤ) * q := by
            dsimp only [c']; rw [Nat.cast_sub (le_of_lt h3pq)]; push_cast; ring
          have h2 : (c : ℤ) * (c' : ℤ) = (p : ℤ) ^ 2 + (q : ℤ) ^ 2 := by exact_mod_cast hcc'
          nlinarith
        nlinarith
      have heq' : p ^ 2 + c' ^ 2 + q ^ 2 = 3 * p * c' * q := by
        have h1 : (c : ℤ) + (c' : ℤ) = 3 * (p : ℤ) * q := by
          dsimp only [c']; rw [Nat.cast_sub (le_of_lt h3pq)]; push_cast; ring
        have h2 : (p : ℤ) ^ 2 + (q : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (p : ℤ) * q * c := by exact_mod_cast heq
        have : (p : ℤ) ^ 2 + (c' : ℤ) ^ 2 + (q : ℤ) ^ 2 = 3 * (p : ℤ) * c' * q := by nlinarith
        exact_mod_cast this
      have hsub : IsOrderedMarkoffTriple (min p c') (max p c') q := by
        refine ⟨by omega, min_le_max, by omega, ?_⟩
        rcases le_total p c' with hle | hle
        · simp only [min_eq_left hle, max_eq_right hle]; exact heq'
        · simp only [min_eq_right hle, max_eq_left hle]; linarith
      have hq5 : 5 ≤ q := markoff_ge5_of_ge3 hsub hq3
      have hsum_lt : min p c' + max p c' + q < s := by omega
      rcases ih (min p c' + max p c' + q) hsum_lt (min p c') (max p c') q rfl hsub hq5 with ⟨π₀, hPQ₀, hC₀⟩
      set P₀ := eval (cohnWords π₀).1
      set Q₀ := eval (cohnWords π₀).2
      have hinv₀ : CohnInv P₀ Q₀ := cohnInv_words π₀
      have hpair : (P₀.c = p ∧ Q₀.c = c') ∨ (P₀.c = c' ∧ Q₀.c = p) := by
        rcases le_total p c' with hle | hle
        · simp only [min_eq_left hle, max_eq_right hle] at hPQ₀; exact hPQ₀
        · simp only [min_eq_right hle, max_eq_left hle] at hPQ₀; tauto
      have hcc_int : (c : ℤ) = 3 * (p : ℤ) * q - (c' : ℤ) := by
        dsimp only [c']; rw [Nat.cast_sub (le_of_lt h3pq)]; push_cast; ring
      rcases hpair with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
      · refine ⟨π₀ ++ [false], ?_, ?_⟩
        · dsimp only [cohnWords]
          rw [cohnWordsFrom_append]
          dsimp only [cohnWordsFrom]
          rw [eval_append]
          exact Or.inl ⟨hP, hC₀⟩
        · dsimp only [cohnWords]
          rw [cohnWordsFrom_append]
          dsimp only [cohnWordsFrom]
          rw [eval_append]
          change (P₀.mul (P₀.mul Q₀)).c = c
          have hCH := (Mat.mul_self_mul P₀ Q₀ hinv₀.1).2.2.1
          have htrP : P₀.tr = 3 * P₀.c := hinv₀.2.2.1
          rw [hCH, htrP, hP, hQ, hC₀]; linarith
      · refine ⟨π₀ ++ [true], ?_, ?_⟩
        · dsimp only [cohnWords]
          rw [cohnWordsFrom_append]
          dsimp only [cohnWordsFrom]
          rw [eval_append]
          exact Or.inr ⟨hC₀, hQ⟩
        · dsimp only [cohnWords]
          rw [cohnWordsFrom_append]
          dsimp only [cohnWordsFrom]
          rw [eval_append]
          change ((P₀.mul Q₀).mul Q₀).c = c
          have hCH := (Mat.mul_mul_self P₀ Q₀ hinv₀.2.1).2.2.1
          have htrQ : Q₀.tr = 3 * Q₀.c := hinv₀.2.2.2.1
          rw [hCH, htrQ, hP, hQ, hC₀]; linarith

/-! ### 6. Lower bound `3 ≤ m n` for `3 ≤ n` -/

lemma isMarkoffNumber_infinite : Set.Infinite {k : ℕ | IsMarkoffNumber k} := by
  have hex : ∀ N : ℕ, ∃ a b : ℕ, N < b ∧ IsOrderedMarkoffTriple 1 a b := by
    intro N
    induction N with
    | zero => exact ⟨1, 2, by omega, by simp [IsOrderedMarkoffTriple]⟩
    | succ N ih =>
      rcases ih with ⟨a, b, hb, h1, ha, hab, heq⟩
      refine ⟨b, 3 * b - a, by omega, by omega, by omega, by omega, ?_⟩
      have h1z : (1 : ℤ) ^ 2 + (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 3 * 1 * a * b := by exact_mod_cast heq
      have h2z : ((3 * b - a : ℕ) : ℤ) = 3 * (b : ℤ) - a := by omega
      have : (1 : ℤ) ^ 2 + (b : ℤ) ^ 2 + ((3 * b - a : ℕ) : ℤ) ^ 2 =
             3 * 1 * (b : ℤ) * ((3 * b - a : ℕ) : ℤ) := by rw [h2z]; nlinarith
      exact_mod_cast this
  refine Set.infinite_of_forall_exists_gt (fun N => ?_)
  rcases hex N with ⟨a, b, hb, hm⟩
  exact ⟨b, ⟨1, a, b, hm, Or.inr (Or.inr rfl)⟩, hb⟩

lemma m_ge_three {n : ℕ} (hn : 3 ≤ n) : 3 ≤ m n := by
  classical
  have hinf := isMarkoffNumber_infinite
  have hm0 : Nat.nth IsMarkoffNumber 0 = 1 := by
    rw [Nat.nth_zero]
    have h1 : IsMarkoffNumber 1 := ⟨1, 1, 1, by simp [IsOrderedMarkoffTriple], Or.inl rfl⟩
    apply le_antisymm
    · exact Nat.sInf_le h1
    · exact le_csInf ⟨1, h1⟩ (fun k hk => by
        rcases hk with ⟨a, b, c, ⟨ha, hab, hbc, _⟩, rfl | rfl | rfl⟩ <;> omega)
  have hm1 : Nat.nth IsMarkoffNumber 1 = 2 := by
    have hlt01 : Nat.nth IsMarkoffNumber 0 < Nat.nth IsMarkoffNumber 1 :=
      Nat.nth_strictMono hinf (by omega : 0 < 1)
    have h2 : IsMarkoffNumber 2 := ⟨1, 1, 2, by simp [IsOrderedMarkoffTriple], Or.inr (Or.inr rfl)⟩
    have hle : Nat.nth IsMarkoffNumber 1 ≤ 2 := by
      by_contra hgt
      have hidx := Nat.nth_count h2
      have hcnt : Nat.count IsMarkoffNumber 2 < 1 := by
        by_contra hge
        have := Nat.nth_monotone hinf (show 1 ≤ Nat.count IsMarkoffNumber 2 by omega)
        change Nat.nth IsMarkoffNumber 1 ≤ Nat.nth IsMarkoffNumber (Nat.count IsMarkoffNumber 2) at this
        rw [hidx] at this; omega
      have hcnt0 : Nat.count IsMarkoffNumber 2 = 0 := by omega
      rw [hcnt0, hm0] at hidx; omega
    omega
  have hlt12 : Nat.nth IsMarkoffNumber 1 < Nat.nth IsMarkoffNumber (n - 1) :=
    Nat.nth_strictMono hinf (by omega : 1 < n - 1)
  unfold m
  omega

/-! ### 7. Main theorem (Aigner Corollary 3.17) -/

lemma cohn_root_spec {π : List Bool} {c : ℕ} (hc : (eval (cohnWords π).1 |>.mul (eval (cohnWords π).2)).c = c) :
    let C := (eval (cohnWords π).1).mul (eval (cohnWords π).2)
    let t := (C.c - C.a).toNat
    1 ≤ t ∧ t ≤ c / 2 ∧ c ∣ t ^ 2 + 1 := by
  have hinv := cohnInv_words π
  set P := eval (cohnWords π).1
  set Q := eval (cohnWords π).2
  set C := P.mul Q
  have hdC : C.det = 1 := by rw [Mat.det_mul, hinv.1, hinv.2.1, mul_one]
  have htrC : C.a + C.d = 3 * C.c := hinv.2.2.2.2.1
  have hfC : 1 ≤ 2 * C.a - C.c := hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hgC : 1 ≤ C.c - C.a := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set t := (C.c - C.a).toNat
  have ht_coe : (t : ℤ) = C.c - C.a := Int.toNat_of_nonneg (by omega)
  refine ⟨by omega, by omega, ?_⟩
  have hdiv_int : (c : ℤ) ∣ (t : ℤ) ^ 2 + 1 := by
    refine ⟨(c : ℤ) - 2 * C.a + 3 * C.a - C.b, ?_⟩
    simp only [Mat.det] at hdC
    rw [ht_coe, ← hc]
    nlinarith
  exact_mod_cast hdiv_int

theorem main_proof : ∀ n : ℕ, 3 ≤ n → HasUniqueRoot n → UniqueTriple n := by
  intro n hn huniq p q p' q' hm hm'
  have hc3 : 3 ≤ m n := m_ge_three hn
  have hc5 : 5 ≤ m n := markoff_ge5_of_ge3 hm hc3
  rcases exists_cohn_of_markoff (p + q + m n) p q (m n) rfl hm hc5 with ⟨π₁, hPQ₁, hC₁⟩
  rcases exists_cohn_of_markoff (p' + q' + m n) p' q' (m n) rfl hm' hc5 with ⟨π₂, hPQ₂, hC₂⟩
  set P₁ := eval (cohnWords π₁).1
  set Q₁ := eval (cohnWords π₁).2
  set C₁ := P₁.mul Q₁
  set P₂ := eval (cohnWords π₂).1
  set Q₂ := eval (cohnWords π₂).2
  set C₂ := P₂.mul Q₂
  have hinv₁ := cohnInv_words π₁
  have hinv₂ := cohnInv_words π₂
  have hr₁ := cohn_root_spec hC₁
  have hr₂ := cohn_root_spec hC₂
  rcases huniq with ⟨t₀, _, ht₀⟩
  have ht_eq : (C₁.c - C₁.a).toNat = (C₂.c - C₂.a).toNat := (ht₀ _ hr₁).trans (ht₀ _ hr₂).symm
  have ha_eq : C₁.a = C₂.a := by
    have hg1 : 1 ≤ C₁.c - C₁.a := hinv₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hg2 : 1 ≤ C₂.c - C₂.a := hinv₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 : (((C₁.c - C₁.a).toNat : ℕ) : ℤ) = C₁.c - C₁.a := Int.toNat_of_nonneg (by omega)
    have h2 : (((C₂.c - C₂.a).toNat : ℕ) : ℤ) = C₂.c - C₂.a := Int.toNat_of_nonneg (by omega)
    omega
  have hd_eq : C₁.d = C₂.d := by
    have ht1 : C₁.a + C₁.d = 3 * C₁.c := hinv₁.2.2.2.2.1
    have ht2 : C₂.a + C₂.d = 3 * C₂.c := hinv₂.2.2.2.2.1
    omega
  have hb_eq : C₁.b = C₂.b := by
    have hd1 : C₁.det = 1 := by rw [Mat.det_mul, hinv₁.1, hinv₁.2.1, mul_one]
    have hd2 : C₂.det = 1 := by rw [Mat.det_mul, hinv₂.1, hinv₂.2.1, mul_one]
    simp only [Mat.det] at hd1 hd2
    have hcc : C₁.c = C₂.c := hC₁.trans hC₂.symm
    have hmul : C₁.b * C₂.c = C₂.b * C₂.c := by rw [ha_eq, hd_eq, hcc] at hd1; linarith
    exact mul_right_cancel₀ (by omega : C₂.c ≠ 0) hmul
  have hC_eq : C₁ = C₂ := Mat.ext ha_eq hb_eq (hC₁.trans hC₂.symm) hd_eq
  have hπ_eq : π₁ = π₂ := cohnWords_prod_inj (by rw [eval_append, eval_append]; exact hC_eq)
  have hP_eq : P₁ = P₂ := by simp only [P₁, P₂, hπ_eq]
  have hQ_eq : Q₁ = Q₂ := by simp only [Q₁, Q₂, hπ_eq]
  have hpq1 : p ≤ q := hm.2.1
  have hpq2 : p' ≤ q' := hm'.2.1
  rcases hPQ₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hPQ₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    (rw [hP_eq] at h1; rw [hQ_eq] at h2; omega)

end OMA.S_oeis_a309161.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a309161.main :=
  OMA.S_oeis_a309161.Proof.main_proof
