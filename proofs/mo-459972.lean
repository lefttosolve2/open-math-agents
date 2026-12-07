import OMAStatements.S_mo_459972
namespace OMA.W_mo_459972

open Matrix

def al (N : ℕ) (r : Fin N × Fin N) : ℕ :=
  if r.1.val + 1 < N then (if N ≤ r.2.val + r.1.val + 1 then 1 else 0) else N - r.2.val

def be (N : ℕ) (r : Fin N × Fin N) : ℕ :=
  if r.2.val + 1 < N then (if N ≤ r.2.val + r.1.val + 1 then 1 else 0) else N - r.1.val

def nx {N : ℕ} (u : Fin N) : Fin N :=
  ⟨if u.val + 1 < N then u.val + 1 else 0, by have := u.isLt; split_ifs <;> omega⟩

def px {N : ℕ} (u : Fin N) : Fin N :=
  ⟨if u.val = 0 then N - 1 else u.val - 1, by have := u.isLt; split_ifs <;> omega⟩

theorem px_nx {N : ℕ} (u : Fin N) : px (nx u) = u := by
  have := u.isLt
  apply Fin.ext
  simp only [px, nx]
  split_ifs <;> first | omega | contradiction

def sg {N : ℕ} (r : Fin N × Fin N) : Fin N × Fin N := (nx r.1, r.2)
def ta {N : ℕ} (r : Fin N × Fin N) : Fin N × Fin N := (r.1, nx r.2)

theorem cocycle (N : ℕ) (r : Fin N × Fin N) :
    al N r + be N (sg r) = be N r + al N (ta r) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := r
  simp only [al, be, sg, ta, nx]
  split_ifs <;> omega

variable {A : Type} [CommRing A]

def X (N : ℕ) (p : A) : Matrix (Fin N × Fin N) (Fin N × Fin N) A :=
  Matrix.of fun r s => if sg r = s then p ^ al N r else 0

def Y (N : ℕ) (p : A) : Matrix (Fin N × Fin N) (Fin N × Fin N) A :=
  Matrix.of fun r s => if ta r = s then p ^ be N r else 0

theorem X_mulVec (N : ℕ) (p : A) (a : Fin N × Fin N → A) (r : Fin N × Fin N) :
    (X N p).mulVec a r = p ^ al N r * a (sg r) := by
  simp [X, Matrix.mulVec, dotProduct]

theorem Y_mulVec (N : ℕ) (p : A) (a : Fin N × Fin N → A) (r : Fin N × Fin N) :
    (Y N p).mulVec a r = p ^ be N r * a (ta r) := by
  simp [Y, Matrix.mulVec, dotProduct]

theorem comm (N : ℕ) (p : A) : Commute (X N p) (Y N p) := by
  show X N p * Y N p = Y N p * X N p
  ext r t
  simp only [Matrix.mul_apply, X, Y, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have h1 : ta (sg r) = sg (ta r) := rfl
  rw [h1]
  split_ifs
  · rw [← pow_add, ← pow_add, cocycle, add_comm]
  · simp

theorem hyp (N : ℕ) (p : A) (v : Fin N × Fin N → A) :
    ∃ a b : Fin N × Fin N → A, p ^ 1 • v = (X N p).mulVec a + (Y N p).mulVec b := by
  refine ⟨fun s => if (px s.1).val + 1 < N then p ^ (1 - al N (px s.1, s.2)) * v (px s.1, s.2) else 0,
    fun s => if s.1.val + 1 < N then 0 else v (s.1, px s.2), ?_⟩
  funext r
  obtain ⟨u, w⟩ := r
  simp only [Pi.add_apply, Pi.smul_apply, X_mulVec, Y_mulVec, sg, ta, px_nx, smul_eq_mul]
  by_cases h : u.val + 1 < N
  · have hal : al N (u, w) ≤ 1 := by
      simp only [al]; split_ifs <;> omega
    rw [if_pos h, if_pos h, ← mul_assoc, ← pow_add]
    have : al N (u, w) + (1 - al N (u, w)) = 1 := by omega
    rw [this]; simp
  · have hbe : be N (u, w) = 1 := by
      have := u.isLt; have := w.isLt
      simp only [be]; split_ifs <;> omega
    rw [if_neg h, if_neg h, hbe]; simp

theorem al_of {N : ℕ} (z r : Fin N × Fin N) (hz1 : z.1.val = 0) (hz2 : z.2.val = 0)
    (h : sg r = z) : al N r = N := by
  have h1 : (nx r.1).val = 0 := by rw [← hz1, ← h]; rfl
  have h2 : r.2.val = 0 := by rw [← hz2, ← h]; rfl
  simp only [nx] at h1
  simp only [al]
  (split_ifs at h1 ⊢; omega)

theorem be_of {N : ℕ} (z r : Fin N × Fin N) (hz1 : z.1.val = 0) (hz2 : z.2.val = 0)
    (h : ta r = z) : be N r = N := by
  have h1 : (nx r.2).val = 0 := by rw [← hz2, ← h]; rfl
  have h2 : r.1.val = 0 := by rw [← hz1, ← h]; rfl
  simp only [nx] at h1
  simp only [be]
  (split_ifs at h1 ⊢; omega)

theorem concl [IsDomain A] (p : A) (hp : Irreducible p) (m : ℕ)
    (z : Fin (m + 1) × Fin (m + 1)) (hz1 : z.1.val = 0) (hz2 : z.2.val = 0)
    (a b : Fin (m + 1) × Fin (m + 1) → A)
    (h : p ^ m • (Pi.single z 1 : Fin (m + 1) × Fin (m + 1) → A)
      = (X (m + 1) p).transpose.mulVec a + (Y (m + 1) p).transpose.mulVec b) : False := by
  have hX : (X (m + 1) p).transpose.mulVec a z
      = p ^ (m + 1) * ∑ r, (if sg r = z then a r else 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, X, Matrix.of_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs with hr
    · rw [al_of z r hz1 hz2 hr]
    · simp
  have hY : (Y (m + 1) p).transpose.mulVec b z
      = p ^ (m + 1) * ∑ r, (if ta r = z then b r else 0) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Y, Matrix.of_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs with hr
    · rw [be_of z r hz1 hz2 hr]
    · simp
  have h0 := congrFun h z
  rw [Pi.add_apply, hX, hY, ← mul_add, pow_succ, mul_assoc] at h0
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at h0
  have h1 := mul_left_cancel₀ (pow_ne_zero m hp.ne_zero) h0
  exact hp.not_isUnit (IsUnit.of_mul_eq_one _ h1.symm)

end OMA.W_mo_459972

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459972.main) := by
  intro h
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible ℤ_[2]
  obtain ⟨f, hf⟩ := h ℤ_[2] p hp
  obtain ⟨a, b, hab⟩ := hf 1 (Fin (f 1 + 1) × Fin (f 1 + 1))
    (OMA.W_mo_459972.X (f 1 + 1) p) (OMA.W_mo_459972.Y (f 1 + 1) p)
    (OMA.W_mo_459972.comm _ p) (OMA.W_mo_459972.hyp _ p) (Pi.single (0, 0) 1)
  exact OMA.W_mo_459972.concl p hp (f 1) (0, 0) rfl rfl a b hab
