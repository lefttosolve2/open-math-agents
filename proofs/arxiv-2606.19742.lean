import OMAStatements.S_arxiv_2606_19742
namespace Proof_S_arxiv_2606_19742

open OMA.S_arxiv_2606_19742
open scoped BigOperators

variable {n : ℕ}

abbrev Cube (n : ℕ) := Finset (Fin n) → ℝ

noncomputable def q0 (s : Finset (Fin n)) (v : Fin n) : ℝ :=
  (-1) ^ (s.filter (· < v)).card

lemma q1 (s : Finset (Fin n)) (v : Fin n) : q0 s v ^ 2 = 1 := by
  unfold q0
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

lemma q2 {s : Finset (Fin n)} {v w : Fin n} (hw : w ∉ s) :
    q0 (insert w s) v = (if w < v then -1 else 1) * q0 s v := by
  classical
  by_cases h : w < v
  · rw [q0, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem]
    · simp [q0, h, pow_succ, mul_comm]
    · exact fun hm => hw (Finset.mem_filter.mp hm).1
  · simp [q0, Finset.filter_insert, h]

noncomputable def wedge (v : Fin n) (f : Cube n) (s : Finset (Fin n)) : ℝ :=
  if v ∈ s then q0 (s.erase v) v * f (s.erase v) else 0

noncomputable def q3 (v : Fin n) (f : Cube n) (s : Finset (Fin n)) : ℝ :=
  if v ∈ s then 0 else q0 s v * f (insert v s)

noncomputable def q4 (f : Cube n) (s : Finset (Fin n)) : ℝ :=
  ∑ v, wedge v f s

noncomputable def down (f : Cube n) (s : Finset (Fin n)) : ℝ :=
  ∑ v, q3 v f s

lemma q5 (v w : Fin n) (f : Cube n) (s : Finset (Fin n)) :
    wedge w (q3 v f) s + q3 v (wedge w f) s = if v = w then f s else 0 := by
  classical
  by_cases hvw : v = w
  · subst w
    by_cases hv : v ∈ s
    · simp [wedge, q3, hv, Finset.insert_erase hv, ← mul_assoc, ← pow_two,
        q1]
    · simp [wedge, q3, hv, Finset.erase_insert hv, ← mul_assoc, ← pow_two,
        q1]
  · rw [if_neg hvw]
    by_cases hv : v ∈ s
    · simp [wedge, q3, hv, hvw]
    by_cases hw : w ∈ s
    · have hve : v ∉ s.erase w := fun h => hv (Finset.mem_of_mem_erase h)
      have hwe : w ∉ s.erase w := Finset.notMem_erase _ _
      have hw' : w ∈ insert v s := Finset.mem_insert_of_mem hw
      have he : (insert v s).erase w = insert v (s.erase w) := by
        rw [Finset.erase_insert_of_ne hvw]
      simp only [wedge, q3, hw, hv, hve, hw', if_true, if_false, he]
      have h₁ := q2 (v := v) hwe
      rw [Finset.insert_erase hw] at h₁
      rw [h₁, q2 (v := w) hve]
      rcases lt_or_gt_of_ne hvw with h | h
      · simp only [if_pos h, if_neg (not_lt_of_gt h)]
        ring
      · simp only [if_pos h, if_neg (not_lt_of_gt h)]
        ring
    · simp [wedge, q3, hv, hw, Ne.symm hvw]

lemma q6 (v : Fin n) (f : Cube n) (s : Finset (Fin n)) :
    q4 (q3 v f) s + q3 v (q4 f) s = f s := by
  classical
  have h : q3 v (q4 f) s = ∑ w, q3 v (wedge w f) s := by
    by_cases hv : v ∈ s <;> simp [q3, hv, q4, Finset.mul_sum]
  rw [q4, h, ← Finset.sum_add_distrib]
  simp [q5]

lemma q7 (f : Cube n) (s : Finset (Fin n)) :
    down (q4 f) s + q4 (down f) s = (n : ℝ) * f s := by
  classical
  have h (w : Fin n) : wedge w (down f) s = ∑ v, wedge w (q3 v f) s := by
    by_cases hw : w ∈ s <;> simp [wedge, hw, down, Finset.mul_sum]
  rw [down, q4]
  simp_rw [h]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  change (∑ v, (q3 v (q4 f) s + q4 (q3 v f) s)) = _
  simp_rw [add_comm (q3 _ (q4 _) _), q6]
  simp [nsmul_eq_mul]

lemma q8 (v : Fin n) (F : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ s ∈ Finset.univ.filter (v ∈ ·), F (s.erase v) s =
      ∑ s ∈ Finset.univ.filter (v ∉ ·), F s (insert v s) := by
  classical
  apply Finset.sum_bij (fun s _ => s.erase v)
  · intro s hs
    simp
  · intro s hs t ht he
    have hs' : v ∈ s := by simpa using hs
    have ht' : v ∈ t := by simpa using ht
    rw [← Finset.insert_erase hs', ← Finset.insert_erase ht', he]
  · intro s hs
    have hs' : v ∉ s := by simpa using hs
    exact ⟨insert v s, by simp, Finset.erase_insert hs'⟩
  · intro s hs
    have hs' : v ∈ s := by simpa using hs
    rw [Finset.insert_erase hs']

noncomputable def q9 (f g : Cube n) : ℝ := ∑ s, f s * g s

noncomputable def qa (f : Cube n) : ℝ := ∑ s, f s ^ 2

lemma qb (v : Fin n) (f g : Cube n) :
    q9 (wedge v f) g = q9 f (q3 v g) := by
  classical
  have h := q8 v (fun s t => f s * (q0 s v * g t))
  rw [Finset.sum_filter, Finset.sum_filter] at h
  simpa only [q9, wedge, q3, ite_mul, mul_ite, zero_mul, mul_zero,
    mul_assoc, mul_left_comm, ite_not] using h

lemma qc (f g : Cube n) :
    q9 (q4 f) g = q9 f (down g) := by
  simp only [q9, q4, down, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ v, q9 (wedge v f) g) = _
  simp_rw [qb, q9]
  rw [Finset.sum_comm]

lemma qd (f : Cube n) : 0 ≤ qa f :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma qe (f : Cube n) :
    qa (q4 f) + qa (down f) = (n : ℝ) * qa f := by
  have h₁ : qa (q4 f) = q9 f (down (q4 f)) := by
    rw [← qc]
    simp [qa, q9, pow_two]
  have h₂ : qa (down f) = q9 f (q4 (down f)) := by
    simpa [qa, q9, pow_two, mul_comm] using qc (down f) f |>.symm
  rw [h₁, h₂, q9, q9, ← Finset.sum_add_distrib, qa, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← mul_add, q7]
  ring

noncomputable def mask (X : FaceFamily n) (f : Cube n) (s : Finset (Fin n)) : ℝ :=
  if s ∈ X then f s else 0

def qf (X : FaceFamily n) (m : ℕ) (f : Cube n) : Prop :=
  ∀ s, f s ≠ 0 → s ∈ X ∧ s.card = m

lemma qg {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hX : IsSimplicial X) (hf : qf X (m + 1) f) (v : Fin n) :
    qf X m (q3 v f) := by
  intro s hs
  have hv : v ∉ s := by
    intro h
    exact hs (by simp [q3, h])
  have hfs : f (insert v s) ≠ 0 := by
    intro h
    exact hs (by simp [q3, hv, h])
  obtain ⟨hmem, hcard⟩ := hf _ hfs
  rw [Finset.card_insert_of_notMem hv] at hcard
  exact ⟨hX _ hmem _ (Finset.subset_insert _ _), by omega⟩

lemma qh {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hf : qf X m f) {s : Finset (Fin n)} (hs : q4 f s ≠ 0) :
    s.card = m + 1 ∧ ∃ v ∈ s, s.erase v ∈ X := by
  classical
  have hex : ∃ v, wedge v f s ≠ 0 := by
    by_contra! h
    exact hs (by simp [q4, h])
  obtain ⟨v, hv⟩ := hex
  have hvs : v ∈ s := by
    by_contra h
    exact hv (by simp [wedge, h])
  have hfs : f (s.erase v) ≠ 0 := by
    intro h
    exact hv (by simp [wedge, hvs, h])
  obtain ⟨hmem, hcard⟩ := hf _ hfs
  have hh := Finset.card_erase_add_one hvs
  exact ⟨by omega, v, hvs, hmem⟩

lemma qi {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hf : qf X m f) : qf X (m + 1) (mask X (q4 f)) := by
  intro s hs
  by_cases h : s ∈ X
  · exact ⟨h, (qh hf (by simpa [mask, h] using hs)).1⟩
  · exact False.elim (hs (by simp [mask, h]))

lemma qj (X : FaceFamily n) (v : Fin n) (f : Cube n) :
    qa (mask X (q3 v f)) =
    ∑ s, if v ∈ s then (if s.erase v ∈ X then f s ^ 2 else 0) else 0 := by
  classical
  have h := (q8 v (fun s t => if s ∈ X then f t ^ 2 else 0)).symm
  rw [Finset.sum_filter, Finset.sum_filter] at h
  rw [← h, qa]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hv : v ∈ s <;> by_cases hx : s ∈ X <;>
    simp [mask, q3, hv, hx, mul_pow, q1]

lemma qk (X : FaceFamily n) (f : Cube n) :
    ∑ v, qa (mask X (q3 v f)) =
      ∑ s, ∑ v ∈ s, if s.erase v ∈ X then f s ^ 2 else 0 := by
  classical
  simp_rw [qj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_filter]
  simp

lemma ql {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hf : qf X m f) : ∑ v, qa (q3 v f) = (m : ℝ) * qa f := by
  classical
  have h (v : Fin n) : mask Finset.univ (q3 v f) = q3 v f := by
    funext s
    simp [mask]
  have hh := qk Finset.univ f
  simp only [h, Finset.mem_univ, if_true, Finset.sum_const, nsmul_eq_mul] at hh
  rw [hh, qa, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : f s = 0
  · simp [hs]
  · rw [(hf s hs).2]

lemma qm {X : FaceFamily n} (hX : IsSimplicial X)
    {m : ℕ} {f : Cube n} (hf : qf X m f) :
    qa (q4 f) + (m : ℝ) * qa (mask X (q4 f)) ≤
      ∑ v, qa (mask X (q3 v (q4 f))) := by
  classical
  rw [qk, qa, qa, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : q4 f s = 0
  · simp [hs, mask]
  obtain ⟨hc, v, hv, he⟩ := qh hf hs
  by_cases hx : s ∈ X
  · have h (w : Fin n) : s.erase w ∈ X := hX s hx _ (Finset.erase_subset _ _)
    simp [h, mask, hx, hc, Nat.cast_add, add_mul, add_comm]
  · simp only [mask, if_neg hx, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    have h := Finset.single_le_sum
      (f := fun w => if s.erase w ∈ X then q4 f s ^ 2 else 0)
      (fun w (_ : w ∈ s) => by split <;> positivity) hv
    simpa only [if_pos he] using h

lemma qn {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hf : qf X m f) (v : Fin n) :
    qa (mask X (q4 (q3 v f))) =
      qa f - 2 * q9 f (q3 v (q4 f)) +
        qa (mask X (q3 v (q4 f))) := by
  classical
  simp only [qa, q9, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have h := q6 v f s
  by_cases hs : s ∈ X
  · simp only [mask, if_pos hs]
    linear_combination h * (q4 (q3 v f) s + f s - q3 v (q4 f) s)
  · have hz : f s = 0 := not_not.mp (fun hne => hs (hf s hne).1)
    simp [mask, hs, hz]

lemma qo (f : Cube n) :
    ∑ v, q9 f (q3 v (q4 f)) = qa (q4 f) := by
  simp_rw [← qb, q9]
  rw [Finset.sum_comm, qa]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_mul, ← q4, pow_two]

lemma qp {X : FaceFamily n} (hX : IsSimplicial X) {m : ℕ} {f : Cube n}
    (hf : qf X m f) :
    (m : ℝ) * qa (mask X (q4 f)) ≤
      ∑ v, qa (mask X (q4 (q3 v f))) := by
  have h := qm hX hf
  have h' := qe f
  have hn := qd (down f)
  simp_rw [qn hf, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, qo]
  linarith

noncomputable def qq (X : FaceFamily n) (m : ℕ) (x : Faces X m → ℝ) :
    Cube n := fun s => if h : s ∈ X ∧ s.card = m then x ⟨s, h⟩ else 0

lemma qr (X : FaceFamily n) (m : ℕ) (x : Faces X m → ℝ) :
    qf X m (qq X m x) := by
  intro s hs
  by_contra h
  exact hs (by simp [qq, h])

lemma qs {X : FaceFamily n} {m : ℕ} {f : Cube n}
    (hf : qf X m f) :
    qq X m (fun a => f a.val) = f := by
  funext s
  by_cases h : s ∈ X ∧ s.card = m
  · simp [qq, h]
  · have hz : f s = 0 := not_not.mp (fun hs => h (hf s hs))
    simp [qq, h, hz]

lemma qt (X : FaceFamily n) (m : ℕ) [Fintype (Faces X m)]
    {f : Cube n} (hf : qf X m f) : qa f = ∑ a : Faces X m, f a.val ^ 2 := by
  classical
  let S : Finset (Finset (Fin n)) := Finset.univ.filter (fun s => s ∈ X ∧ s.card = m)
  have hs (s : Finset (Fin n)) : s ∈ S ↔ s ∈ X ∧ s.card = m := by simp [S]
  rw [← Finset.sum_subtype S hs (fun s => f s ^ 2)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ h
  have hz : f s = 0 := not_not.mp (fun hne => h ((hs s).mpr (hf s hne)))
  simp [hz]

lemma qu (X : FaceFamily n) (m : ℕ) (a : Faces X m) (b : Faces X (m + 1)) :
    boundaryMatrix X m a b =
      ∑ v ∈ b.val, if b.val.erase v = a.val then q0 (b.val.erase v) v else 0 := by
  classical
  by_cases hab : a.val ⊆ b.val
  · rw [boundaryMatrix, if_pos hab, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    have hv' : v ∉ b.val.erase v := Finset.notMem_erase _ _
    have hsign := q2 (v := v) hv'
    rw [Finset.insert_erase hv, if_neg (lt_irrefl v), one_mul] at hsign
    have hiff : v ∉ a.val ↔ b.val.erase v = a.val := by
      constructor
      · intro h
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          exact Finset.mem_erase.mpr ⟨fun he => h (he ▸ hw), hab hw⟩
        · rw [Finset.card_erase_of_mem hv, b.property.2, a.property.2]
          omega
      · intro h
        rw [← h]
        exact hv'
    change (if v ∉ a.val then q0 b.val v else 0) = _
    simp only [hiff, hsign]
  · rw [boundaryMatrix, if_neg hab]
    symm
    apply Finset.sum_eq_zero
    intro v _
    have h : b.val.erase v ≠ a.val := by
      intro he
      apply hab
      rw [← he]
      exact Finset.erase_subset _ _
    simp [h]

lemma qv (X : FaceFamily n) (m : ℕ) [Fintype (Faces X m)]
    (x : Faces X m → ℝ) (b : Faces X (m + 1)) :
    q4 (qq X m x) b.val = ∑ a : Faces X m, boundaryMatrix X m a b * x a := by
  classical
  have hfilter : Finset.univ.filter (· ∈ b.val) = b.val := by
    ext v
    simp
  rw [q4]
  simp only [wedge]
  rw [← Finset.sum_filter, hfilter]
  simp only [qu, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : b.val.erase v ∈ X ∧ (b.val.erase v).card = m
  · let a : Faces X m := ⟨b.val.erase v, h⟩
    rw [Finset.sum_eq_single a]
    · simp [qq, h, a]
    · intro a' _ ha'
      have hne : b.val.erase v ≠ a'.val := fun he => ha' (Subtype.ext he.symm)
      simp [hne]
    · simp
  · rw [qq, dif_neg h, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have hne : b.val.erase v ≠ a.val := fun he => h (he ▸ a.property)
    simp [hne]

noncomputable def coMap (X : FaceFamily n) (m : ℕ)
    [Fintype (Faces X m)] [Fintype (Faces X (m + 1))] :
    EuclideanSpace ℝ (Faces X m) →L[ℝ] EuclideanSpace ℝ (Faces X (m + 1)) := by
  classical
  exact (Matrix.toEuclideanLin (boundaryMatrix X m).conjTranspose).toContinuousLinearMap

lemma qw (X : FaceFamily n) (m : ℕ)
    [Fintype (Faces X m)] [Fintype (Faces X (m + 1))] :
    ‖coMap X m‖ = boundaryNorm X m := by
  classical
  have h₀ : ‹Fintype (Faces X m)› = Fintype.ofFinite (Faces X m) := Subsingleton.elim _ _
  have h₁ : ‹Fintype (Faces X (m + 1))› = Fintype.ofFinite (Faces X (m + 1)) := Subsingleton.elim _ _
  let B : EuclideanSpace ℝ (Faces X (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Faces X m) :=
    Matrix.toEuclideanLin (boundaryMatrix X m)
  have h : coMap X m = B.toContinuousLinearMap.adjoint := by
    dsimp only [coMap, B]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]
  rw [h, LinearIsometryEquiv.norm_map]
  cases h₀
  cases h₁
  rfl

lemma qx (X : FaceFamily n) (m : ℕ)
    [Fintype (Faces X m)] [Fintype (Faces X (m + 1))]
    (x : EuclideanSpace ℝ (Faces X m)) :
    ‖coMap X m x‖ ^ 2 = qa (mask X (q4 (qq X m x.ofLp))) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq,
    qt X (m + 1) (qi (qr X m x.ofLp))]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [mask, if_pos b.property.1, qv]
  simp [coMap, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

lemma qy (X : FaceFamily n) (m : ℕ) [Fintype (Faces X m)]
    (x : EuclideanSpace ℝ (Faces X m)) : qa (qq X m x.ofLp) = ‖x‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, qt X m (qr X m x.ofLp)]
  apply Finset.sum_congr rfl
  intro a _
  simp [qq, a.property]

lemma qz (X : FaceFamily n) (hX : IsSimplicial X) (k : ℕ) :
    boundaryNorm X (k + 1) ≤ boundaryNorm X k := by
  classical
  let := Fintype.ofFinite (Faces X k)
  let := Fintype.ofFinite (Faces X (k + 1))
  let := Fintype.ofFinite (Faces X (k + 1 + 1))
  rw [← qw X (k + 1), ← qw X k]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let f := qq X (k + 1) x.ofLp
  have hf : qf X (k + 1) f := qr _ _ _
  have hloc := qp hX hf
  have hslice (v : Fin n) :
      qa (mask X (q4 (q3 v f))) ≤
        ‖coMap X k‖ ^ 2 * qa (q3 v f) := by
    let y : EuclideanSpace ℝ (Faces X k) := WithLp.toLp 2 (fun a => q3 v f a.val)
    have hy : qq X k y.ofLp = q3 v f :=
      qs (qg hX hf v)
    have h := (sq_le_sq₀ (norm_nonneg (coMap X k y))
      (mul_nonneg (norm_nonneg (coMap X k)) (norm_nonneg y))).mpr
        ((coMap X k).le_opNorm y)
    rw [mul_pow, qx, ← qy X k y, hy] at h
    exact h
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hslice v)
  rw [← Finset.mul_sum, ql hf] at hsum
  rw [mul_left_comm] at hsum
  have h := le_of_mul_le_mul_left (hloc.trans hsum) (by positivity : (0 : ℝ) < ↑(k + 1))
  change qa (mask X (q4 (qq X (k + 1) x.ofLp))) ≤
    ‖coMap X k‖ ^ 2 * qa (qq X (k + 1) x.ofLp) at h
  rw [← qx, qy, ← mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h

end Proof_S_arxiv_2606_19742

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_19742.main := by
  intro n X hX k _
  exact Proof_S_arxiv_2606_19742.qz X hX k
