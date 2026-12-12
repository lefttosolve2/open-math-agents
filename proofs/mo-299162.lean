import OMAStatements.S_mo_299162
open scoped Matrix
open Filter Set
open OMA.S_mo_299162 (schrodingerMat)

namespace OMA.Paving299162

private def q0 {n N s : ℕ} (hs : s + n ≤ N) (i : Fin n) : Fin N :=
  ⟨s + i, by omega⟩

private theorem q1 {n N s : ℕ} (hs : s + n ≤ N) (i : Fin n) :
    (q0 hs i : ℕ) = s + (i : ℕ) := rfl

private theorem q2 {n N s : ℕ} (hs : s + n ≤ N) (i : Fin n) :
    (q0 hs i : ℤ) = (s : ℤ) + (i : ℤ) := by
  change ((s + (i : ℕ) : ℕ) : ℤ) = _
  push_cast
  rfl

private def q3 {n : ℕ} (hn : 0 < n) : Fin n := ⟨0, hn⟩

private def q4 {n : ℕ} (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

private theorem q5 {n : ℕ} (hn : 0 < n) : (q3 hn : ℤ) = 0 := rfl

private theorem q6 {n : ℕ} (hn : 0 < n) : (q4 hn : ℤ) = (n : ℤ) - 1 := by
  change ((n - 1 : ℕ) : ℤ) = _
  omega

private theorem q7 {n N s : ℕ} (hs : s + n ≤ N)
    (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (i j : Fin n) :
    schrodingerMat v θ ω E a N (q0 hs i) (q0 hs j) =
      schrodingerMat v θ ω E (a + s) n i j := by
  have heq : q0 hs i = q0 hs j ↔ i = j := by
    simp [Fin.ext_iff, q1]
  have h₁ : (s : ℤ) + (i : ℤ) = (s : ℤ) + (j : ℤ) + 1 ↔ (i : ℤ) = (j : ℤ) + 1 := by
    omega
  have h₂ : (s : ℤ) + (i : ℤ) + 1 = (s : ℤ) + (j : ℤ) ↔ (i : ℤ) + 1 = (j : ℤ) := by
    omega
  simp only [schrodingerMat, q2, heq, h₁, h₂]
  rw [← add_assoc a]

private noncomputable def q8 {N : ℕ} (f : Fin N → ℝ) (z : ℤ) : ℝ :=
  if hz : 0 ≤ z ∧ z < (N : ℤ) then f ⟨z.toNat, by omega⟩ else 0

private theorem q9 {N : ℕ} (f : Fin N → ℝ) (i : Fin N) :
    q8 f (i : ℤ) = f i := by
  have h : 0 ≤ (i : ℤ) ∧ (i : ℤ) < (N : ℤ) := by omega
  rw [q8, dif_pos h]
  rfl

private theorem qa {N : ℕ} (f : Fin N → ℝ) (z : ℤ)
    (hz : ¬ (0 ≤ z ∧ z < (N : ℤ))) : q8 f z = 0 := by
  rw [q8, dif_neg hz]

private theorem qb {N : ℕ} (f : Fin N → ℝ) (z : ℤ) :
    (∑ i : Fin N, if (i : ℤ) = z then f i else 0) = q8 f z := by
  classical
  by_cases hz : 0 ≤ z ∧ z < (N : ℤ)
  · let k : Fin N := ⟨z.toNat, by omega⟩
    have hk : (k : ℤ) = z := by
      change ((z.toNat : ℕ) : ℤ) = z
      omega
    have he (i : Fin N) : (i : ℤ) = z ↔ i = k := by
      rw [← hk]
      simp [Fin.ext_iff]
    simp only [he, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← q9 f k, hk]
  · rw [qa f z hz]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro he
    apply hz
    omega

private theorem qc {n N s : ℕ} (hs : s + n ≤ N) (φ : Fin N → ℝ)
    (z : ℤ) (hz : 0 ≤ z ∧ z < n) :
    q8 (φ ∘ q0 hs) z = q8 φ ((s : ℤ) + z) := by
  let i : Fin n := ⟨z.toNat, by omega⟩
  have hi : (i : ℤ) = z := by
    change ((z.toNat : ℕ) : ℤ) = z
    omega
  rw [← hi, q9, ← q2 hs, q9]
  rfl

private theorem qd {N : ℕ} (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ)
    (φ : Fin N → ℝ) (i : Fin N) :
    (schrodingerMat v θ ω E a N *ᵥ φ) i =
      q8 φ ((i : ℤ) - 1) + q8 φ ((i : ℤ) + 1) +
        schrodingerMat v θ ω E a N i i * φ i := by
  classical
  have hdiag : schrodingerMat v θ ω E a N i i =
      v (θ + ((a + (i : ℤ) : ℤ) : ℝ) * ω) - E := by
    have hi₁ : ¬ (i : ℤ) = (i : ℤ) + 1 := by omega
    have hi₂ : ¬ (i : ℤ) + 1 = (i : ℤ) := by omega
    simp [schrodingerMat, hi₁, hi₂]
  rw [hdiag]
  have h₁ (k : Fin N) : (i : ℤ) = (k : ℤ) + 1 ↔ (k : ℤ) = (i : ℤ) - 1 := by omega
  have h₂ (k : Fin N) : (i : ℤ) + 1 = (k : ℤ) ↔ (k : ℤ) = (i : ℤ) + 1 := eq_comm
  simp only [Matrix.mulVec, dotProduct, schrodingerMat, add_mul, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, h₁, h₂, qb, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

private theorem qe {n N s : ℕ} (hn : 0 < n) (hs : s + n ≤ N)
    (φ : Fin N → ℝ) (i : Fin n) :
    q8 φ ((q0 hs i : ℤ) - 1) =
      q8 (φ ∘ q0 hs) ((i : ℤ) - 1) +
        (if i = q3 hn then q8 φ ((s : ℤ) - 1) else 0) := by
  rw [q2]
  by_cases hi : i = q3 hn
  · rw [if_pos hi, hi, q5, add_zero,
      qa (φ ∘ q0 hs) (0 - 1) (by omega), zero_add]
  · rw [if_neg hi, add_zero, qc hs]
    · rw [add_sub_assoc]
    · have hpos : 0 < (i : ℕ) := by
        by_contra! h
        apply hi
        apply Fin.ext
        change (i : ℕ) = 0
        omega
      omega

private theorem qf {n N s : ℕ} (hn : 0 < n) (hs : s + n ≤ N)
    (φ : Fin N → ℝ) (i : Fin n) :
    q8 φ ((q0 hs i : ℤ) + 1) =
      q8 (φ ∘ q0 hs) ((i : ℤ) + 1) +
        (if i = q4 hn then q8 φ ((s : ℤ) + n) else 0) := by
  rw [q2]
  by_cases hi : i = q4 hn
  · rw [if_pos hi, hi, q6]
    have he : (n : ℤ) - 1 + 1 = n := by omega
    rw [add_assoc, he, qa (φ ∘ q0 hs) (n : ℤ) (by omega), zero_add]
  · rw [if_neg hi, add_zero, qc hs]
    · rw [add_assoc]
    · have hlt : (i : ℕ) + 1 < n := by
        by_contra! h
        apply hi
        apply Fin.ext
        change (i : ℕ) = n - 1
        omega
      omega

private theorem qg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (r : ℝ) :
    (G *ᵥ (fun k => if k = j then r else 0)) i = G i j * r := by
  classical
  simp [Matrix.mulVec, dotProduct, mul_ite]

private theorem qh {n N s : ℕ} (hn : 0 < n) (hs : s + n ≤ N)
    (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ)
    (φ f : Fin N → ℝ) (hf : schrodingerMat v θ ω E a N *ᵥ φ = f)
    (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : G * schrodingerMat v θ ω E (a + s) n = 1) (i : Fin n) :
    φ (q0 hs i) = (G *ᵥ (f ∘ q0 hs)) i -
      G i (q3 hn) * q8 φ ((s : ℤ) - 1) -
      G i (q4 hn) * q8 φ ((s : ℤ) + n) := by
  let fl : Fin n → ℝ := fun k => if k = q3 hn then q8 φ ((s : ℤ) - 1) else 0
  let fr : Fin n → ℝ := fun k => if k = q4 hn then q8 φ ((s : ℤ) + n) else 0
  have he : schrodingerMat v θ ω E (a + s) n *ᵥ (φ ∘ q0 hs) =
      (f ∘ q0 hs) - fl - fr := by
    funext j
    have hh := congrFun hf (q0 hs j)
    rw [qd, qe hn hs, qf hn hs, q7 hs] at hh
    simp only [Pi.sub_apply, Function.comp_apply, fl, fr]
    rw [qd, Function.comp_apply]
    linarith
  have h := congrArg (fun w => G *ᵥ w) he
  rw [Matrix.mulVec_mulVec, hG, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub] at h
  have hi := congrFun h i
  simp only [Pi.sub_apply, Function.comp_apply, fl, fr, qg] at hi
  exact hi

private noncomputable def qi {m n : ℕ} (i : Fin m) (j : Fin n) : ℝ :=
  |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|

private theorem qj {m n : ℕ} (i : Fin m) (j : Fin n) :
    0 ≤ qi i j := abs_nonneg _

private theorem qk {m n p : ℕ} (i : Fin m) (j : Fin n) (k : Fin p) :
    qi i k ≤ qi i j + qi j k := by
  unfold qi
  exact abs_sub_le _ _ _

private theorem ql {n N s : ℕ} (hs : s + n ≤ N) (i j : Fin n) :
    qi (q0 hs i) (q0 hs j) = qi i j := by
  simp only [qi, q1, Nat.cast_add]
  congr 1
  ring

private noncomputable def qm {N : ℕ} (c : ℝ) (i y : Fin N) : ℝ :=
  Real.exp ((c / 2) * qi i y)

private theorem qn {N : ℕ} (c : ℝ) (i y : Fin N) : 0 < qm c i y :=
  Real.exp_pos _

private noncomputable def qo (c η : ℝ) (n : ℕ) : ℝ :=
  η + c - c * (n : ℝ) / 20

private def qp {n : ℕ} (c η : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, |G i j| < Real.exp (-c * qi i j + η)

private def qq {n N : ℕ} (c η : ℝ) (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) : Prop :=
  ∀ x : Fin N, ∃ (s : ℕ) (_hs : s + n ≤ N) (G : Matrix (Fin n) (Fin n) ℝ),
    schrodingerMat v θ ω E (a + (s : ℤ)) n * G = 1 ∧
    G * schrodingerMat v θ ω E (a + (s : ℤ)) n = 1 ∧
    (∀ y : Fin N, qi x y < (n : ℝ) / 10 → s ≤ (y : ℕ) ∧ (y : ℕ) < s + n) ∧
    qp c η G

private theorem qr {n N s : ℕ} (hs : s + n ≤ N)
    (c η : ℝ) (hc : 0 < c) (φ : Fin N → ℝ)
    (i j : Fin n) (y : Fin N) (K : ℝ) (hK : 0 ≤ K)
    (hmax : ∀ z, |φ z| * qm c z y ≤ K)
    (hnear : ∀ z : Fin N, qi (q0 hs i) z < (n : ℝ) / 10 →
      s ≤ (z : ℕ) ∧ (z : ℕ) < s + n)
    (b : ℤ) (hout : ∀ z : Fin N, (z : ℤ) = b → ¬ (s ≤ (z : ℕ) ∧ (z : ℕ) < s + n))
    (hstep : |(((q0 hs j : Fin N) : ℕ) : ℝ) - (b : ℝ)| ≤ 1)
    (g : ℝ) (hg : |g| ≤ Real.exp (-c * qi i j + η)) :
    |g * q8 φ b| * qm c (q0 hs i) y ≤
      K * Real.exp (qo c η n) := by
  by_cases hb : 0 ≤ b ∧ b < (N : ℤ)
  · let z : Fin N := ⟨b.toNat, by omega⟩
    have hz : (z : ℤ) = b := by
      change ((b.toNat : ℕ) : ℤ) = b
      omega
    have hzr : (((z : ℕ) : ℝ)) = (b : ℝ) := by exact_mod_cast hz
    have hbφ : q8 φ b = φ z := by rw [← hz, q9]
    have hfar : (n : ℝ) / 10 ≤ qi (q0 hs i) z := by
      exact le_of_not_gt (fun h => hout z hz (hnear z h))
    have hjz : qi (q0 hs j) z ≤ 1 := by
      simpa only [qi, hzr] using hstep
    have hdist : qi (q0 hs i) z ≤ qi i j + 1 := by
      have hh := qk (q0 hs i) (q0 hs j) z
      rw [ql hs] at hh
      linarith
    have htri := qk (q0 hs i) z y
    have he : -c * qi i j + η + (c / 2) * qi (q0 hs i) y -
        (c / 2) * qi z y ≤ qo c η n := by
      have hc₂ : 0 ≤ c / 2 := by positivity
      have h₁ := mul_le_mul_of_nonneg_left hdist hc.le
      have h₂ := mul_le_mul_of_nonneg_left htri hc₂
      have h₃ := mul_le_mul_of_nonneg_left hfar hc₂
      unfold qo
      linarith
    rw [hbφ, abs_mul]
    calc
      _ ≤ Real.exp (-c * qi i j + η) * |φ z| * qm c (q0 hs i) y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (abs_nonneg _)) (qn ..).le
      _ = |φ z| * Real.exp ((-c * qi i j + η) +
          (c / 2) * qi (q0 hs i) y) := by
        rw [qm, Real.exp_add (-c * qi i j + η)
          ((c / 2) * qi (q0 hs i) y)]
        ring
      _ = (|φ z| * qm c z y) *
          Real.exp (-c * qi i j + η + (c / 2) * qi (q0 hs i) y -
            (c / 2) * qi z y) := by
        rw [qm, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul (hmax z) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hK
  · rw [qa φ b hb, mul_zero, abs_zero, zero_mul]
    exact mul_nonneg hK (Real.exp_pos _).le

private theorem qs {n N s : ℕ} (hn : 0 < n) (hs : s + n ≤ N) :
    |((q0 hs (q3 hn) : ℕ) : ℝ) - (((s : ℤ) - 1 : ℤ) : ℝ)| ≤ 1 := by
  simp [q1, q3]

private theorem qt {n N s : ℕ} (hn : 0 < n) (hs : s + n ≤ N) :
    |((q0 hs (q4 hn) : ℕ) : ℝ) - (((s : ℤ) + (n : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  rw [q1]
  have h : (1 : ℕ) ≤ n := hn
  simp only [q4, Nat.cast_add, Nat.cast_sub h, Nat.cast_one, Int.cast_add, Int.cast_natCast]
  rw [show (s : ℝ) + ((n : ℝ) - 1) - ((s : ℝ) + (n : ℝ)) = -1 by ring]
  norm_num

set_option maxHeartbeats 400000 in
private theorem qu {n N : ℕ} (hn : 0 < n)
    (c η : ℝ) (hc : 0 < c) (hsmall : 2 * Real.exp (qo c η n) ≤ 1 / 2)
    (v : ℝ → ℝ) (θ ω E : ℝ) (a : ℤ) (hcover : qq (n := n) (N := N) c η v θ ω E a)
    (φ f : Fin N → ℝ) (hf : schrodingerMat v θ ω E a N *ᵥ φ = f)
    (y : Fin N) (B : ℝ)
    (hsource : ∀ (s : ℕ) (hs : s + n ≤ N) (G : Matrix (Fin n) (Fin n) ℝ),
      qp c η G → ∀ i : Fin n,
        |(G *ᵥ (f ∘ q0 hs)) i| * qm c (q0 hs i) y ≤ B) :
    ∀ z : Fin N, |φ z| * qm c z y ≤ 2 * B := by
  classical
  let w (z : Fin N) := |φ z| * qm c z y
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N)) w ⟨y, Finset.mem_univ _⟩
  let K := w x
  have hK : 0 ≤ K := mul_nonneg (abs_nonneg _) (qn ..).le
  have hmax (z : Fin N) : w z ≤ K := hx z (Finset.mem_univ z)
  obtain ⟨s, hs, G, _, hG, hnear, he⟩ := hcover x
  have hxx : qi x x < (n : ℝ) / 10 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    simp [qi, hn']
  obtain ⟨hleft, hright⟩ := hnear x hxx
  let i : Fin n := ⟨(x : ℕ) - s, by omega⟩
  have hi : q0 hs i = x := by
    apply Fin.ext
    rw [q1]
    change s + ((x : ℕ) - s) = (x : ℕ)
    omega
  have hnear' : ∀ z : Fin N, qi (q0 hs i) z < (n : ℝ) / 10 →
      s ≤ (z : ℕ) ∧ (z : ℕ) < s + n := hi.symm ▸ hnear
  have hl := qr hs c η hc φ i (q3 hn) y K hK hmax hnear'
    ((s : ℤ) - 1) (by intro z hz hmem; omega) (qs hn hs) _ (he i (q3 hn)).le
  have hr := qr hs c η hc φ i (q4 hn) y K hK hmax hnear'
    ((s : ℤ) + n) (by intro z hz hmem; omega) (qt hn hs) _ (he i (q4 hn)).le
  have hmain := qh hn hs v θ ω E a φ f hf G hG i
  have hloc := hsource s hs G he i
  let A := (G *ᵥ (f ∘ q0 hs)) i
  let L := G i (q3 hn) * q8 φ ((s : ℤ) - 1)
  let R := G i (q4 hn) * q8 φ ((s : ℤ) + n)
  have heq : φ (q0 hs i) = A - L - R := hmain
  have htriangle : |φ (q0 hs i)| ≤ |A| + |L| + |R| := by
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  have hKbound : K ≤ B + 2 * Real.exp (qo c η n) * K := by
    have h := mul_le_mul_of_nonneg_right htriangle (qn c (q0 hs i) y).le
    rw [add_mul, add_mul] at h
    change |φ (q0 hs i)| * qm c (q0 hs i) y ≤ _ at h
    rw [hi] at h hl hr hloc
    change K ≤ _ at h
    change |A| * qm c x y ≤ B at hloc
    change |L| * qm c x y ≤ K * Real.exp (qo c η n) at hl
    change |R| * qm c x y ≤ K * Real.exp (qo c η n) at hr
    change K ≤ |A| * qm c x y + |L| * qm c x y + |R| * qm c x y at h
    linarith
  have hs' := mul_le_mul_of_nonneg_right hsmall hK
  have hKB : K ≤ 2 * B := by linarith
  exact fun z => (hmax z).trans hKB

private theorem qv {n N : ℕ} (c η : ℝ) (hc : 0 < c)
    (y : Fin N) (s : ℕ) (hs : s + n ≤ N)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : qp c η G) (i : Fin n) :
    |(G *ᵥ ((fun z : Fin N => if z = y then (1 : ℝ) else 0) ∘ q0 hs)) i| *
      qm c (q0 hs i) y ≤ Real.exp η := by
  classical
  by_cases hy : s ≤ (y : ℕ) ∧ (y : ℕ) < s + n
  · let j : Fin n := ⟨(y : ℕ) - s, by omega⟩
    have hj : q0 hs j = y := by
      apply Fin.ext
      rw [q1]
      change s + ((y : ℕ) - s) = (y : ℕ)
      omega
    have hcomp : (fun z : Fin N => if z = y then (1 : ℝ) else 0) ∘ q0 hs =
        fun k => if k = j then 1 else 0 := by
      funext k
      have hh : q0 hs k = y ↔ k = j := by
        rw [← hj]
        simp [Fin.ext_iff, q1]
      simp only [Function.comp_apply, hh]
    rw [hcomp, qg, mul_one, ← hj]
    unfold qm
    rw [ql hs]
    calc
      _ ≤ Real.exp (-c * qi i j + η) *
          Real.exp ((c / 2) * qi i j) :=
        mul_le_mul_of_nonneg_right (hG i j).le (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h := mul_nonneg hc.le (qj i j)
        linarith
  · have hcomp : (fun z : Fin N => if z = y then (1 : ℝ) else 0) ∘ q0 hs = 0 := by
      funext k
      change (if q0 hs k = y then (1 : ℝ) else 0) = 0
      apply if_neg
      intro hk
      have hh : s + (k : ℕ) = (y : ℕ) := congrArg Fin.val hk
      apply hy
      omega
    rw [hcomp, Matrix.mulVec_zero, Pi.zero_apply, abs_zero, zero_mul]
    exact (Real.exp_pos _).le

private theorem threshold (c : ℝ) (hc : 0 < c) (η : ℕ → ℝ)
    (hη : Tendsto (fun n : ℕ => η n / (n : ℝ)) atTop (nhds 0)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n ∧
      2 * Real.exp (qo c (η n) n) ≤ 1 / 2 := by
  have hevent : ∀ᶠ n : ℕ in atTop, η n / (n : ℝ) < c / 40 :=
    hη.eventually (Iio_mem_nhds (show (0 : ℝ) < c / 40 by positivity))
  obtain ⟨m, hm⟩ := eventually_atTop.1 hevent
  obtain ⟨k, hk⟩ := exists_nat_gt ((c + 4) * 40 / c)
  refine ⟨max 1 (max m k), ?_⟩
  intro n hn
  have hn₁ : 0 < n := by omega
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn₁
  have hm' := (div_lt_iff₀ hnreal).mp (hm n (by omega))
  have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
  have hk' := (div_lt_iff₀ hc).mp (hk.trans_le hk_n)
  have hq : qo c (η n) n ≤ -4 := by
    unfold qo
    nlinarith
  have hexp4 : (4 : ℝ) < Real.exp 4 :=
    lt_trans (by norm_num) (Real.add_one_lt_exp (by norm_num))
  have hsmall : (2 : ℝ) * Real.exp (-4) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  exact ⟨hn₁, (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by norm_num)).trans hsmall⟩

end OMA.Paving299162

open OMA.Paving299162

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_299162.main := by
  classical
  intro c hc η hη
  obtain ⟨n₀, hn₀⟩ := threshold c hc η hη
  refine ⟨fun n => η n + 1, n₀, ?_, ?_⟩
  · simpa only [add_div, add_zero] using
      hη.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n N hn hN a v θ ω E hcover
  obtain ⟨hnpos, hsmall⟩ := hn₀ n hn
  change qq (n := n) (N := N) c (η n) v θ ω E a at hcover
  let H := schrodingerMat v θ ω E a N
  let y₀ : Fin N := ⟨0, by omega⟩
  have hker (φ : Fin N → ℝ) (hφ : H *ᵥ φ = 0) : φ = 0 := by
    have h := qu hnpos c (η n) hc hsmall v θ ω E a hcover φ 0 hφ y₀ 0 (by
      intro s hs G _ i
      have hzero : (0 : Fin N → ℝ) ∘ q0 hs = 0 := rfl
      simp [hzero])
    funext z
    have hz : |φ z| * qm c z y₀ ≤ 0 := by simpa using h z
    have hz' : |φ z| ≤ 0 := by
      apply (mul_le_mul_iff_left₀ (qn c z y₀)).mp
      simpa only [zero_mul] using hz
    exact abs_eq_zero.mp (le_antisymm hz' (abs_nonneg _))
  have hi : Function.Injective H.mulVec := by
    intro φ ψ he
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, he, sub_self]
  obtain ⟨u, hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp hi
  let G : Matrix (Fin N) (Fin N) ℝ := ↑u⁻¹
  have hHG : H * G = 1 := by rw [← hu]; exact u.mul_inv
  have hGH : G * H = 1 := by rw [← hu]; exact u.inv_mul
  refine ⟨G, hHG, hGH, ?_⟩
  intro x y
  let φ : Fin N → ℝ := fun z => G z y
  let f : Fin N → ℝ := fun z => if z = y then 1 else 0
  have hφ : H *ᵥ φ = f := by
    funext z
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M z y) hHG
    simpa [φ, f, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply] using h
  have hsource : ∀ (s : ℕ) (hs : s + n ≤ N) (G' : Matrix (Fin n) (Fin n) ℝ),
      qp c (η n) G' → ∀ i : Fin n,
        |(G' *ᵥ (f ∘ q0 hs)) i| * qm c (q0 hs i) y ≤ Real.exp (η n) :=
    qv c (η n) hc y
  have hbound := qu hnpos c (η n) hc hsmall v θ ω E a hcover
    φ f hφ y (Real.exp (η n)) hsource x
  have h₂ : (2 : ℝ) < Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact Real.add_one_lt_exp (by norm_num)
  have hs : 2 * Real.exp (η n) < Real.exp (η n + 1) := by
    rw [Real.exp_add]
    simpa only [mul_comm] using mul_lt_mul_of_pos_left h₂ (Real.exp_pos (η n))
  have hfinal : |G x y| * qm c x y < Real.exp (η n + 1) := hbound.trans_lt hs
  have hprod : Real.exp (-(c / 2) * qi x y + (η n + 1)) * qm c x y =
      Real.exp (η n + 1) := by
    rw [qm, ← Real.exp_add]
    congr 1
    ring
  rw [← hprod] at hfinal
  exact (mul_lt_mul_iff_left₀ (qn c x y)).mp hfinal
