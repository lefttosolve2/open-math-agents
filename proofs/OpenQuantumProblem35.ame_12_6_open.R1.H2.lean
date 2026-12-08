import OMAReductions.R_OpenQuantumProblem35_ame_12_6_open_R1

-- Step OpenQuantumProblem35.ame_12_6_open.R1.H2: hypothesis H2 of reduction OpenQuantumProblem35.ame_12_6_open.R1
-- Credit: @nunukim
-- Fourier inversion on (Z/d)^m.  Write R for the reduced density matrix on the first m parties,
-- chi b u for the product of exp(2 pi i b_j u_j / d), and u + a for the shift of u by a mod d.
-- Splitting each configuration into its first m and last n - m coordinates turns the hypothesis
-- into: sum over u of chi b u * R (u + a) u = 0 unless a = b = 0, and the same sum is the trace
-- of R, which is 1, when a = b = 0.  Multiplying by the conjugate of chi b y, summing over b and
-- using the orthogonality of the characters (a geometric sum in each coordinate) gives
-- d^m * R (y + a) y = 1 if a = 0 and 0 otherwise.

namespace OMA.Q35H2
open OpenQuantumProblem35
open scoped BigOperators

/-- The character value. -/
noncomputable def W (d j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (d : ℂ))

lemma W_mul (d k j : ℕ) : W d (k * j) = W d j ^ k := by
  unfold W
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma W_zero (d : ℕ) : W d 0 = 1 := by simp [W]

lemma W_pow_self {d : ℕ} (hd : 0 < d) (j : ℕ) : W d j ^ d = 1 := by
  unfold W
  rw [← Complex.exp_nat_mul]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have : (d : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (d : ℂ)) =
      (j : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp
  rw [this]
  exact Complex.exp_nat_mul_two_pi_mul_I j

lemma star_W_mul (d j : ℕ) : star (W d j) * W d j = 1 := by
  have h1 : ‖W d j‖ = 1 := by
    unfold W
    have : 2 * Real.pi * Complex.I * (j : ℂ) / (d : ℂ) =
        ((2 * Real.pi * j / d : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [Complex.star_def, Complex.conj_mul', h1]
  norm_num

lemma W_inj {d : ℕ} (hd : 0 < d) {s t : ℕ} (hs : s < d) (ht : t < d)
    (h : W d s = W d t) : s = t := by
  unfold W at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h2 : (s : ℂ) = (t : ℂ) + (n : ℂ) * (d : ℂ) := by
    field_simp at hn
    rw [hn]
    ring
  have h4 : (s : ℤ) = (t : ℤ) + n * (d : ℤ) := by exact_mod_cast h2
  have h5 : (s : ℤ) % (d : ℤ) = (t : ℤ) % (d : ℤ) := by
    rw [h4, Int.add_mul_emod_self_right]
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hs),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)] at h5
  exact_mod_cast h5

lemma oneD {d : ℕ} (hd : 0 < d) {s t : ℕ} (hs : s < d) (ht : t < d) :
    ∑ k : Fin d, star (W d (k.1 * t)) * W d (k.1 * s) = if s = t then (d : ℂ) else 0 := by
  have hterm : ∀ k : ℕ, star (W d (k * t)) * W d (k * s) = (star (W d t) * W d s) ^ k := by
    intro k
    rw [W_mul, W_mul, star_pow, mul_pow]
  rw [Fin.sum_univ_eq_sum_range (fun k => star (W d (k * t)) * W d (k * s)) d]
  simp_rw [hterm]
  split_ifs with h
  · subst h
    rw [star_W_mul]
    simp
  · have hne : star (W d t) * W d s ≠ 1 := by
      intro h1
      apply h
      apply W_inj hd hs ht
      have h2 : W d t * (star (W d t) * W d s) = W d t := by rw [h1, mul_one]
      rw [← mul_assoc, mul_comm (W d t), star_W_mul, one_mul] at h2
      exact h2
    have hpow : (star (W d t) * W d s) ^ d = 1 := by
      rw [mul_pow, ← star_pow, W_pow_self hd, W_pow_self hd, star_one, one_mul]
    have := mul_geom_sum (star (W d t) * W d s) d
    rw [hpow, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

/-- The product character. -/
noncomputable def chi {m d : ℕ} (b u : Config m d) : ℂ :=
  ∏ i : Fin m, W d ((b i).1 * (u i).1)

lemma chi_orth {m d : ℕ} (hd : 0 < d) (u w : Config m d) :
    ∑ b : Config m d, star (chi b w) * chi b u = if u = w then (d : ℂ) ^ m else 0 := by
  have h1 : ∀ b : Config m d, star (chi b w) * chi b u =
      ∏ i : Fin m, star (W d ((b i).1 * (w i).1)) * W d ((b i).1 * (u i).1) := by
    intro b
    unfold chi
    rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin d)))
    (fun (i : Fin m) (k : Fin d) => star (W d (k.1 * (w i).1)) * W d (k.1 * (u i).1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp_rw [oneD hd (u _).2 (w _).2]
  rw [Fintype.prod_ite_zero]
  have h3 : (∀ i : Fin m, (u i).1 = (w i).1) ↔ u = w := by
    constructor
    · intro h
      funext i
      exact Fin.ext (h i)
    · rintro rfl i
      rfl
  simp only [h3]
  simp

/-- The shift of the first block. -/
def sh {m d : ℕ} (hd : 0 < d) (a u : Config m d) : Config m d :=
  fun i => ⟨((u i).1 + (a i).1) % d, Nat.mod_lt _ hd⟩

lemma comb_bij {n d : ℕ} (m : ℕ) (hm : m ≤ n) :
    Function.Bijective (fun p : Config m d × Config (n - m) d =>
      combineFirst (n := n) (d := d) m hm p.1 p.2) := by
  constructor
  · rintro ⟨u, z⟩ ⟨u', z'⟩ h
    have h' : combineFirst (n := n) (d := d) m hm u z = combineFirst (n := n) (d := d) m hm u' z' := h
    have hu : u = u' := by
      funext i
      have := congrFun h' (leftIndex hm i)
      simpa using this
    have hz : z = z' := by
      funext i
      have := congrFun h' (rightIndex hm i)
      simpa using this
    rw [hu, hz]
  · intro x
    refine ⟨(fun i => x (leftIndex hm i), fun i => x (rightIndex hm i)), ?_⟩
    funext j
    by_cases hj : j.1 < m
    · simp [combineFirst, hj, leftIndex]
    · have : m + (j.1 - m) = j.1 := by omega
      simp [combineFirst, hj, rightIndex, this]

lemma sum_split {n d : ℕ} (m : ℕ) (hm : m ≤ n) (g : Config n d → ℂ) :
    ∑ x, g x = ∑ u : Config m d, ∑ z : Config (n - m) d,
      g (combineFirst (n := n) (d := d) m hm u z) := by
  rw [← (comb_bij (d := d) m hm).sum_comp g, Fintype.sum_prod_type]

lemma shift_comb {n d : ℕ} (m : ℕ) (hm : m ≤ n) (hd : 0 < d) (a u : Config m d)
    (z : Config (n - m) d) (hp : ∀ k : ℕ, k % d < d) :
    (fun j : Fin n => if hj : j.1 < m then
        (⟨((combineFirst (n := n) (d := d) m hm u z j).1 + (a ⟨j.1, hj⟩).1) % d, hp _⟩ : Fin d)
      else combineFirst (n := n) (d := d) m hm u z j) =
    combineFirst (n := n) (d := d) m hm (sh hd a u) z := by
  funext j
  by_cases hj : j.1 < m
  · simp [combineFirst, hj, sh]
  · simp [combineFirst, hj]

theorem main (n d m : ℕ) (hd : 2 ≤ d) (hm : m ≤ n) (ψ : StateVector n d)
    (hn : IsNormalized ψ)
    (h : ∀ (a b : Config m d),
      (∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0) →
      ∑ x : Config n d,
        star (ψ x) *
          (∏ i : Fin m,
            Complex.exp (2 * Real.pi * Complex.I *
              (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
          ψ (fun j =>
            if hj : j.1 < m then
              ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ (by omega)⟩
            else x j) = 0) :
    HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ := by
  have hd0 : 0 < d := by omega
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  set R := reducedDensityFirst (n := n) (d := d) m hm ψ with hR
  -- the hypothesis in terms of `R`
  have hE : ∀ a b : Config m d, (∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0) →
      ∑ u : Config m d, chi b u * R (sh hd0 a u) u = 0 := by
    intro a b hne
    have h0 := h a b hne
    rw [sum_split m hm] at h0
    simp only [combineFirst_leftIndex,
      shift_comb m hm hd0 a _ _ (fun k => Nat.mod_lt k hd0)] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hR, reducedDensityFirst, Finset.mul_sum, chi, W]
    refine Finset.sum_congr rfl fun z _ => ?_
    push_cast
    ring
  -- the trace
  have htr : ∑ u : Config m d, R u u = 1 := by
    have h1 := (isNormalized_iff_norm_sq_eq_one ψ).1 hn
    rw [EuclideanSpace.norm_sq_eq] at h1
    have h2 : ∑ x : Config n d, ψ x * star (ψ x) = 1 := by
      have : ∀ x : Config n d, ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        intro x
        rw [Complex.star_def, Complex.mul_conj']
        push_cast
        rfl
      simp_rw [this]
      rw [← Complex.ofReal_sum, h1]
      simp
    rw [sum_split m hm] at h2
    simpa [hR, reducedDensityFirst] using h2
  -- Fourier inversion
  have hinv : ∀ (a y : Config m d),
      ∑ b : Config m d, star (chi b y) * ∑ u : Config m d, chi b u * R (sh hd0 a u) u =
        (d : ℂ) ^ m * R (sh hd0 a y) y := by
    intro a y
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ u : Config m d, ∑ b : Config m d, star (chi b y) * (chi b u * R (sh hd0 a u) u) =
        (if u = y then (d : ℂ) ^ m else 0) * R (sh hd0 a u) u := by
      intro u
      rw [← chi_orth hd0 u y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    simp_rw [this]
    simp
  unfold HasMaximallyMixedFirstReduction
  rw [← hR]
  ext x y
  have hcard : (Fintype.card (Config m d) : ℂ) = (d : ℂ) ^ m := by
    simp
  simp only [maximallyMixed, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hcard]
  -- the shift taking `y` to `x`
  let a : Config m d := fun i => ⟨((x i).1 + d - (y i).1) % d, Nat.mod_lt _ hd0⟩
  have hxa : sh hd0 a y = x := by
    funext i
    apply Fin.ext
    show ((y i).1 + ((x i).1 + d - (y i).1) % d) % d = (x i).1
    have hx := (x i).2
    have hy := (y i).2
    rw [Nat.add_mod_mod]
    have : (y i).1 + ((x i).1 + d - (y i).1) = (x i).1 + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  have hI := hinv a y
  rw [hxa] at hI
  have hpow : ((d : ℂ) ^ m) ≠ 0 := pow_ne_zero _ hdC
  by_cases hxy : x = y
  · subst hxy
    have ha : ∀ u : Config m d, sh hd0 a u = u := by
      intro u
      funext i
      apply Fin.ext
      show ((u i).1 + ((x i).1 + d - (x i).1) % d) % d = (u i).1
      have : (x i).1 + d - (x i).1 = d := by omega
      rw [this, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt (u i).2]
    let b0 : Config m d := fun _ => ⟨0, hd0⟩
    rw [Finset.sum_eq_single b0] at hI
    · have hchi : ∀ u : Config m d, chi b0 u = 1 := by
        intro u
        simp [chi, b0, W_zero]
      simp only [hchi, ha, one_mul, star_one] at hI
      rw [htr] at hI
      rw [if_pos rfl, mul_one]
      field_simp
      linear_combination -hI
    · intro b _ hb
      have : ∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hb
        funext i
        exact Fin.ext (hcon i).2
      rw [hE a b this, mul_zero]
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  · have hne : ∀ b : Config m d, ∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0 := by
      intro b
      by_contra hcon
      push Not at hcon
      apply hxy
      rw [← hxa]
      funext i
      apply Fin.ext
      show ((y i).1 + (a i).1) % d = (y i).1
      rw [(hcon i).1, Nat.add_zero, Nat.mod_eq_of_lt (y i).2]
    have h0 : ∑ b : Config m d, star (chi b y) * ∑ u : Config m d, chi b u * R (sh hd0 a u) u
        = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hE a b (hne b), mul_zero]
    rw [h0] at hI
    rw [if_neg hxy, mul_zero]
    exact (mul_eq_zero.1 hI.symm).resolve_left hpow

end OMA.Q35H2

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_12_6_open_R1.H2 :=
  fun n d m hd hm ψ hn h => OMA.Q35H2.main n d m hd hm ψ hn h
