import OMAStatements.S_mo_233083

namespace OMA.P_mo_233083

open OMA.S_mo_233083

/-! ## Finite index helpers -/

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

/-! ## Part 1: Exact Hilbert / Riemann–Roch dimensions and Grassmannian excess -/

private lemma nat_mul_sub3_even (n : ℕ) : 2 ∣ n * (n - 3) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (n - 3), ?_⟩
    rw [hk]
    ring
  · cases n with
    | zero => exact ⟨0, rfl⟩
    | succ m =>
      have hodd : m + 1 = 2 * k + 1 := hk
      have hm : m = 2 * k := by omega
      cases k with
      | zero =>
        have : m + 1 - 3 = 0 := by omega
        rw [this, mul_zero]
        exact ⟨0, rfl⟩
      | succ j =>
        refine ⟨(m + 1) * j, ?_⟩
        have hsub : m + 1 - 3 = 2 * j := by omega
        rw [hsub]
        ring

private lemma dimSym2_eq_add_ideal (n : ℕ) (hn : 3 ≤ n) :
    dimSym2 n = 2 * n + dimIdealQuadrics n := by
  unfold dimSym2 dimIdealQuadrics
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hnum : (3 + m) * (3 + m + 1) = (3 + m) * m + 2 * (2 * (3 + m)) := by ring
  have hsub : 3 + m - 3 = m := by omega
  rw [hsub, hnum, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

private lemma dimGrassmannian_ideal_eq (n : ℕ) (hn : 4 ≤ n) :
    dimGrassmannian (dimIdealQuadrics n) (dimSym2 n) = n ^ 2 * (n - 3) := by
  unfold dimGrassmannian
  have hsym : dimSym2 n = 2 * n + dimIdealQuadrics n :=
    dimSym2_eq_add_ideal n (Nat.le_trans (by decide : 3 ≤ 4) hn)
  have hsub : dimSym2 n - dimIdealQuadrics n = 2 * n := by omega
  rw [hsub]
  unfold dimIdealQuadrics
  have hdiv : n * (n - 3) / 2 * 2 = n * (n - 3) :=
    Nat.div_mul_cancel (nat_mul_sub3_even n)
  calc n * (n - 3) / 2 * (2 * n)
      = (n * (n - 3) / 2 * 2) * n := by ring
    _ = n * (n - 3) * n := by rw [hdiv]
    _ = n ^ 2 * (n - 3) := by ring

private lemma part1 :
    (∀ n : ℕ, 3 ≤ n → dimSym2 n = 2 * n + dimIdealQuadrics n) ∧
    (dimSym3 3 - 1 = 3 ^ 2 ∧
     dimGrassmannian (dimIdealQuadrics 4) (dimSym2 4) = 4 ^ 2 ∧
     5 * (5 * 4 / 2) - 5 ^ 2 = 5 ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n → 1 + (n ^ 2 - 1) = n ^ 2) ∧
    (∀ n : ℕ, 4 ≤ n →
      dimGrassmannian (dimIdealQuadrics n) (dimSym2 n) = n ^ 2 * (n - 3) ∧
      (dimGrassmannian (dimIdealQuadrics n) (dimSym2 n) = n ^ 2 ↔ n = 4) ∧
      (5 ≤ n → n ^ 2 < dimGrassmannian (dimIdealQuadrics n) (dimSym2 n))) := by
  refine ⟨dimSym2_eq_add_ideal, ⟨by decide, by decide, by decide⟩, ?_, ?_⟩
  · intro n hn
    have h1 : 1 ≤ n ^ 2 := by
      calc 1 = 1 * 1 := rfl
        _ ≤ n * n := Nat.mul_le_mul hn hn
        _ = n ^ 2 := by ring
    omega
  · intro n hn
    have heq := dimGrassmannian_ideal_eq n hn
    have hpos : 0 < n ^ 2 := by
      have : 0 < n := by omega
      exact Nat.pow_pos this
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]
      constructor
      · intro h
        have hmul : n ^ 2 * (n - 3) = n ^ 2 * 1 := by simpa using h
        have h1 : n - 3 = 1 := Nat.eq_of_mul_eq_mul_left hpos hmul
        omega
      · intro h
        rw [h]
        decide
    · intro h5
      rw [heq]
      have hgt : 1 < n - 3 := by omega
      calc n ^ 2 = n ^ 2 * 1 := (Nat.mul_one _).symm
        _ < n ^ 2 * (n - 3) := Nat.mul_lt_mul_of_pos_left hgt hpos

/-! ## Part 2: Explicit n = 4 Jacobi pencil in Gr(2, 10) -/

private lemma part2 :
    (∀ (μ c0 c1 : ℚ), (∀ x, c0 * jacobiQ0 μ x + c1 * jacobiQ1 μ x = 0) → c0 = 0 ∧ c1 = 0) ∧
    (∀ (μ : ℚ) (x : Fin 4 → ℚ),
      jacobiQ0 μ (shift4 x) = jacobiQ1 μ x ∧
      jacobiQ1 μ (shift4 x) = jacobiQ0 μ x ∧
      jacobiQ0 μ (modSign4 x) = jacobiQ0 μ x ∧
      jacobiQ1 μ (modSign4 x) = jacobiQ1 μ x) ∧
    (∀ (μ u v : ℚ),
      det4 (jacobiPencilMat μ u v) = (u ^ 2 - μ ^ 2 * v ^ 2) * (v ^ 2 - μ ^ 2 * u ^ 2)) ∧
    (∀ μ : ℚ,
      (μ ≠ 0 ∧ μ ≠ 1 ∧ μ ≠ -1) ↔
        (μ ≠ -μ ∧ μ * μ ≠ 1 ∧ μ * (-μ) ≠ 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ c0 c1 h
    have h0 := h (fun i => if i = 0 then 1 else 0)
    have h1 := h (fun i => if i = 1 then 1 else 0)
    simp [jacobiQ0, jacobiQ1] at h0 h1
    exact ⟨h0, h1⟩
  · intro μ x
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [jacobiQ0, jacobiQ1, shift4, modSign4] <;> ring
  · intro μ u v
    change u * (v * (u * v - 0 * 0) - 0 * (0 * v - 0 * (μ * u)) + (μ * u) * (0 * 0 - u * (μ * u)))
      - 0 * (0 * (u * v - 0 * 0) - 0 * (μ * v * v - 0 * 0) + (μ * u) * (μ * v * 0 - u * 0))
      + μ * v * (0 * (0 * v - 0 * (μ * u)) - v * (μ * v * v - 0 * 0) + (μ * u) * (μ * v * (μ * u) - 0 * 0))
      - 0 * (0 * (0 * 0 - u * (μ * u)) - v * (μ * v * 0 - u * 0) + 0 * (μ * v * (μ * u) - 0 * 0))
      = (u ^ 2 - μ ^ 2 * v ^ 2) * (v ^ 2 - μ ^ 2 * u ^ 2)
    ring
  · intro μ
    constructor
    · rintro ⟨h0, h1, hm1⟩
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        have hsum : (2 : ℚ) * μ = 0 := by
          calc (2 : ℚ) * μ = μ + μ := by ring
            _ = (-μ) + μ := by rw [← heq]
            _ = 0 := by ring
        have h2ne : (2 : ℚ) ≠ 0 := by decide
        exact h0 ((mul_eq_zero.mp hsum).resolve_left h2ne)
      · intro hsq
        have hfac : (μ - 1) * (μ + 1) = 0 := by
          calc (μ - 1) * (μ + 1) = μ * μ - 1 := by ring
            _ = 1 - 1 := by rw [hsq]
            _ = 0 := by ring
        rcases mul_eq_zero.mp hfac with ha | hb
        · exact h1 (sub_eq_zero.mp ha)
        · exact hm1 (eq_neg_of_add_eq_zero_left hb)
      · intro hneg
        have hsq : μ * μ = -1 := by
          calc μ * μ = -(μ * (-μ)) := by ring
            _ = -1 := by rw [hneg]
        have hnonneg : (0 : ℚ) ≤ μ * μ := mul_self_nonneg μ
        rw [hsq] at hnonneg
        exact absurd hnonneg (by decide)
    · rintro ⟨hneg, hsq, _⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hz
        apply hneg
        rw [hz]
        ring
      · intro h1
        apply hsq
        rw [h1]
        ring
      · intro hm1
        apply hsq
        rw [hm1]
        ring

/-! ## Part 3: Explicit n = 5 Buchsbaum–Eisenbud Pfaffian syzygy and GL_5-equivariance -/

private lemma sum5_mul_left (c : ℚ) (f : Fin 5 → ℚ) :
    sum5 (fun i => c * f i) = c * sum5 f := by
  simp only [sum5]
  ring

private lemma buchsbaum_eisenbud_syzygy (M : Fin 5 → Fin 5 → ℚ) (hM : IsSkew5 M) :
    ∀ i : Fin 5, sum5 (fun j => M i j * pfaff5 M j) = 0 := by
  have hd := hM.1
  have ha := hM.2
  refine fin5_cases ?_ ?_ ?_ ?_ ?_
  · simp only [sum5, pfaff5, hd 0]
    ring
  · simp only [sum5, pfaff5, hd 1, ha 1 0]
    ring
  · simp only [sum5, pfaff5, hd 2, ha 2 0, ha 2 1]
    ring
  · simp only [sum5, pfaff5, hd 3, ha 3 0, ha 3 1, ha 3 2]
    ring
  · simp only [sum5, pfaff5, hd 4, ha 4 0, ha 4 1, ha 4 2, ha 4 3]
    ring

private lemma conj5_diag5 (d : Fin 5 → ℚ) (M : Fin 5 → Fin 5 → ℚ) (i j : Fin 5) :
    conj5 (diag5 d) M i j = d i * M i j * d j := by
  revert i j
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    simp [conj5, diag5, sum5]

private lemma diag5_equiv (d : Fin 5 → ℚ) :
    IsPfaffEquiv5 (diag5 d) (d 0 * d 1 * d 2 * d 3 * d 4) := by
  intro M _ j
  revert j
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    simp only [sum5, diag5, pfaff5, conj5_diag5] <;>
    simp <;>
    ring

private lemma sum5_shear5_mul (a b : Fin 5) (t : ℚ) (f : Fin 5 → ℚ) (j : Fin 5) :
    sum5 (fun k => shear5 a b t k j * f k) = f j + (if j = b then t * f a else 0) := by
  revert a b j
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    simp [sum5, shear5] <;>
    ring

private lemma sum5_shear5_right (a b : Fin 5) (t : ℚ) (f : Fin 5 → ℚ) (i : Fin 5) :
    sum5 (fun p => shear5 a b t i p * f p) = f i + (if i = a then t * f b else 0) := by
  revert a b i
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    simp [sum5, shear5] <;>
    ring

private lemma conj5_shear5_skew (a b : Fin 5) (t : ℚ) (M : Fin 5 → Fin 5 → ℚ) (hM : IsSkew5 M)
    (i j : Fin 5) :
    conj5 (shear5 a b t) M i j =
      M i j + (if i = a then t * M b j else 0) + (if j = a then t * M i b else 0) := by
  have hinner : ∀ p : Fin 5,
      sum5 (fun q => shear5 a b t i p * M p q * shear5 a b t j q) =
        shear5 a b t i p * (M p j + (if j = a then t * M p b else 0)) := by
    intro p
    have h1 : sum5 (fun q => shear5 a b t i p * M p q * shear5 a b t j q) =
        shear5 a b t i p * sum5 (fun q => shear5 a b t j q * M p q) := by
      simp only [sum5]
      ring
    rw [h1, sum5_shear5_right]
  unfold conj5
  simp only [hinner]
  rw [sum5_shear5_right]
  split_ifs with hi hj
  · rw [hi, hj, hM.1 b]
    ring
  · ring
  · ring
  · ring

private lemma shear5_equiv_case (a b : Fin 5) (hab : a ≠ b) (t : ℚ) :
    IsPfaffEquiv5 (shear5 a b t) 1 := by
  intro M hM j
  have hd := hM.1
  have ha := hM.2
  rw [sum5_shear5_mul, one_mul]
  revert a b hab j
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    intro hab <;>
    first
    | exact absurd rfl hab
    | (refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
        simp only [pfaff5, conj5_shear5_skew _ _ _ _ hM] <;>
        simp only [hd 0, hd 1, hd 2, hd 3, hd 4,
          ha 1 0, ha 2 0, ha 2 1, ha 3 0, ha 3 1, ha 3 2, ha 4 1, ha 4 2, ha 4 3] <;>
        simp <;>
        ring)

private lemma conj5_isSkew5 (g M : Fin 5 → Fin 5 → ℚ) (hM : IsSkew5 M) :
    IsSkew5 (conj5 g M) := by
  have hd := hM.1
  have ha := hM.2
  constructor
  · intro i
    simp only [conj5, sum5, hd 0, hd 1, hd 2, hd 3, hd 4,
      ha 1 0, ha 2 0, ha 2 1, ha 3 0, ha 3 1, ha 3 2, ha 4 0, ha 4 1, ha 4 2, ha 4 3]
    ring
  · intro i j
    simp only [conj5, sum5, hd 0, hd 1, hd 2, hd 3, hd 4,
      ha 1 0, ha 2 0, ha 2 1, ha 3 0, ha 3 1, ha 3 2, ha 4 0, ha 4 1, ha 4 2, ha 4 3]
    ring

private lemma conj5_mul5 (g1 g2 M : Fin 5 → Fin 5 → ℚ) :
    conj5 (mul5 g1 g2) M = conj5 g1 (conj5 g2 M) := by
  funext i j
  simp only [conj5, mul5, sum5]
  ring

private lemma mul5_equiv (g1 g2 : Fin 5 → Fin 5 → ℚ) (δ1 δ2 : ℚ)
    (h1 : IsPfaffEquiv5 g1 δ1) (h2 : IsPfaffEquiv5 g2 δ2) :
    IsPfaffEquiv5 (mul5 g1 g2) (δ1 * δ2) := by
  intro M hM j
  rw [conj5_mul5]
  have hstep1 :
      sum5 (fun k => mul5 g1 g2 k j * pfaff5 (conj5 g1 (conj5 g2 M)) k) =
      sum5 (fun p => g2 p j * sum5 (fun k => g1 k p * pfaff5 (conj5 g1 (conj5 g2 M)) k)) := by
    simp only [mul5, sum5]
    ring
  rw [hstep1]
  have hskew2 : IsSkew5 (conj5 g2 M) := conj5_isSkew5 g2 M hM
  have hinner :
      (fun p => g2 p j * sum5 (fun k => g1 k p * pfaff5 (conj5 g1 (conj5 g2 M)) k)) =
      (fun p => δ1 * (g2 p j * pfaff5 (conj5 g2 M) p)) := by
    funext p
    rw [h1 (conj5 g2 M) hskew2 p]
    ring
  rw [hinner, sum5_mul_left, h2 M hM j]
  ring

private lemma sum5_id5_mul (m : Fin 5) (f : Fin 5 → ℚ) :
    sum5 (fun k => id5 k m * f k) = f m := by
  revert m
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;> simp [sum5, id5]

private lemma pfaff5_zero_locus_inv (g gInv M : Fin 5 → Fin 5 → ℚ) (δ : ℚ)
    (hM : IsSkew5 M) (hinv : mul5 g gInv = id5) (heq : IsPfaffEquiv5 g δ) (hδ : δ ≠ 0) :
    (∀ j : Fin 5, pfaff5 M j = 0) ↔ (∀ k : Fin 5, pfaff5 (conj5 g M) k = 0) := by
  constructor
  · intro hzero m
    have hsum0 : sum5 (fun j => sum5 (fun k => g k j * pfaff5 (conj5 g M) k) * gInv j m) = 0 := by
      have hf : (fun j => sum5 (fun k => g k j * pfaff5 (conj5 g M) k) * gInv j m) = (fun _ => 0) := by
        funext j
        rw [heq M hM j, hzero j]
        ring
      rw [hf]
      simp [sum5]
    have hrearr :
        sum5 (fun j => sum5 (fun k => g k j * pfaff5 (conj5 g M) k) * gInv j m) =
        sum5 (fun k => mul5 g gInv k m * pfaff5 (conj5 g M) k) := by
      simp only [mul5, sum5]
      ring
    rw [hrearr, hinv, sum5_id5_mul] at hsum0
    exact hsum0
  · intro hzero j
    have h1 := heq M hM j
    have hsum0 : sum5 (fun k => g k j * pfaff5 (conj5 g M) k) = 0 := by
      have hf : (fun k => g k j * pfaff5 (conj5 g M) k) = (fun _ => 0) := by
        funext k
        rw [hzero k]
        ring
      rw [hf]
      simp [sum5]
    rw [hsum0] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hδ

private lemma part3 :
    (∀ (M : Fin 5 → Fin 5 → ℚ), IsSkew5 M →
      ∀ i : Fin 5, sum5 (fun j => M i j * pfaff5 M j) = 0) ∧
    (∀ d : Fin 5 → ℚ, IsPfaffEquiv5 (diag5 d) (d 0 * d 1 * d 2 * d 3 * d 4)) ∧
    (∀ (a b : Fin 5), a ≠ b → ∀ t : ℚ, IsPfaffEquiv5 (shear5 a b t) 1) ∧
    (∀ (g1 g2 : Fin 5 → Fin 5 → ℚ) (δ1 δ2 : ℚ),
      IsPfaffEquiv5 g1 δ1 → IsPfaffEquiv5 g2 δ2 →
      IsPfaffEquiv5 (mul5 g1 g2) (δ1 * δ2)) ∧
    (∀ (g gInv M : Fin 5 → Fin 5 → ℚ) (δ : ℚ),
      IsSkew5 M → mul5 g gInv = id5 → IsPfaffEquiv5 g δ → δ ≠ 0 →
      ((∀ j : Fin 5, pfaff5 M j = 0) ↔ (∀ k : Fin 5, pfaff5 (conj5 g M) k = 0))) :=
  ⟨buchsbaum_eisenbud_syzygy, diag5_equiv, shear5_equiv_case, mul5_equiv, pfaff5_zero_locus_inv⟩

/-! ## Part 4: Explicit Klein–Bianchi elliptic normal quintic E_λ and Néron 5-gon boundary -/

private lemma kleinMat_isSkew5 (lam : ℚ) (x : Fin 5 → ℚ) : IsSkew5 (kleinMat lam x) := by
  constructor
  · refine fin5_cases rfl rfl rfl rfl rfl
  · refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
      refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
      first | rfl | exact neg_zero.symm | exact (neg_neg _).symm

private lemma pfaff5_kleinMat (lam : ℚ) (x : Fin 5 → ℚ) :
    ∀ i : Fin 5,
      pfaff5 (kleinMat lam x) i =
        x (i + 1) * x (i + 4) - lam ^ 2 * x (i + 2) * x (i + 3) - lam * x i * x i := by
  refine fin5_cases ?_ ?_ ?_ ?_ ?_
  · change x 4 * x 1 - (lam * x 2) * (lam * x 3) + (-(lam * x 0)) * x 0 =
      x 1 * x 4 - lam ^ 2 * x 2 * x 3 - lam * x 0 * x 0; ring
  · change -((lam * x 1) * x 1 - (-(lam * x 4)) * (lam * x 3) + (-x 2) * x 0) =
      x 2 * x 0 - lam ^ 2 * x 3 * x 4 - lam * x 1 * x 1; ring
  · change x 3 * x 1 - (-(lam * x 4)) * (-(lam * x 0)) + (-x 2) * (lam * x 2) =
      x 3 * x 1 - lam ^ 2 * x 4 * x 0 - lam * x 2 * x 2; ring
  · change -(x 3 * (lam * x 3) - (lam * x 1) * (-(lam * x 0)) + (-x 2) * x 4) =
      x 4 * x 2 - lam ^ 2 * x 0 * x 1 - lam * x 3 * x 3; ring
  · change x 3 * x 0 - (lam * x 1) * (lam * x 2) + (-(lam * x 4)) * x 4 =
      x 0 * x 3 - lam ^ 2 * x 1 * x 2 - lam * x 4 * x 4; ring

private lemma pfaff5_kleinMat_shift5 (lam : ℚ) (x : Fin 5 → ℚ) :
    ∀ i : Fin 5,
      pfaff5 (kleinMat lam (shift5 x)) i = pfaff5 (kleinMat lam x) (i + 1) := by
  refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
    (rw [pfaff5_kleinMat, pfaff5_kleinMat]; rfl)

private lemma pfaff5_kleinMat_linIndep (lam : ℚ) (hlam : lam ≠ 0) (c : Fin 5 → ℚ)
    (h : ∀ x : Fin 5 → ℚ, sum5 (fun i => c i * pfaff5 (kleinMat lam x) i) = 0) :
    ∀ i : Fin 5, c i = 0 := by
  intro i
  have heval := h (fun k => if k = i then 1 else 0)
  have hsingle : sum5 (fun j => c j * pfaff5 (kleinMat lam (fun k => if k = i then 1 else 0)) j) =
      -(lam * c i) := by
    clear heval
    simp only [sum5, pfaff5_kleinMat]
    revert i
    refine fin5_cases ?_ ?_ ?_ ?_ ?_ <;>
      (simp; ring)
  rw [hsingle] at heval
  have hmul : lam * c i = 0 := by
    calc lam * c i = -(-(lam * c i)) := by ring
      _ = -0 := by rw [heval]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left hlam

private lemma kleinMat_zero_neron5 (x : Fin 5 → ℚ) :
    (∀ i : Fin 5, pfaff5 (kleinMat 0 x) i = 0) ↔ ∃ k : Fin 5, onNeronLine5 k x := by
  constructor
  · intro h
    have h0 : x 1 * x 4 = 0 := by
      have := h 0; rw [pfaff5_kleinMat] at this; simpa using this
    have h1 : x 2 * x 0 = 0 := by
      have := h 1; rw [pfaff5_kleinMat] at this; simpa using this
    have h2 : x 3 * x 1 = 0 := by
      have := h 2; rw [pfaff5_kleinMat] at this; simpa using this
    have h3 : x 4 * x 2 = 0 := by
      have := h 3; rw [pfaff5_kleinMat] at this; simpa using this
    have h4 : x 0 * x 3 = 0 := by
      have := h 4; rw [pfaff5_kleinMat] at this; simpa using this
    by_cases hx0 : x 0 = 0
    · by_cases hx1 : x 1 = 0
      · rcases mul_eq_zero.mp h3 with hx4 | hx2
        · exact ⟨2, hx4, hx0, hx1⟩
        · exact ⟨3, hx0, hx1, hx2⟩
      · have hx3 : x 3 = 0 := (mul_eq_zero.mp h2).resolve_right hx1
        have hx4 : x 4 = 0 := (mul_eq_zero.mp h0).resolve_left hx1
        exact ⟨1, hx3, hx4, hx0⟩
    · have hx2 : x 2 = 0 := (mul_eq_zero.mp h1).resolve_right hx0
      have hx3 : x 3 = 0 := (mul_eq_zero.mp h4).resolve_left hx0
      rcases mul_eq_zero.mp h0 with hx1 | hx4
      · exact ⟨4, hx1, hx2, hx3⟩
      · exact ⟨0, hx2, hx3, hx4⟩
  · have hp : ∀ i : Fin 5, pfaff5 (kleinMat 0 x) i = x (i + 1) * x (i + 4) := by
      intro i; rw [pfaff5_kleinMat]; ring
    rintro ⟨k, hk⟩
    revert k hk
    refine fin5_cases ?_ ?_ ?_ ?_ ?_
    · rintro ⟨h2, h3, h4⟩
      change x 2 = 0 at h2; change x 3 = 0 at h3; change x 4 = 0 at h4
      refine fin5_cases ?_ ?_ ?_ ?_ ?_
      · rw [hp]; change x 1 * x 4 = 0; rw [h4]; ring
      · rw [hp]; change x 2 * x 0 = 0; rw [h2]; ring
      · rw [hp]; change x 3 * x 1 = 0; rw [h3]; ring
      · rw [hp]; change x 4 * x 2 = 0; rw [h4]; ring
      · rw [hp]; change x 0 * x 3 = 0; rw [h3]; ring
    · rintro ⟨h3, h4, h0⟩
      change x 3 = 0 at h3; change x 4 = 0 at h4; change x 0 = 0 at h0
      refine fin5_cases ?_ ?_ ?_ ?_ ?_
      · rw [hp]; change x 1 * x 4 = 0; rw [h4]; ring
      · rw [hp]; change x 2 * x 0 = 0; rw [h0]; ring
      · rw [hp]; change x 3 * x 1 = 0; rw [h3]; ring
      · rw [hp]; change x 4 * x 2 = 0; rw [h4]; ring
      · rw [hp]; change x 0 * x 3 = 0; rw [h0]; ring
    · rintro ⟨h4, h0, h1⟩
      change x 4 = 0 at h4; change x 0 = 0 at h0; change x 1 = 0 at h1
      refine fin5_cases ?_ ?_ ?_ ?_ ?_
      · rw [hp]; change x 1 * x 4 = 0; rw [h1]; ring
      · rw [hp]; change x 2 * x 0 = 0; rw [h0]; ring
      · rw [hp]; change x 3 * x 1 = 0; rw [h1]; ring
      · rw [hp]; change x 4 * x 2 = 0; rw [h4]; ring
      · rw [hp]; change x 0 * x 3 = 0; rw [h0]; ring
    · rintro ⟨h0, h1, h2⟩
      change x 0 = 0 at h0; change x 1 = 0 at h1; change x 2 = 0 at h2
      refine fin5_cases ?_ ?_ ?_ ?_ ?_
      · rw [hp]; change x 1 * x 4 = 0; rw [h1]; ring
      · rw [hp]; change x 2 * x 0 = 0; rw [h2]; ring
      · rw [hp]; change x 3 * x 1 = 0; rw [h1]; ring
      · rw [hp]; change x 4 * x 2 = 0; rw [h2]; ring
      · rw [hp]; change x 0 * x 3 = 0; rw [h0]; ring
    · rintro ⟨h1, h2, h3⟩
      change x 1 = 0 at h1; change x 2 = 0 at h2; change x 3 = 0 at h3
      refine fin5_cases ?_ ?_ ?_ ?_ ?_
      · rw [hp]; change x 1 * x 4 = 0; rw [h1]; ring
      · rw [hp]; change x 2 * x 0 = 0; rw [h2]; ring
      · rw [hp]; change x 3 * x 1 = 0; rw [h3]; ring
      · rw [hp]; change x 4 * x 2 = 0; rw [h2]; ring
      · rw [hp]; change x 0 * x 3 = 0; rw [h3]; ring

private lemma part4 :
    (∀ (lam : ℚ) (x : Fin 5 → ℚ), IsSkew5 (kleinMat lam x)) ∧
    (∀ (lam : ℚ) (x : Fin 5 → ℚ) (i : Fin 5),
      pfaff5 (kleinMat lam x) i =
        x (i + 1) * x (i + 4) - lam ^ 2 * x (i + 2) * x (i + 3) - lam * x i * x i) ∧
    (∀ (lam : ℚ) (x : Fin 5 → ℚ) (i : Fin 5),
      pfaff5 (kleinMat lam (shift5 x)) i = pfaff5 (kleinMat lam x) (i + 1)) ∧
    (∀ (lam : ℚ), lam ≠ 0 → ∀ c : Fin 5 → ℚ,
      (∀ x : Fin 5 → ℚ, sum5 (fun i => c i * pfaff5 (kleinMat lam x) i) = 0) →
      ∀ i : Fin 5, c i = 0) ∧
    (∀ x : Fin 5 → ℚ,
      (∀ i : Fin 5, pfaff5 (kleinMat 0 x) i = 0) ↔ ∃ k : Fin 5, onNeronLine5 k x) :=
  ⟨kleinMat_isSkew5, pfaff5_kleinMat, pfaff5_kleinMat_shift5, pfaff5_kleinMat_linIndep,
   kleinMat_zero_neron5⟩

end OMA.P_mo_233083

theorem OMA.solution : type_of% @OMA.S_mo_233083.main :=
  ⟨OMA.P_mo_233083.part1,
   OMA.P_mo_233083.part2,
   OMA.P_mo_233083.part3,
   OMA.P_mo_233083.part4⟩
