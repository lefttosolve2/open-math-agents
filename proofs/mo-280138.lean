import OMAStatements.S_mo_280138

open OMA.S_mo_280138

private theorem snd_mul_at (s : K) (a b : Alg s) (i : Fin 3) :
    (a * b).snd i =
      a.fst * b.snd i + b.fst * a.snd i + radMul s a.snd b.snd i := rfl

private theorem square_zero_coords (a : Alg 1) (ha : a * a = 0) :
    a.fst = 0 ∧ a.snd 0 = 0 ∧ a.snd 1 = 0 := by
  have h0 : a.fst * a.fst = 0 := congrArg (fun b : Alg 1 => b.fst) ha
  have h0' : a.fst = 0 := (mul_eq_zero.mp h0).elim id id
  have h2 : (a * a).snd 2 = 0 := congrArg (fun b : Alg 1 => b.snd 2) ha
  rw [snd_mul_at] at h2
  have h3 : a.snd 0 * a.snd 0 + a.snd 1 * a.snd 1 = 0 := by
    simpa [h0', radMul] using h2
  have hf : ∀ x y : K, x * x + y * y = 0 → x = 0 ∧ y = 0 := by decide
  exact ⟨h0', hf _ _ h3⟩

private theorem square_zero_pair (a b : Alg 1) (ha : a * a = 0) (hb : b * b = 0) :
    a * b = 0 := by
  obtain ⟨a0, a1, a2⟩ := square_zero_coords a ha
  obtain ⟨b0, b1, b2⟩ := square_zero_coords b hb
  apply Unitization.ext
  · simp [a0]
  · funext i
    change (a * b).snd i = 0
    simp [snd_mul_at, radMul, a0, a1, a2, b0, b1, b2]

private theorem not_iso : ¬ Nonempty (Alg (-1) ≃ₐ[K] Alg 1) := by
  let a : Alg (-1) := ⟨(0, ![1,1,0])⟩
  let b : Alg (-1) := ⟨(0, ![1,-1,0])⟩
  have ha : a * a = 0 := by
    apply Unitization.ext
    · change (0 : K) * 0 = 0
      decide
    · funext i
      change _ = (0 : K)
      rw [snd_mul_at]
      fin_cases i <;> decide
  have hb : b * b = 0 := by
    apply Unitization.ext
    · change (0 : K) * 0 = 0
      decide
    · funext i
      change _ = (0 : K)
      rw [snd_mul_at]
      fin_cases i <;> decide
  have hab : a * b ≠ 0 := by
    intro h
    have h2 : (a * b).snd 2 = 0 := congrArg (fun c : Alg (-1) => c.snd 2) h
    rw [snd_mul_at] at h2
    exact (by decide : ¬ ((0 : K) * 0 + 0 * 0 + (1*1 + (-1)*1*(-1)) = 0)) h2
  rintro ⟨e⟩
  have h := square_zero_pair (e a) (e b) (by rw [← map_mul, ha, map_zero])
    (by rw [← map_mul, hb, map_zero])
  apply hab
  apply e.injective
  simpa only [map_mul, map_zero] using h

private theorem pairing_nondegenerate (s : K) (hs : s ≠ 0) (a : Alg s)
    (h : ∀ b, pairing s a b = 0) : a = 0 := by
  have h3 := h (1 : Alg s)
  simp [pairing] at h3
  have h0 := h (⟨(0, ![0,0,1])⟩ : Alg s)
  have h1 := h (⟨(0, ![1,0,0])⟩ : Alg s)
  have h2 := h (⟨(0, ![0,1,0])⟩ : Alg s)
  simp only [pairing, snd_mul_at, radMul] at h0 h1 h2
  change a.fst * 1 + 0 * a.snd 2 + (a.snd 0 * 0 + s * a.snd 1 * 0) = 0 at h0
  change a.fst * 0 + 0 * a.snd 2 + (a.snd 0 * 1 + s * a.snd 1 * 0) = 0 at h1
  change a.fst * 0 + 0 * a.snd 2 + (a.snd 0 * 0 + s * a.snd 1 * 1) = 0 at h2
  simp [hs] at h0 h1 h2
  apply Unitization.ext h0
  funext i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

private theorem alg_finrank (s : K) : Module.finrank K (Alg s) = 4 := by
  rw [(Unitization.linearEquiv K K (Rad s)).finrank_eq]
  change Module.finrank K (K × (Fin 3 → K)) = 4
  simp

private theorem isUnit_iff_fst (s : K) (a : Alg s) : IsUnit a ↔ a.fst ≠ 0 := by
  constructor
  · intro h
    exact (isUnit_iff_ne_zero.mp (h.map (Unitization.fstHom K (Rad s))))
  · intro h
    rw [← Unitization.inl_fst_add_inr_snd_eq a]
    apply IsNilpotent.isUnit_add_left_of_commute _ _ (Commute.all _ _)
    · refine ⟨3, ?_⟩
      change ((a.snd : Alg s) ^ (2 + 1)) = 0
      rw [pow_succ, pow_two,
        ← Unitization.inr_mul, ← Unitization.inr_mul]
      have hz : (a.snd * a.snd) * a.snd = 0 := by
        funext i
        change radMul s (radMul s a.snd a.snd) a.snd i = 0
        simp [radMul]
      rw [hz, Unitization.inr_zero]
    · exact (isUnit_iff_ne_zero.mpr h).map (Unitization.inlRingHom K (Rad s))

private theorem alg_local (s : K) : IsLocalRing (Alg s) := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  simp only [mem_nonunits_iff, isUnit_iff_fst, not_not] at ha hb ⊢
  simp [ha, hb]

private def yCount : (n : ℕ) → Word n → ℕ
  | 0, _ => 0
  | n + 1, (x,w) => (if x = 1 then 1 else 0) + yCount n w

private def signWeight (offset : ℕ) (n : ℕ) (w : Word n) : K :=
  (-1 : K) ^ ((offset + yCount n w) / 2)

private theorem signWeight_ne_zero (offset n : ℕ) (w : Word n) :
    signWeight offset n w ≠ 0 := by
  simp [signWeight]

private theorem signWeight_cons (offset n : ℕ) (x : Fin 3) (w : Word n) :
    signWeight offset (n + 1) (x,w) =
    signWeight (offset + if x = 1 then 1 else 0) n w := by
  simp only [signWeight, yCount, Nat.add_assoc]

private theorem coeff_intertwines (offset n : ℕ) (z x y : Fin 3) (w : Word n) :
    signWeight offset (n + 1) (z,w) * coeff (-1) z x y =
      coeff 1 z x y * signWeight offset (n + 2) (x,y,w) := by
  by_cases h : z = 2 ∧ x = y
  · obtain ⟨rfl, rfl⟩ := h
    fin_cases x
    · simp [coeff, signWeight, yCount]
    · have hd : (offset + (1 + (1 + yCount n w))) / 2 =
          (offset + yCount n w) / 2 + 1 := by omega
      simp [coeff, signWeight, yCount, hd, pow_succ]
    · simp [coeff]
  · simp [coeff, h]

private theorem bar_intertwines (n : ℕ) (offset : ℕ) (v : Word n) (w : Word (n + 1)) :
    signWeight offset n v * bar (-1) n v w =
      bar 1 n v w * signWeight offset (n + 1) w := by
  induction n generalizing offset with
  | zero => simp [bar]
  | succ n ih =>
    obtain ⟨z,v⟩ := v
    obtain ⟨x,y,w⟩ := w
    simp only [bar, mul_sub, sub_mul]
    congr 1
    · by_cases h : v = w
      · subst v
        simpa using coeff_intertwines offset n z x y w
      · simp [h]
    · by_cases h : z = x
      · subst z
        simp only [if_true]
        rw [signWeight_cons offset n x v, signWeight_cons offset (n + 1) x (y,w)]
        exact ih _ v (y,w)
      · simp [h]

private theorem bar_rank (n : ℕ) : (bar (-1) n).rank = (bar 1 n).rank := by
  classical
  let P := Matrix.diagonal (signWeight 0 n)
  let Q := Matrix.diagonal (signWeight 0 (n + 1))
  have hP : P.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => signWeight_ne_zero 0 n w
  have hQ : Q.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => signWeight_ne_zero 0 (n + 1) w
  have h : P * bar (-1) n = bar 1 n * Q := by
    ext v w
    simpa [P, Q, Matrix.diagonal_mul, Matrix.mul_diagonal] using bar_intertwines n 0 v w
  calc
    (bar (-1) n).rank = (P * bar (-1) n).rank :=
      (Matrix.rank_mul_eq_right_of_det_ne_zero P _ hP).symm
    _ = (bar 1 n * Q).rank := congrArg Matrix.rank h
    _ = (bar 1 n).rank := Matrix.rank_mul_eq_left_of_det_ne_zero Q _ hQ

private theorem betti_eq (n : ℕ) : betti (-1) n = betti 1 n := by
  simp [betti, bar_rank]

private theorem syzygy_eq (freeDim startDim n : ℕ) :
    syzygy (-1) freeDim startDim n = syzygy 1 freeDim startDim n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [syzygy, betti_eq, ih]

theorem OMA.solution : type_of% @OMA.S_mo_280138.main := by
  exact ⟨not_iso, fun s => ⟨alg_local s, alg_finrank s⟩, pairing_nondegenerate,
    fun n => ⟨syzygy_eq 4 1 n, syzygy_eq 16 4 n⟩⟩
