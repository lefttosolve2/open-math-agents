import OMAStatements.S_mo_446769

namespace OMA.W3M446769

open OMA.S_mo_446769

abbrev A (K : Type) [Field K] := FreeAlgebra K (Fin 2)
abbrev V (K : Type) [Field K] := Fin 9 → K

def X (K : Type) [Field K] : A K := FreeAlgebra.ι K 0
def Y (K : Type) [Field K] : A K := FreeAlgebra.ι K 1

def Irel (K : Type) [Field K] : TwoSidedIdeal (A K) :=
  TwoSidedIdeal.span {X K * Y K - (-1 : K) • (Y K * X K), Y K * Y K + X K * X K * X K}

noncomputable def pi (K : Type) [Field K] : A K →ₐ[K] (Irel K).ringCon.Quotient :=
  RingCon.mkₐ K (Irel K).ringCon

lemma memI (K : Type) [Field K] (a : A K) : a ∈ Irel K ↔ pi K a = 0 := by
  conv_lhs => rw [← TwoSidedIdeal.ker_ringCon_mk' (Irel K)]
  exact TwoSidedIdeal.mem_ker _

/-! relations in a ring Q with R P = - P R and R R = - P P P -/
section Q
variable {K : Type} [Field K] {Q : Type} [Ring Q] [Algebra K Q] {P R : Q}

lemma qRRP (hA : R * P = -(P * R)) (z : Q) : R * (P * z) = -(P * (R * z)) := by
  rw [← mul_assoc, hA, neg_mul, mul_assoc]

lemma qF3 (h2 : (2 : K) ≠ 0) (hA : R * P = -(P * R)) (hB : R * R = -(P * (P * P))) :
    P * (P * (P * R)) = 0 := by
  have e1 : P * (P * (P * R)) = R * (P * (P * P)) := by
    calc P * (P * (P * R)) = (P * (P * P)) * R := by simp only [mul_assoc]
      _ = (-(R * R)) * R := by rw [hB, neg_neg]
      _ = R * (-(R * R)) := by rw [neg_mul, mul_neg, mul_assoc]
      _ = R * (P * (P * P)) := by rw [hB, neg_neg]
  have e2 : R * (P * (P * P)) = -(P * (P * (P * R))) := by
    simp only [qRRP hA, hA, mul_neg, neg_neg]
  have e3 : (2 : K) • (P * (P * (P * R))) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [e1]
    rw [e2, add_neg_cancel]
  calc P * (P * (P * R)) = ((2 : K)⁻¹ * 2) • (P * (P * (P * R))) := by
        rw [inv_mul_cancel₀ h2, one_smul]
    _ = (2 : K)⁻¹ • ((2 : K) • (P * (P * (P * R)))) := by rw [mul_smul]
    _ = 0 := by rw [e3, smul_zero]

lemma qF6 (h2 : (2 : K) ≠ 0) (hA : R * P = -(P * R)) (hB : R * R = -(P * (P * P))) :
    P * (P * (P * (P * (P * P)))) = 0 := by
  have e2 : R * (P * (P * P)) = 0 := by
    simp only [qRRP hA, hA, mul_neg, neg_neg, qF3 h2 hA hB, neg_zero]
  calc P * (P * (P * (P * (P * P)))) = (P * (P * P)) * (P * (P * P)) := by
        simp only [mul_assoc]
    _ = (-(R * R)) * (P * (P * P)) := by rw [hB, neg_neg]
    _ = -(R * (R * (P * (P * P)))) := by rw [neg_mul, mul_assoc]
    _ = 0 := by rw [e2, mul_zero, neg_zero]

end Q

lemma rels (K : Type) [Field K] :
    pi K (Y K) * pi K (X K) = -(pi K (X K) * pi K (Y K)) ∧
    pi K (Y K) * pi K (Y K) = -(pi K (X K) * (pi K (X K) * pi K (X K))) := by
  have g1 : pi K (X K * Y K - (-1 : K) • (Y K * X K)) = 0 :=
    (memI K _).mp (TwoSidedIdeal.subset_span (Set.mem_insert _ _))
  have g2 : pi K (Y K * Y K + X K * X K * X K) = 0 :=
    (memI K _).mp (TwoSidedIdeal.subset_span (Set.mem_insert_of_mem _ rfl))
  rw [map_sub, map_smul, map_mul, map_mul, neg_one_smul, sub_neg_eq_add] at g1
  rw [map_add, map_mul, map_mul, map_mul, mul_assoc] at g2
  exact ⟨eq_neg_of_add_eq_zero_left ((add_comm _ _).trans g1), eq_neg_of_add_eq_zero_left g2⟩

/-- left multiplication by x on the basis 1, x, x^2, x^3, x^4, x^5, y, xy, x^2y -/
def Lx (K : Type) [Field K] : Module.End K (V K) :=
  LinearMap.pi ![0, LinearMap.proj 0, LinearMap.proj 1, LinearMap.proj 2, LinearMap.proj 3,
    LinearMap.proj 4, 0, LinearMap.proj 6, LinearMap.proj 7]

/-- left multiplication by y on the same basis -/
def Ly (K : Type) [Field K] : Module.End K (V K) :=
  LinearMap.pi ![0, 0, 0, -LinearMap.proj 6, LinearMap.proj 7, -LinearMap.proj 8,
    LinearMap.proj 0, -LinearMap.proj 1, LinearMap.proj 2]

noncomputable def rho (K : Type) [Field K] : A K →ₐ[K] Module.End K (V K) :=
  FreeAlgebra.lift K ![Lx K, Ly K]

lemma rho_X (K : Type) [Field K] : rho K (X K) = Lx K := by simp [rho, X]
lemma rho_Y (K : Type) [Field K] : rho K (Y K) = Ly K := by simp [rho, Y]

lemma LxLy (K : Type) [Field K] : Lx K * Ly K - (-1 : K) • (Ly K * Lx K) = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> simp [Lx, Ly]

lemma LyLx3 (K : Type) [Field K] : Ly K * Ly K + Lx K * Lx K * Lx K = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  fin_cases i <;> simp [Lx, Ly]

lemma rho_I (K : Type) [Field K] (a : A K) (ha : a ∈ Irel K) : rho K a = 0 := by
  have hle : Irel K ≤ TwoSidedIdeal.ker (rho K) := by
    rw [Irel, TwoSidedIdeal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    rcases hz with rfl | rfl
    · rw [map_sub, map_smul, map_mul, map_mul, rho_X, rho_Y]
      exact LxLy K
    · rw [map_add, map_mul, map_mul, map_mul, rho_X, rho_Y]
      exact LyLx3 K
  exact (TwoSidedIdeal.mem_ker _).mp (hle ha)

def e0 (K : Type) [Field K] : V K := Pi.single 0 1

noncomputable def phi (K : Type) [Field K] (a : A K) : V K := rho K a (e0 K)

/-- the normal form section V -> A -/
def sig (K : Type) [Field K] (v : V K) : A K :=
  v 0 • (1 : A K) + v 1 • X K + v 2 • (X K * X K) + v 3 • (X K * X K * X K) +
    v 4 • (X K * X K * X K * X K) + v 5 • (X K * X K * X K * X K * X K) + v 6 • Y K +
    v 7 • (X K * Y K) + v 8 • (X K * X K * Y K)

lemma sig_smul (K : Type) [Field K] (r : K) (v : V K) : sig K (r • v) = r • sig K v := by
  simp only [sig, Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

lemma sig_add (K : Type) [Field K] (u w : V K) : sig K (u + w) = sig K u + sig K w := by
  simp only [sig, Pi.add_apply, add_smul]
  abel

lemma sig_zero (K : Type) [Field K] : sig K 0 = 0 := by simp [sig]

lemma sig_e0 (K : Type) [Field K] : sig K (e0 K) = 1 := by simp [sig, e0]

lemma phi_sig (K : Type) [Field K] (v : V K) : phi K (sig K v) = v := by
  funext i
  fin_cases i <;> simp [phi, sig, e0, rho_X, rho_Y, Lx, Ly, Module.End.mul_apply]

lemma sig_eq_zero (K : Type) [Field K] (w : V K) (h : pi K (sig K w) = 0) : w = 0 := by
  have h' := rho_I K _ ((memI K _).mpr h)
  have := phi_sig K w
  simp only [phi, h', LinearMap.zero_apply] at this
  exact this.symm

lemma keyX (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (v : V K) :
    pi K (X K * sig K v) = pi K (sig K (Lx K v)) := by
  obtain ⟨hA, hB⟩ := rels K
  simp only [sig, mul_add, mul_smul_comm, map_add, map_smul, map_mul, map_one, mul_one,
    mul_assoc, qF3 h2 hA hB, qF6 h2 hA hB, smul_zero, add_zero, zero_add]
  simp [Lx]

lemma keyY (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (v : V K) :
    pi K (Y K * sig K v) = pi K (sig K (Ly K v)) := by
  obtain ⟨hA, hB⟩ := rels K
  simp only [sig, mul_add, mul_smul_comm, map_add, map_smul, map_mul, map_one, mul_one,
    mul_assoc, qRRP hA, hA, hB, mul_neg, neg_neg, qF3 h2 hA hB, qF6 h2 hA hB, neg_zero,
    smul_zero, add_zero, zero_add]
  simp [Ly]
  try module

lemma key (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (a : A K) :
    ∀ v : V K, pi K (a * sig K v) = pi K (sig K (rho K a v)) := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro v
    rw [← Algebra.smul_def, AlgHom.commutes, Module.algebraMap_end_apply, sig_smul, map_smul]
  | grade1 i =>
    intro v
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · rw [show FreeAlgebra.ι K ((0 : Fin 2)) = X K from rfl, rho_X]
      exact keyX K h2 v
    · rw [show FreeAlgebra.ι K ((1 : Fin 2)) = Y K from rfl, rho_Y]
      exact keyY K h2 v
  | mul a b ha hb =>
    intro v
    rw [mul_assoc, map_mul (pi K), hb v, ← map_mul (pi K), ha (rho K b v),
      map_mul (rho K), Module.End.mul_apply]
  | add a b ha hb =>
    intro v
    rw [add_mul, map_add (pi K), ha, hb, map_add (rho K), LinearMap.add_apply, sig_add,
      map_add (pi K)]

lemma pi_eq (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (a : A K) :
    pi K a = pi K (sig K (phi K a)) := by
  have := key K h2 a (e0 K)
  rwa [sig_e0, mul_one] at this

/-! the filtration by weight (deg x = 2, deg y = 3) -/

def deg : Fin 9 → ℕ := ![0, 2, 4, 6, 8, 10, 3, 5, 7]

def F (K : Type) [Field K] (d : ℕ) : Submodule K (V K) where
  carrier := {v | ∀ i, deg i < d → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro r a ha i hi
    simp [ha i hi]

lemma F_mono (K : Type) [Field K] {d d' : ℕ} (h : d ≤ d') {v : V K} (hv : v ∈ F K d') :
    v ∈ F K d := fun i hi => hv i (by omega)

lemma F_twelve (K : Type) [Field K] {v : V K} (hv : v ∈ F K 12) : v = 0 := by
  funext i
  apply hv i
  fin_cases i <;> simp [deg]

lemma Lx_F (K : Type) [Field K] (d : ℕ) (v : V K) (hv : v ∈ F K d) : Lx K v ∈ F K (d + 2) := by
  intro i hi
  fin_cases i <;> simp [Lx, deg] at hi ⊢ <;> exact hv _ (by simp [deg]; omega)

lemma Ly_F (K : Type) [Field K] (d : ℕ) (v : V K) (hv : v ∈ F K d) : Ly K v ∈ F K (d + 2) := by
  intro i hi
  fin_cases i <;> simp [Ly, deg] at hi ⊢ <;> exact hv _ (by simp [deg]; omega)

lemma word_cons (K : Type) [Field K] (i : Fin 2) (l : List (Fin 2)) :
    word K (i :: l) = FreeAlgebra.ι K i * word K l := by
  simp [word]

lemma word_append (K : Type) [Field K] (l₁ l₂ : List (Fin 2)) :
    word K (l₁ ++ l₂) = word K l₁ * word K l₂ := by
  simp [word, List.prod_append]

lemma rho_word_F (K : Type) [Field K] (l : List (Fin 2)) :
    ∀ (d : ℕ) (v : V K), v ∈ F K d → rho K (word K l) v ∈ F K (d + 2 * l.length) := by
  induction l with
  | nil =>
    intro d v hv
    simpa [word] using hv
  | cons a l ih =>
    intro d v hv
    have h := ih d v hv
    rw [word_cons, map_mul, Module.End.mul_apply]
    have e2 : d + 2 * (a :: l).length = (d + 2 * l.length) + 2 := by
      simp only [List.length_cons]; ring
    rw [e2]
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> simp) with rfl | rfl
    · rw [show FreeAlgebra.ι K ((0 : Fin 2)) = X K from rfl, rho_X]
      exact Lx_F K _ _ h
    · rw [show FreeAlgebra.ι K ((1 : Fin 2)) = Y K from rfl, rho_Y]
      exact Ly_F K _ _ h

lemma phi_word (K : Type) [Field K] (l : List (Fin 2)) (hl : 6 ≤ l.length) :
    phi K (word K l) = 0 := by
  have h0 : e0 K ∈ F K 0 := fun i hi => absurd hi (Nat.not_lt_zero _)
  have h := rho_word_F K l 0 (e0 K) h0
  exact F_twelve K (F_mono K (by omega) h)

/-! J^m -/

lemma word_mem (K : Type) [Field K] (m : ℕ) (l : List (Fin 2)) (hl : m ≤ l.length) :
    word K l ∈ Jpow K m := by
  unfold Jpow
  exact Submodule.subset_span ⟨l, hl, rfl⟩

lemma Jpow_mul_left (K : Type) [Field K] (m : ℕ) (c : A K) :
    ∀ a ∈ Jpow K m, c * a ∈ Jpow K m := by
  induction c using FreeAlgebra.induction with
  | grade0 r =>
    intro a ha
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ r ha
  | grade1 i =>
    intro a ha
    unfold Jpow at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [← word_cons]
      exact word_mem K m _ (by simp only [List.length_cons]; omega)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | mul a b ha hb =>
    intro z hz
    rw [mul_assoc]
    exact ha _ (hb z hz)
  | add a b ha hb =>
    intro z hz
    rw [add_mul]
    exact Submodule.add_mem _ (ha z hz) (hb z hz)

lemma Jpow_mul_right (K : Type) [Field K] (m : ℕ) (c : A K) :
    ∀ a ∈ Jpow K m, a * c ∈ Jpow K m := by
  induction c using FreeAlgebra.induction with
  | grade0 r =>
    intro a ha
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r ha
  | grade1 i =>
    intro a ha
    unfold Jpow at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      have e : word K l * FreeAlgebra.ι K i = word K (l ++ [i]) := by
        rw [word_append]; simp [word]
      rw [e]
      have hlen : m ≤ (l ++ [i]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      exact word_mem K m _ hlen
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  | mul a b ha hb =>
    intro z hz
    rw [← mul_assoc]
    exact hb _ (ha z hz)
  | add a b ha hb =>
    intro z hz
    rw [mul_add]
    exact Submodule.add_mem _ (ha z hz) (hb z hz)

lemma word_mul_Jpow (K : Type) [Field K] (l₀ : List (Fin 2)) (m n : ℕ)
    (hn : n ≤ l₀.length + m) (j : A K) (hj : j ∈ Jpow K m) :
    word K l₀ * j ∈ Jpow K n ∧ j * word K l₀ ∈ Jpow K n := by
  unfold Jpow at hj
  induction hj using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rw [← word_append, ← word_append]
    exact ⟨word_mem K n _ (by simp only [List.length_append]; omega),
      word_mem K n _ (by simp only [List.length_append]; omega)⟩
  | zero => rw [mul_zero, zero_mul]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2 hy.2⟩
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩

/-! the three parts -/

lemma part1 (K : Type) [Field K] (a : A K) (ha : a ∈ Irel K) : a ∈ Jpow K 2 := by
  let J2 : TwoSidedIdeal (A K) := TwoSidedIdeal.mk' (Jpow K 2 : Set (A K))
    (Submodule.zero_mem _) (fun hx hy => Submodule.add_mem _ hx hy)
    (fun hx => Submodule.neg_mem _ hx) (fun hy => Jpow_mul_left K 2 _ _ hy)
    (fun hx => Jpow_mul_right K 2 _ _ hx)
  have w01 : X K * Y K = word K [0, 1] := by simp [word, X, Y]
  have w10 : Y K * X K = word K [1, 0] := by simp [word, X, Y]
  have w11 : Y K * Y K = word K [1, 1] := by simp [word, Y]
  have w000 : X K * X K * X K = word K [0, 0, 0] := by simp [word, X, mul_assoc]
  have hle : Irel K ≤ J2 := by
    rw [Irel, TwoSidedIdeal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    rcases hz with rfl | rfl
    · rw [w01, w10]
      exact Submodule.sub_mem _ (word_mem K 2 _ (by simp))
        (Submodule.smul_mem _ _ (word_mem K 2 _ (by simp)))
    · rw [w11, w000]
      exact Submodule.add_mem _ (word_mem K 2 _ (by simp)) (word_mem K 2 _ (by simp))
  have := hle ha
  rwa [TwoSidedIdeal.mem_mk'] at this

lemma part2 (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (a : A K) (ha : a ∈ Jpow K 6) :
    a ∈ Irel K := by
  unfold Jpow at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rw [memI, pi_eq K h2, phi_word K l hl, sig_zero, map_zero]
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    rw [memI] at hx ⊢
    rw [map_smul, hx, smul_zero]

lemma rightX (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (v : V K) :
    pi K (sig K v) * pi K (X K) =
      pi K (sig K ![0, v 0, v 1, v 2, v 3, v 4, 0, -v 6, -v 7]) := by
  obtain ⟨hA, hB⟩ := rels K
  simp only [sig, add_mul, smul_mul_assoc, map_add, map_smul, map_mul, map_one, one_mul,
    mul_assoc, hA, mul_neg, qF3 h2 hA hB, qF6 h2 hA hB, neg_zero,
    smul_zero, add_zero]
  simp
  try module

lemma rightY (K : Type) [Field K] (h2 : (2 : K) ≠ 0) (v : V K) :
    pi K (sig K v) * pi K (Y K) =
      pi K (sig K ![0, 0, 0, -v 6, -v 7, -v 8, v 0, v 1, v 2]) := by
  obtain ⟨hA, hB⟩ := rels K
  simp only [sig, add_mul, smul_mul_assoc, map_add, map_smul, map_mul, map_one, one_mul,
    mul_assoc, hB, mul_neg, qF3 h2 hA hB,
    smul_zero, add_zero]
  simp
  try module

lemma main' (K : Type) [Field K] (h2 : (2 : K) ≠ 0) :
    (∀ a ∈ Irel K, a ∈ Jpow K 2) ∧ (∀ a ∈ Jpow K 6, a ∈ Irel K) ∧
    ∃ b : A K, b ∉ Irel K ∧
      (∀ c, (∀ j ∈ Jpow K 1, j * c ∈ Irel K) ↔ ∃ t : K, c - t • b ∈ Irel K) ∧
      (∀ c, (∀ j ∈ Jpow K 1, c * j ∈ Irel K) ↔ ∃ t : K, c - t • b ∈ Irel K) := by
  refine ⟨part1 K, part2 K h2, X K * X K * X K * X K * X K, ?_, ?_, ?_⟩
  · intro h
    have h' := rho_I K _ h
    have h5 := congrFun (LinearMap.congr_fun h' (e0 K)) 5
    simp [rho_X, e0, Lx, Module.End.mul_apply] at h5
  · have hb : X K * X K * X K * X K * X K = word K [0, 0, 0, 0, 0] := by
      simp [word, X, mul_assoc]
    have hX : X K ∈ Jpow K 1 := by
      have : X K = word K [0] := by simp [word, X]
      rw [this]; exact word_mem K 1 _ (by simp)
    have hY : Y K ∈ Jpow K 1 := by
      have : Y K = word K [1] := by simp [word, Y]
      rw [this]; exact word_mem K 1 _ (by simp)
    intro c
    constructor
    · intro h
      have hx := rho_I K _ (h _ hX)
      have hy := rho_I K _ (h _ hY)
      have hLx : Lx K (phi K c) = 0 := by
        have := LinearMap.congr_fun hx (e0 K)
        rw [map_mul, Module.End.mul_apply, rho_X, LinearMap.zero_apply] at this
        exact this
      have hLy : Ly K (phi K c) = 0 := by
        have := LinearMap.congr_fun hy (e0 K)
        rw [map_mul, Module.End.mul_apply, rho_Y, LinearMap.zero_apply] at this
        exact this
      have c0 : phi K c 0 = 0 := by simpa [Lx] using congrFun hLx 1
      have c1 : phi K c 1 = 0 := by simpa [Lx] using congrFun hLx 2
      have c2 : phi K c 2 = 0 := by simpa [Lx] using congrFun hLx 3
      have c3 : phi K c 3 = 0 := by simpa [Lx] using congrFun hLx 4
      have c4 : phi K c 4 = 0 := by simpa [Lx] using congrFun hLx 5
      have c6 : phi K c 6 = 0 := by simpa [Lx] using congrFun hLx 7
      have c7 : phi K c 7 = 0 := by simpa [Lx] using congrFun hLx 8
      have c8 : phi K c 8 = 0 := by simpa [Ly] using congrFun hLy 5
      refine ⟨phi K c 5, ?_⟩
      rw [memI, map_sub, pi_eq K h2 c]
      simp [sig, c0, c1, c2, c3, c4, c6, c7, c8]
    · rintro ⟨t, ht⟩ j hj
      rw [memI, map_sub, sub_eq_zero] at ht
      have hjb : pi K (j * (X K * X K * X K * X K * X K)) = 0 := by
        rw [← memI, hb]
        exact part2 K h2 _ (word_mul_Jpow K _ 1 6 (by simp) j hj).2
      rw [memI, map_mul, ht, map_smul, mul_smul_comm, ← map_mul, hjb, smul_zero]
  · have hb : X K * X K * X K * X K * X K = word K [0, 0, 0, 0, 0] := by
      simp [word, X, mul_assoc]
    have hX : X K ∈ Jpow K 1 := by
      have : X K = word K [0] := by simp [word, X]
      rw [this]; exact word_mem K 1 _ (by simp)
    have hY : Y K ∈ Jpow K 1 := by
      have : Y K = word K [1] := by simp [word, Y]
      rw [this]; exact word_mem K 1 _ (by simp)
    intro c
    constructor
    · intro h
      have hx := (memI K _).mp (h _ hX)
      have hy := (memI K _).mp (h _ hY)
      rw [map_mul, pi_eq K h2 c, rightX K h2] at hx
      rw [map_mul, pi_eq K h2 c, rightY K h2] at hy
      have wx := sig_eq_zero K _ hx
      have wy := sig_eq_zero K _ hy
      have c0 : phi K c 0 = 0 := by simpa using congrFun wx 1
      have c1 : phi K c 1 = 0 := by simpa using congrFun wx 2
      have c2 : phi K c 2 = 0 := by simpa using congrFun wx 3
      have c3 : phi K c 3 = 0 := by simpa using congrFun wx 4
      have c4 : phi K c 4 = 0 := by simpa using congrFun wx 5
      have c6 : phi K c 6 = 0 := by simpa using congrFun wx 7
      have c7 : phi K c 7 = 0 := by simpa using congrFun wx 8
      have c8 : phi K c 8 = 0 := by simpa using congrFun wy 5
      refine ⟨phi K c 5, ?_⟩
      rw [memI, map_sub, pi_eq K h2 c]
      simp [sig, c0, c1, c2, c3, c4, c6, c7, c8]
    · rintro ⟨t, ht⟩ j hj
      rw [memI, map_sub, sub_eq_zero] at ht
      have hbj : pi K ((X K * X K * X K * X K * X K) * j) = 0 := by
        rw [← memI, hb]
        exact part2 K h2 _ (word_mul_Jpow K _ 1 6 (by simp) j hj).1
      rw [memI, map_mul, ht, map_smul, smul_mul_assoc, ← map_mul, hbj, smul_zero]

end OMA.W3M446769

theorem OMA.solution : type_of% @OMA.S_mo_446769.main := by
  intro K _ h2
  exact OMA.W3M446769.main' K h2
