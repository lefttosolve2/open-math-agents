import OMAStatements.S_mo_446769

open OMA.S_mo_446769

namespace MO446769
variable {K : Type} [Field K]

def Xf (v : Fin 9 → K) : Fin 9 → K := ![0, v 0, v 1, v 2, v 3, v 4, 0, v 6, v 7]
def Yf (v : Fin 9 → K) : Fin 9 → K := ![0, 0, 0, -v 6, v 7, -v 8, v 0, -v 1, v 2]
def Xr (v : Fin 9 → K) : Fin 9 → K := ![0, v 0, v 1, v 2, v 3, v 4, 0, -v 6, -v 7]
def Yr (v : Fin 9 → K) : Fin 9 → K := ![0, 0, 0, -v 6, -v 7, -v 8, v 0, v 1, v 2]

def XL : Module.End K (Fin 9 → K) where
  toFun := Xf
  map_add' := by intro v w; ext i; fin_cases i <;> simp [Xf]
  map_smul' := by intro c v; ext i; fin_cases i <;> simp [Xf]
def YL : Module.End K (Fin 9 → K) where
  toFun := Yf
  map_add' := by intro v w; ext i; fin_cases i <;> simp [Yf] <;> ring
  map_smul' := by intro c v; ext i; fin_cases i <;> simp [Yf]
def XR : Module.End K (Fin 9 → K) where
  toFun := Xr
  map_add' := by intro v w; ext i; fin_cases i <;> simp [Xr] <;> ring
  map_smul' := by intro c v; ext i; fin_cases i <;> simp [Xr]
def YR : Module.End K (Fin 9 → K) where
  toFun := Yr
  map_add' := by intro v w; ext i; fin_cases i <;> simp [Yr] <;> ring
  map_smul' := by intro c v; ext i; fin_cases i <;> simp [Yr]

abbrev FA (K : Type) [Field K] := FreeAlgebra K (Fin 2)

noncomputable def rhoL (K : Type) [Field K] : FA K →ₐ[K] Module.End K (Fin 9 → K) :=
  FreeAlgebra.lift K ![XL, YL]
noncomputable def rhoR (K : Type) [Field K] : FA K →ₐ[K] (Module.End K (Fin 9 → K))ᵐᵒᵖ :=
  FreeAlgebra.lift K ![MulOpposite.op XR, MulOpposite.op YR]

def v0 : Fin 9 → K := ![1, 0, 0, 0, 0, 0, 0, 0, 0]

theorem rhoL_x : rhoL K (FreeAlgebra.ι K 0) = XL := by simp [rhoL]
theorem rhoL_y : rhoL K (FreeAlgebra.ι K 1) = YL := by simp [rhoL]
theorem rhoR_x : rhoR K (FreeAlgebra.ι K 0) = MulOpposite.op XR := by simp [rhoR]
theorem rhoR_y : rhoR K (FreeAlgebra.ι K 1) = MulOpposite.op YR := by simp [rhoR]

theorem rel1L : XL * YL + YL * XL = (0 : Module.End K (Fin 9 → K)) := by
  ext v i; fin_cases i <;> simp [Module.End.mul_apply, XL, YL, Xf, Yf]
theorem rel2L : YL * YL + XL * (XL * XL) = (0 : Module.End K (Fin 9 → K)) := by
  ext v i; fin_cases i <;> simp [Module.End.mul_apply, XL, YL, Xf, Yf]
theorem rel1R : YR * XR + XR * YR = (0 : Module.End K (Fin 9 → K)) := by
  ext v i; fin_cases i <;> simp [Module.End.mul_apply, XR, YR, Xr, Yr]
theorem rel2R : YR * YR + XR * (XR * XR) = (0 : Module.End K (Fin 9 → K)) := by
  ext v i; fin_cases i <;> simp [Module.End.mul_apply, XR, YR, Xr, Yr]

def Ia (K : Type) [Field K] : TwoSidedIdeal (FA K) :=
  TwoSidedIdeal.span {FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - (-1 : K) • (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0),
    FreeAlgebra.ι K 1 * FreeAlgebra.ι K 1 + FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0}

theorem Ia_le_L : Ia K ≤ TwoSidedIdeal.ker (rhoL K).toRingHom := by
  rw [Ia, TwoSidedIdeal.span_le]
  intro a ha
  rcases ha with rfl | rfl
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    simpa [rhoL_x, rhoL_y, mul_assoc] using rel1L (K := K)
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    simpa [rhoL_x, rhoL_y, mul_assoc] using rel2L (K := K)

theorem Ia_le_R : Ia K ≤ TwoSidedIdeal.ker (rhoR K).toRingHom := by
  rw [Ia, TwoSidedIdeal.span_le]
  intro a ha
  rcases ha with rfl | rfl
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    apply MulOpposite.unop_injective
    simpa [rhoR_x, rhoR_y, mul_assoc] using rel1R (K := K)
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    apply MulOpposite.unop_injective
    simpa [rhoR_x, rhoR_y, mul_assoc] using rel2R (K := K)

noncomputable def psiL (K : Type) [Field K] : FA K →ₗ[K] (Fin 9 → K) where
  toFun a := rhoL K a v0
  map_add' a b := by simp
  map_smul' c a := by simp

noncomputable def psiR (K : Type) [Field K] : FA K →ₗ[K] (Fin 9 → K) where
  toFun a := (rhoR K a).unop v0
  map_add' a b := by simp
  map_smul' c a := by simp

theorem psiL_zero {a : FA K} (ha : a ∈ Ia K) : psiL K a = 0 := by
  have h := Ia_le_L (K := K) ha
  rw [TwoSidedIdeal.mem_ker] at h
  show rhoL K a v0 = 0
  have : rhoL K a = 0 := h
  simp [this]

theorem psiR_zero {a : FA K} (ha : a ∈ Ia K) : psiR K a = 0 := by
  have h := Ia_le_R (K := K) ha
  rw [TwoSidedIdeal.mem_ker] at h
  show (rhoR K a).unop v0 = 0
  have : rhoR K a = 0 := h
  simp [this]

noncomputable def bs (K : Type) [Field K] : Fin 9 → FA K :=
  ![1, FreeAlgebra.ι K 0, FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0,
    FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0,
    FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0,
    FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0,
    FreeAlgebra.ι K 1, FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1,
    FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1]

theorem psiL_bs (i : Fin 9) : psiL K (bs K i) = Pi.single i 1 := by
  fin_cases i <;>
  · ext j; fin_cases j <;>
    simp [psiL, bs, rhoL_x, rhoL_y, XL, YL, Xf, Yf, v0, Module.End.mul_apply]

theorem psiR_bs (i : Fin 9) : psiR K (bs K i) = Pi.single i 1 := by
  fin_cases i <;>
  · ext j; fin_cases j <;>
    simp [psiR, bs, rhoR_x, rhoR_y, XR, YR, Xr, Yr, v0, Module.End.mul_apply]



section Qfacts
variable {Q : Type} [Ring Q] (X Y : Q)

theorem q_hY (h1 : Y * X = -(X * Y)) (z : Q) : Y * (X * z) = -(X * (Y * z)) := by
  rw [← mul_assoc, h1, neg_mul, mul_assoc]

theorem q_x3y (u : Q) (hu : u * 2 = 1) (h1 : Y * X = -(X * Y)) (h2 : Y * Y = -(X * (X * X))) :
    X * (X * (X * Y)) = 0 := by
  have a1 : Y * (X * X) = X * (X * Y) := by
    rw [q_hY X Y h1, h1, mul_neg, neg_neg]
  have a2 : Y * (X * (X * X)) = -(X * (X * (X * Y))) := by
    rw [q_hY X Y h1, a1]
  have a3 : Y * (X * (X * X)) = X * (X * (X * Y)) := by
    have : Y * (Y * Y) = (Y * Y) * Y := (mul_assoc _ _ _).symm
    rw [h2, mul_neg, neg_mul, neg_inj] at this
    rw [this]; simp only [mul_assoc]
  have hz : X * (X * (X * Y)) + X * (X * (X * Y)) = 0 := by
    nth_rewrite 1 [← a3]
    rw [a2]; simp
  calc X * (X * (X * Y)) = (u * 2) * (X * (X * (X * Y))) := by rw [hu, one_mul]
    _ = u * (X * (X * (X * Y)) + X * (X * (X * Y))) := by rw [mul_assoc, two_mul]
    _ = 0 := by rw [hz, mul_zero]
end Qfacts

section Qfacts2
variable {Q : Type} [Ring Q] (X Y : Q)

theorem q_y3 (h1 : Y * X = -(X * Y)) (h3 : X * (X * (X * Y)) = 0) :
    Y * (X * (X * X)) = 0 := by
  have a1 : Y * (X * X) = X * (X * Y) := by
    rw [q_hY X Y h1, h1, mul_neg, neg_neg]
  rw [q_hY X Y h1, a1, h3]; simp

theorem q_x6 (h2 : Y * Y = -(X * (X * X))) (h3 : X * (X * (X * Y)) = 0) :
    X * (X * (X * (X * (X * X)))) = 0 := by
  have : X * (X * X) = -(Y * Y) := by rw [h2, neg_neg]
  rw [this]
  have : X * (X * (X * (-(Y * Y)))) = -((X * (X * (X * Y))) * Y) := by
    simp only [mul_neg, mul_assoc]
  rw [this, h3]; simp

end Qfacts2

theorem span_mod (h2 : (2 : K) ≠ 0) (a : FA K) :
    ∃ lam : Fin 9 → K, a - ∑ i, lam i • bs K i ∈ Ia K := by
  classical
  let π : FA K →+* (Ia K).ringCon.Quotient := (Ia K).ringCon.mk'
  have hmem : ∀ a, a ∈ Ia K ↔ π a = 0 := fun a => by
    rw [← TwoSidedIdeal.mem_ker (f := π), TwoSidedIdeal.ker_ringCon_mk']
  let kap : K →+* (Ia K).ringCon.Quotient := π.comp (algebraMap K (FA K))
  have hsm : ∀ (t : K) (b : FA K), π (t • b) = kap t * π b := fun t b => by
    simp [kap, Algebra.smul_def]
  have hcomm : ∀ (t : K) (b : FA K), kap t * π b = π b * kap t := fun t b => by
    simp only [kap, RingHom.comp_apply, ← map_mul, Algebra.commutes]
  have hg1 : π (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - (-1 : K) • (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0)) = 0 :=
    (hmem _).1 (TwoSidedIdeal.subset_span (by simp))
  have hg2 : π (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 1 + FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0) = 0 :=
    (hmem _).1 (TwoSidedIdeal.subset_span (by simp))
  rw [map_sub, hsm] at hg1
  set X := π (FreeAlgebra.ι K 0) with hX
  set Y := π (FreeAlgebra.ι K 1) with hY
  have h1 : Y * X = -(X * Y) := by
    have : X * Y + Y * X = 0 := by
      simpa [kap, map_mul, map_neg, sub_eq_add_neg] using hg1
    exact eq_neg_of_add_eq_zero_right this
  have h2' : Y * Y = -(X * (X * X)) := by
    have : Y * Y + X * (X * X) = 0 := by
      simpa [map_mul, mul_assoc] using hg2
    exact eq_neg_of_add_eq_zero_left this
  have hu : kap (2⁻¹) * 2 = 1 := by
    have : (2 : (Ia K).ringCon.Quotient) = kap 2 := (map_ofNat kap 2).symm
    rw [this, ← map_mul, inv_mul_cancel₀ h2, map_one]
  have h3 := q_x3y X Y (kap 2⁻¹) hu h1 h2'
  have h4 := q_y3 X Y h1 h3
  have h5 := q_x6 X Y h2' h3
  have h6 := q_hY X Y h1
  let E : Fin 9 → (Ia K).ringCon.Quotient := fun i => π (bs K i)
  have hE : E = ![1, X, X * X, X * X * X, X * X * X * X, X * X * X * X * X, Y, X * Y, X * X * Y] := by
    ext i; fin_cases i <;> simp [E, bs, map_mul, hX, hY]
  let comb : (Fin 9 → K) → (Ia K).ringCon.Quotient := fun lam => ∑ i, kap (lam i) * E i
  have f2 : Y * (X * X) = X * (X * Y) := by
    rw [h6, h1, mul_neg, neg_neg]
  have f4 : Y * (X * (X * (X * X))) = 0 := by rw [h6, h4]; simp
  have f5 : Y * (X * (X * (X * (X * X)))) = 0 := by rw [h6, f4]; simp
  have f7 : Y * (X * Y) = X * (X * (X * X)) := by rw [h6, h2']; simp
  have f8 : Y * (X * (X * Y)) = -(X * (X * (X * (X * X)))) := by rw [h6, f7]
  have hcX : ∀ t, X * kap t = kap t * X := fun t => (hcomm t (FreeAlgebra.ι K 0)).symm
  have hcY : ∀ t, Y * kap t = kap t * Y := fun t => (hcomm t (FreeAlgebra.ι K 1)).symm
  have eX : ∀ t z, X * (kap t * z) = kap t * (X * z) := fun t z => by
    rw [← mul_assoc, hcX, mul_assoc]
  have eY : ∀ t z, Y * (kap t * z) = kap t * (Y * z) := fun t z => by
    rw [← mul_assoc, hcY, mul_assoc]
  have tX : ∀ lam, X * comb lam = comb (Xf lam) := by
    intro lam
    simp only [comb, Finset.mul_sum, eX]
    simp [Fin.sum_univ_succ, hE, Xf, mul_assoc, h3, h5]
  have tY : ∀ lam, Y * comb lam = comb (Yf lam) := by
    intro lam
    simp only [comb, Finset.mul_sum, eY]
    simp [Fin.sum_univ_succ, hE, Yf, mul_assoc, h1, f2, h4, f4, f5, h2', f7, f8]
    abel
  have comb_add : ∀ l m, comb l + comb m = comb (l + m) := by
    intro l m; simp only [comb, ← Finset.sum_add_distrib, Pi.add_apply, map_add, add_mul]
  have comb_smul : ∀ (r : K) l, kap r * comb l = comb (r • l) := by
    intro r l; simp only [comb, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  have comb_e0 : comb (Pi.single 0 1) = 1 := by
    simp [comb, Fin.sum_univ_succ, hE]
  have main : ∀ b : FA K, ∀ lam, ∃ mu, π b * comb lam = comb mu := by
    intro b
    induction b using FreeAlgebra.induction with
    | grade0 r =>
      intro lam
      refine ⟨r • lam, ?_⟩
      have : π (algebraMap K (FA K) r) = kap r := rfl
      rw [this, comb_smul]
    | grade1 i =>
      intro lam
      fin_cases i
      · exact ⟨Xf lam, tX lam⟩
      · exact ⟨Yf lam, tY lam⟩
    | mul b c hb hc =>
      intro lam
      obtain ⟨m, hm⟩ := hc lam
      obtain ⟨n, hn⟩ := hb m
      exact ⟨n, by rw [map_mul, mul_assoc, hm, hn]⟩
    | add b c hb hc =>
      intro lam
      obtain ⟨m, hm⟩ := hb lam
      obtain ⟨n, hn⟩ := hc lam
      exact ⟨m + n, by rw [map_add, add_mul, hm, hn, comb_add]⟩
  obtain ⟨mu, hmu⟩ := main a (Pi.single 0 1)
  refine ⟨mu, ?_⟩
  rw [hmem]
  have hsum : π (∑ i, mu i • bs K i) = comb mu := by
    simp only [map_sum, hsm, comb]
    rfl
  rw [map_sub, hsum, ← hmu, comb_e0, mul_one, sub_self]


theorem psi_coords (h2 : (2 : K) ≠ 0) (ψ : FA K →ₗ[K] (Fin 9 → K)) (hz : ∀ a ∈ Ia K, ψ a = 0)
    (hb : ∀ i, ψ (bs K i) = Pi.single i 1) (a : FA K) :
    ∃ lam : Fin 9 → K, ψ a = lam ∧ a - ∑ i, lam i • bs K i ∈ Ia K := by
  obtain ⟨lam, hlam⟩ := span_mod h2 a
  refine ⟨lam, ?_, hlam⟩
  have h0 := hz _ hlam
  rw [map_sub, map_sum] at h0
  have : ∑ i, ψ (lam i • bs K i) = lam := by
    ext j
    simp [hb, Finset.sum_apply, Pi.single_apply]
  rw [this] at h0
  exact sub_eq_zero.mp h0

theorem psi_mem (h2 : (2 : K) ≠ 0) (ψ : FA K →ₗ[K] (Fin 9 → K)) (hz : ∀ a ∈ Ia K, ψ a = 0)
    (hb : ∀ i, ψ (bs K i) = Pi.single i 1) (a : FA K) : a ∈ Ia K ↔ ψ a = 0 := by
  refine ⟨hz a, fun h => ?_⟩
  obtain ⟨lam, hl, hm⟩ := psi_coords h2 ψ hz hb a
  rw [h] at hl
  have : lam = 0 := hl.symm
  subst this
  simpa using hm

section Main

theorem memL (h2 : (2 : K) ≠ 0) (a : FA K) : a ∈ Ia K ↔ psiL K a = 0 :=
  psi_mem h2 (psiL K) (fun _ ha => psiL_zero ha) psiL_bs a

theorem memR (h2 : (2 : K) ≠ 0) (a : FA K) : a ∈ Ia K ↔ psiR K a = 0 :=
  psi_mem h2 (psiR K) (fun _ ha => psiR_zero ha) psiR_bs a

theorem psiL_mul (a c : FA K) : psiL K (a * c) = rhoL K a (psiL K c) := by
  show rhoL K (a * c) v0 = rhoL K a (rhoL K c v0)
  simp [map_mul]

theorem psiR_mul (c a : FA K) : psiR K (c * a) = (rhoR K a).unop (psiR K c) := by
  show (rhoR K (c * a)).unop v0 = (rhoR K a).unop ((rhoR K c).unop v0)
  simp [map_mul]

theorem word_nil : word K ([] : List (Fin 2)) = 1 := by simp [word]
theorem word_cons (i : Fin 2) (l : List (Fin 2)) :
    word K (i :: l) = FreeAlgebra.ι K i * word K l := by simp [word]
theorem word_append (l m : List (Fin 2)) : word K (l ++ m) = word K l * word K m := by
  simp [word, List.prod_append]

def wt : Fin 9 → ℕ := ![0, 2, 4, 6, 8, 10, 3, 5, 7]

theorem supp_X {k : ℕ} {v : Fin 9 → K} (h : ∀ i, wt i < k → v i = 0) :
    ∀ i, wt i < k + 2 → Xf v i = 0 := by
  intro i hi
  fin_cases i <;> simp [Xf, wt] at hi ⊢ <;> exact h _ (by simp [wt]; omega)

theorem supp_Y {k : ℕ} {v : Fin 9 → K} (h : ∀ i, wt i < k → v i = 0) :
    ∀ i, wt i < k + 2 → Yf v i = 0 := by
  intro i hi
  fin_cases i <;> simp [Yf, wt] at hi ⊢ <;> exact h _ (by simp [wt]; omega)

theorem supp_word (l : List (Fin 2)) : ∀ i, wt i < 2 * l.length → rhoL K (word K l) v0 i = 0 := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    rw [word_cons, map_mul, Module.End.mul_apply]
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue, rhoL_x]
      exact supp_X ih i (by simpa [Nat.mul_succ] using hi)
    · simp only [Fin.mk_one, Fin.isValue, rhoL_y]
      exact supp_Y ih i (by simpa [Nat.mul_succ] using hi)

theorem psiL_word_zero (l : List (Fin 2)) (hl : 6 ≤ l.length) : psiL K (word K l) = 0 := by
  ext i
  have : wt i < 2 * l.length := by
    have : wt i < 12 := by fin_cases i <;> simp [wt]
    omega
  exact supp_word l i this

theorem Jpow6_le (h2 : (2 : K) ≠ 0) : ∀ a ∈ Jpow K 6, a ∈ Ia K := by
  intro a ha
  rw [memL h2]
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact psiL_word_zero l hl
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

end Main

section Main2

theorem Jpow_mul_left (m : ℕ) (a : FA K) : ∀ b ∈ Jpow K m, a * b ∈ Jpow K m := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro b hb
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hb
  | grade1 i =>
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      exact Submodule.subset_span ⟨i :: l, by simp; omega, by rw [word_cons]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | mul a b ha hb =>
    intro c hc
    rw [mul_assoc]
    exact ha _ (hb _ hc)
  | add a b ha hb =>
    intro c hc
    rw [add_mul]
    exact Submodule.add_mem _ (ha _ hc) (hb _ hc)

theorem Jpow_mul_right (m : ℕ) (a : FA K) : ∀ b ∈ Jpow K m, b * a ∈ Jpow K m := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro b hb
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hb
  | grade1 i =>
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      refine Submodule.subset_span ⟨l ++ [i], by simp; omega, ?_⟩
      rw [word_append]
      simp [word]
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mul a b ha hb =>
    intro c hc
    rw [← mul_assoc]
    exact hb _ (ha _ hc)
  | add a b ha hb =>
    intro c hc
    rw [mul_add]
    exact Submodule.add_mem _ (ha _ hc) (hb _ hc)

theorem Ia_le_Jpow2 : ∀ a ∈ Ia K, a ∈ Jpow K 2 := by
  let T : TwoSidedIdeal (FA K) :=
    TwoSidedIdeal.mk' (Jpow K 2 : Set (FA K)) (Submodule.zero_mem _)
      (fun hx hy => Submodule.add_mem _ hx hy) (fun hx => Submodule.neg_mem _ hx)
      (fun {x y} hy => Jpow_mul_left 2 x y hy) (fun {x y} hx => Jpow_mul_right 2 y x hx)
  have hle : Ia K ≤ T := by
    rw [Ia, TwoSidedIdeal.span_le]
    intro a ha
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    rcases ha with rfl | rfl
    · have : (FreeAlgebra.ι K 0 * FreeAlgebra.ι K 1 - (-1 : K) • (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 0) : FA K)
          = word K [0, 1] + word K [1, 0] := by simp [word]
      show _ ∈ Jpow K 2
      rw [this]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨[0, 1], by simp, rfl⟩)
        (Submodule.subset_span ⟨[1, 0], by simp, rfl⟩)
    · have : (FreeAlgebra.ι K 1 * FreeAlgebra.ι K 1 + FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 * FreeAlgebra.ι K 0 : FA K)
          = word K [1, 1] + word K [0, 0, 0] := by simp [word, mul_assoc]
      show _ ∈ Jpow K 2
      rw [this]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨[1, 1], by simp, rfl⟩)
        (Submodule.subset_span ⟨[0, 0, 0], by simp, rfl⟩)
  intro a ha
  have := hle ha
  rwa [TwoSidedIdeal.mem_mk'] at this

end Main2

section Soc

theorem socL_vec {w : Fin 9 → K} (hx : Xf w = 0) (hy : Yf w = 0) : w = w 5 • Pi.single 5 1 := by
  have hx' : ∀ i, Xf w i = 0 := fun i => by rw [hx]; rfl
  have hy' : ∀ i, Yf w i = 0 := fun i => by rw [hy]; rfl
  have e0 : w 0 = 0 := by simpa [Xf] using hx' 1
  have e1 : w 1 = 0 := by simpa [Xf] using hx' 2
  have e2 : w 2 = 0 := by simpa [Xf] using hx' 3
  have e3 : w 3 = 0 := by simpa [Xf] using hx' 4
  have e4 : w 4 = 0 := by simpa [Xf] using hx' 5
  have e6 : w 6 = 0 := by simpa [Xf] using hx' 7
  have e7 : w 7 = 0 := by simpa [Xf] using hx' 8
  have e8 : w 8 = 0 := by simpa [Yf] using hy' 5
  ext j
  fin_cases j <;> simp [e0, e1, e2, e3, e4, e6, e7, e8]

theorem socR_vec {w : Fin 9 → K} (hx : Xr w = 0) (hy : Yr w = 0) : w = w 5 • Pi.single 5 1 := by
  have hx' : ∀ i, Xr w i = 0 := fun i => by rw [hx]; rfl
  have hy' : ∀ i, Yr w i = 0 := fun i => by rw [hy]; rfl
  have e0 : w 0 = 0 := by simpa [Xr] using hx' 1
  have e1 : w 1 = 0 := by simpa [Xr] using hx' 2
  have e2 : w 2 = 0 := by simpa [Xr] using hx' 3
  have e3 : w 3 = 0 := by simpa [Xr] using hx' 4
  have e4 : w 4 = 0 := by simpa [Xr] using hx' 5
  have e6 : w 6 = 0 := by simpa [Xr] using hx' 7
  have e7 : w 7 = 0 := by simpa [Xr] using hx' 8
  have e8 : w 8 = 0 := by simpa [Yr] using hy' 5
  ext j
  fin_cases j <;> simp [e0, e1, e2, e3, e4, e6, e7, e8]

theorem Xf_e5 (t : K) : Xf (t • (Pi.single 5 1 : Fin 9 → K)) = 0 := by
  ext j; fin_cases j <;> simp [Xf]
theorem Yf_e5 (t : K) : Yf (t • (Pi.single 5 1 : Fin 9 → K)) = 0 := by
  ext j; fin_cases j <;> simp [Yf]
theorem Xr_e5 (t : K) : Xr (t • (Pi.single 5 1 : Fin 9 → K)) = 0 := by
  ext j; fin_cases j <;> simp [Xr]
theorem Yr_e5 (t : K) : Yr (t • (Pi.single 5 1 : Fin 9 → K)) = 0 := by
  ext j; fin_cases j <;> simp [Yr]

theorem word0_mem : FreeAlgebra.ι K (0 : Fin 2) ∈ Jpow K 1 :=
  Submodule.subset_span ⟨[0], by simp, by simp [word]⟩
theorem word1_mem : FreeAlgebra.ι K (1 : Fin 2) ∈ Jpow K 1 :=
  Submodule.subset_span ⟨[1], by simp, by simp [word]⟩

theorem b_not_mem (h2 : (2 : K) ≠ 0) : bs K 5 ∉ Ia K := by
  intro h
  have := (memL h2 _).1 h
  rw [psiL_bs] at this
  have := congrFun this 5
  simp at this

theorem soc_left (h2 : (2 : K) ≠ 0) (c : FA K) :
    (∀ j ∈ Jpow K 1, j * c ∈ Ia K) ↔ ∃ t : K, c - t • bs K 5 ∈ Ia K := by
  constructor
  · intro h
    have hx := (memL h2 _).1 (h _ word0_mem)
    have hy := (memL h2 _).1 (h _ word1_mem)
    rw [psiL_mul, rhoL_x] at hx
    rw [psiL_mul, rhoL_y] at hy
    have hv := socL_vec (w := psiL K c) hx hy
    refine ⟨psiL K c 5, (memL h2 _).2 ?_⟩
    rw [map_sub, map_smul, psiL_bs, ← hv, sub_self]
  · rintro ⟨t, ht⟩ j hj
    have hw : psiL K c = t • Pi.single 5 1 := by
      have := (memL h2 _).1 ht
      rw [map_sub, map_smul, psiL_bs] at this
      exact sub_eq_zero.mp this
    rw [memL h2, psiL_mul, hw]
    induction hj using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rcases List.eq_nil_or_concat l with h0 | ⟨L, i, rfl⟩
      · subst h0; simp at hl
      · rw [List.concat_eq_append, word_append, map_mul, Module.End.mul_apply]
        have : rhoL K (word K [i]) (t • Pi.single 5 1) = 0 := by
          fin_cases i
          · simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              Fin.zero_eta, Fin.isValue, rhoL_x]
            exact Xf_e5 t
          · simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              Fin.mk_one, Fin.isValue, rhoL_y]
            exact Yf_e5 t
        rw [this, map_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul (rhoL K) r x, LinearMap.smul_apply, hx, smul_zero]

theorem soc_right (h2 : (2 : K) ≠ 0) (c : FA K) :
    (∀ j ∈ Jpow K 1, c * j ∈ Ia K) ↔ ∃ t : K, c - t • bs K 5 ∈ Ia K := by
  constructor
  · intro h
    have hx := (memR h2 _).1 (h _ word0_mem)
    have hy := (memR h2 _).1 (h _ word1_mem)
    rw [psiR_mul, rhoR_x] at hx
    rw [psiR_mul, rhoR_y] at hy
    have hv := socR_vec (w := psiR K c) hx hy
    refine ⟨psiR K c 5, (memR h2 _).2 ?_⟩
    rw [map_sub, map_smul, psiR_bs, ← hv, sub_self]
  · rintro ⟨t, ht⟩ j hj
    have hw : psiR K c = t • Pi.single 5 1 := by
      have := (memR h2 _).1 ht
      rw [map_sub, map_smul, psiR_bs] at this
      exact sub_eq_zero.mp this
    rw [memR h2, psiR_mul, hw]
    induction hj using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      cases l with
      | nil => simp at hl
      | cons i L =>
        rw [word_cons, map_mul, MulOpposite.unop_mul, Module.End.mul_apply]
        have : (rhoR K (FreeAlgebra.ι K i)).unop (t • Pi.single 5 1) = 0 := by
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, rhoR_x, MulOpposite.unop_op]
            exact Xr_e5 t
          · simp only [Fin.mk_one, Fin.isValue, rhoR_y, MulOpposite.unop_op]
            exact Yr_e5 t
        rw [this, map_zero]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, MulOpposite.unop_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul r x _ hx =>
      rw [map_smul (rhoR K) r x, MulOpposite.unop_smul, LinearMap.smul_apply, hx, smul_zero]

theorem final (h2 : (2 : K) ≠ 0) :
    (∀ a ∈ Ia K, a ∈ Jpow K 2) ∧ (∀ a ∈ Jpow K 6, a ∈ Ia K) ∧
    ∃ b : FA K, b ∉ Ia K ∧
      (∀ c, (∀ j ∈ Jpow K 1, j * c ∈ Ia K) ↔ ∃ t : K, c - t • b ∈ Ia K) ∧
      (∀ c, (∀ j ∈ Jpow K 1, c * j ∈ Ia K) ↔ ∃ t : K, c - t • b ∈ Ia K) :=
  ⟨Ia_le_Jpow2, Jpow6_le h2, bs K 5, b_not_mem h2, soc_left h2, soc_right h2⟩

end Soc

end MO446769

theorem OMA.solution : type_of% @OMA.S_mo_446769.main := by
  intro K _ h2
  exact MO446769.final h2
