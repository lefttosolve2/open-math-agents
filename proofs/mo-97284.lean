import OMAStatements.S_mo_97284

open OnePoint Complex OMA.S_mo_97284

namespace P97284

/-- A point of the sphere from homogeneous coordinates. -/
noncomputable def emb (p : ℂ × ℂ) : OnePoint ℂ :=
  if p.2 = 0 then ∞ else ((p.1 / p.2 : ℂ) : OnePoint ℂ)

lemma emb_smul (g : GL (Fin 2) ℂ) (x y : ℂ) (hp : ¬(x = 0 ∧ y = 0)) :
    g • emb (x, y) = emb (g 0 0 * x + g 0 1 * y, g 1 0 * x + g 1 1 * y) := by
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun h => hp ⟨h, rfl⟩
    have e1 : emb (x, 0) = ∞ := by simp [emb]
    rw [e1, smul_infty_eq_ite]
    simp only [emb, mul_zero, add_zero]
    by_cases hc : g 1 0 = 0
    · simp [hc]
    · rw [if_neg hc, if_neg (mul_ne_zero hc hx)]
      congr 1
      field_simp
  · simp only [emb, if_neg hy, smul_some_eq_ite]
    have key : g 1 0 * (x / y) + g 1 1 = (g 1 0 * x + g 1 1 * y) / y := by field_simp
    have key2 : g 0 0 * (x / y) + g 0 1 = (g 0 0 * x + g 0 1 * y) / y := by field_simp
    rw [key, key2]
    by_cases hz : g 1 0 * x + g 1 1 * y = 0
    · simp [hz]
    · rw [if_neg (div_ne_zero hz hy), if_neg hz]
      congr 1
      field_simp

lemma emb_eq_iff (x y x' y' : ℂ) (hp : ¬(x = 0 ∧ y = 0)) (hq : ¬(x' = 0 ∧ y' = 0)) :
    emb (x, y) = emb (x', y') ↔ x * y' = x' * y := by
  by_cases hy : y = 0 <;> by_cases hy' : y' = 0
  · subst hy; subst hy'; simp [emb]
  · subst hy
    have hx : x ≠ 0 := fun h => hp ⟨h, rfl⟩
    simp [emb, hy', hx]
  · subst hy'
    have hx' : x' ≠ 0 := fun h => hq ⟨h, rfl⟩
    simp [emb, hy, hx']
  · simp only [emb, if_neg hy, if_neg hy']
    rw [OnePoint.coe_eq_coe, div_eq_div_iff hy hy']

/-- Homogeneous coordinates of a point of the sphere. -/
noncomputable def rep : OnePoint ℂ → ℂ × ℂ
  | ∞ => (1, 0)
  | (z : ℂ) => (z, 1)

lemma rep_ne (a : OnePoint ℂ) : ¬((rep a).1 = 0 ∧ (rep a).2 = 0) := by
  induction a using OnePoint.rec <;> simp [rep]

lemma emb_rep (a : OnePoint ℂ) : emb (rep a) = a := by
  induction a using OnePoint.rec <;> simp [rep, emb]

lemma emb_inf : emb (1, 0) = ∞ := by simp [emb]
lemma emb_zero : emb (0, 1) = ((0 : ℂ) : OnePoint ℂ) := by simp [emb]
lemma emb_one : emb (1, 1) = ((1 : ℂ) : OnePoint ℂ) := by simp [emb]

lemma uniq (g h : GL (Fin 2) ℂ) (h1 : g • (∞ : OnePoint ℂ) = h • (∞ : OnePoint ℂ))
    (h2 : g • ((0 : ℂ) : OnePoint ℂ) = h • ((0 : ℂ) : OnePoint ℂ))
    (h3 : g • ((1 : ℂ) : OnePoint ℂ) = h • ((1 : ℂ) : OnePoint ℂ)) :
    (fun x : OnePoint ℂ => g • x) = fun x => h • x := by
  set k := h⁻¹ * g with hk
  have e : ∀ y : OnePoint ℂ, g • y = h • (k • y) := by
    intro y; rw [hk, mul_smul, smul_inv_smul]
  have k1 : k • (∞ : OnePoint ℂ) = ∞ := by rw [hk, mul_smul, h1, inv_smul_smul]
  have k2 : k • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hk, mul_smul, h2, inv_smul_smul]
  have k3 : k • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [hk, mul_smul, h3, inv_smul_smul]
  rw [smul_infty_eq_self_iff] at k1
  rw [smul_some_eq_ite] at k2 k3
  simp only [k1, zero_mul, zero_add, mul_zero, mul_one, add_zero] at k2 k3
  have d : k 1 1 ≠ 0 := by
    intro hd; rw [if_pos hd] at k2; exact OnePoint.infty_ne_coe _ k2
  rw [if_neg d] at k2 k3
  have k2' : k 0 1 / k 1 1 = 0 := OnePoint.coe_injective k2
  have b0 : k 0 1 = 0 := by
    rcases div_eq_zero_iff.mp k2' with h | h
    · exact h
    · exact absurd h d
  rw [b0, add_zero] at k3
  have a1 : k 0 0 = k 1 1 := (div_eq_one_iff_eq d).mp (OnePoint.coe_injective k3)
  funext x
  rw [e]
  congr 1
  induction x using OnePoint.rec with
  | infty => rw [smul_infty_eq_self_iff]; exact k1
  | coe z =>
    rw [smul_some_eq_ite, k1, b0, a1, zero_mul, zero_add, add_zero, if_neg d]
    congr 1
    field_simp


lemma emb_eq_iff' (p q : ℂ × ℂ) (hp : ¬(p.1 = 0 ∧ p.2 = 0)) (hq : ¬(q.1 = 0 ∧ q.2 = 0)) :
    emb p = emb q ↔ p.1 * q.2 = q.1 * p.2 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  exact emb_eq_iff x y x' y' hp hq

lemma coe_mk (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.det ≠ 0) :
    ((Matrix.GeneralLinearGroup.mkOfDetNeZero A h : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = A := rfl

lemma emb_scale (t : ℂ) (p : ℂ × ℂ) (ht : t ≠ 0) (hp : ¬(p.1 = 0 ∧ p.2 = 0)) :
    emb (t * p.1, t * p.2) = emb p := by
  have hq : ¬((t * p.1, t * p.2).1 = 0 ∧ (t * p.1, t * p.2).2 = 0) := by
    simp only [mul_eq_zero, ht, false_or]; exact hp
  rw [emb_eq_iff' _ _ hq hp]
  simp only
  ring

lemma exists_tri (a b c : OnePoint ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ g : GL (Fin 2) ℂ, g • (∞ : OnePoint ℂ) = a ∧ g • ((0 : ℂ) : OnePoint ℂ) = b ∧
      g • ((1 : ℂ) : OnePoint ℂ) = c := by
  have nz : ∀ x y : OnePoint ℂ, x ≠ y → (rep x).1 * (rep y).2 - (rep y).1 * (rep x).2 ≠ 0 := by
    intro x y hxy h
    apply hxy
    rw [← emb_rep x, ← emb_rep y]
    exact (emb_eq_iff' _ _ (rep_ne x) (rep_ne y)).2 (by linear_combination h)
  set P := rep a with hP
  set Q := rep b with hQ
  set R := rep c with hR
  set α := R.1 * Q.2 - Q.1 * R.2 with hα
  set β := P.1 * R.2 - R.1 * P.2 with hβ
  have hα0 : α ≠ 0 := nz c b (Ne.symm hbc)
  have hβ0 : β ≠ 0 := nz a c hac
  have hpq : P.1 * Q.2 - Q.1 * P.2 ≠ 0 := nz a b hab
  have hdet : (!![α * P.1, β * Q.1; α * P.2, β * Q.2] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    have : α * P.1 * (β * Q.2) - β * Q.1 * (α * P.2) = α * β * (P.1 * Q.2 - Q.1 * P.2) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hα0 hβ0) hpq
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, ?_, ?_, ?_⟩
  · rw [← emb_inf, emb_smul _ _ _ (by simp), coe_mk]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, mul_one, mul_zero, add_zero]
    rw [emb_scale _ _ hα0 (rep_ne a), emb_rep]
  · rw [← emb_zero, emb_smul _ _ _ (by simp), coe_mk]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, mul_one, mul_zero, zero_add]
    rw [emb_scale _ _ hβ0 (rep_ne b), emb_rep]
  · rw [← emb_one, emb_smul _ _ _ (by simp), coe_mk]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, mul_one]
    have e : (α * P.1 + β * Q.1, α * P.2 + β * Q.2) =
        ((P.1 * Q.2 - Q.1 * P.2) * R.1, (P.1 * Q.2 - Q.1 * P.2) * R.2) := by
      rw [hα, hβ]; ext <;> simp only <;> ring
    rw [e, emb_scale _ _ hpq (rep_ne c), emb_rep]

/-! Gaussian integer model. -/

abbrev GI := GaussianInt
abbrev Pt := GI × GI
abbrev Mt := GI × GI × GI × GI

def gdet (p q : Pt) : GI := p.1 * q.2 - q.1 * p.2
def gapp (M : Mt) (p : Pt) : Pt := (M.1 * p.1 + M.2.1 * p.2, M.2.2.1 * p.1 + M.2.2.2 * p.2)
def mdet (M : Mt) : GI := M.1 * M.2.2.2 - M.2.1 * M.2.2.1
abbrev gnz (p : Pt) : Prop := ¬(p.1 = 0 ∧ p.2 = 0)

noncomputable def E (p : Pt) : OnePoint ℂ := emb ((p.1 : ℂ), (p.2 : ℂ))

lemma gnz_c {p : Pt} (h : gnz p) : ¬((p.1 : ℂ) = 0 ∧ (p.2 : ℂ) = 0) := by
  simpa [gnz, GaussianInt.toComplex_eq_zero] using h

lemma mdet_c (M : Mt) (h : mdet M ≠ 0) :
    (!![(M.1 : ℂ), M.2.1; M.2.2.1, M.2.2.2] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
  rw [Matrix.det_fin_two_of]
  have : ((mdet M : GI) : ℂ) ≠ 0 := by rwa [Ne, GaussianInt.toComplex_eq_zero]
  simpa [mdet] using this

noncomputable def G (M : Mt) : GL (Fin 2) ℂ :=
  if h : mdet M ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero _ (mdet_c M h) else 1

lemma coe_G (M : Mt) (h : mdet M ≠ 0) :
    ((G M : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![(M.1 : ℂ), M.2.1; M.2.2.1, M.2.2.2] := by
  rw [G, dif_pos h]; rfl

lemma G_smul (M : Mt) (h : mdet M ≠ 0) (p : Pt) (hp : gnz p) : G M • E p = E (gapp M p) := by
  unfold E
  rw [emb_smul _ _ _ (gnz_c hp), coe_G M h]
  simp [gapp]

lemma E_eq_iff (p q : Pt) (hp : gnz p) (hq : gnz q) : E p = E q ↔ gdet p q = 0 := by
  unfold E
  rw [emb_eq_iff _ _ _ _ (gnz_c hp) (gnz_c hq), ← sub_eq_zero, ← GaussianInt.toComplex_eq_zero]
  simp [gdet]

def gi (a b : ℤ) : GI := ⟨a, b⟩
def P6 : Fin 6 → Pt := ![(1, 0), (0, 1), (1, 1), (-1, 1), (gi 0 1, 1), (gi 0 (-1), 1)]
def e1 : Pt := (1, 0)
def e2 : Pt := (0, 1)
def e3 : Pt := (1, 1)

lemma E_e1 : E e1 = ∞ := by simp [E, e1, emb]
lemma E_e2 : E e2 = ((0 : ℂ) : OnePoint ℂ) := by simp [E, e2, emb]
lemma E_e3 : E e3 = ((1 : ℂ) : OnePoint ℂ) := by simp [E, e3, emb]

lemma X0_eq : X0 = Set.range (fun i => E (P6 i)) := by
  have v : ∀ i, E (P6 i) = ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      ((-1 : ℂ) : OnePoint ℂ), ((I : ℂ) : OnePoint ℂ), ((-I : ℂ) : OnePoint ℂ)] i := by
    intro i
    fin_cases i <;> simp [E, P6, emb, gi, GaussianInt.toComplex_def']
  ext x
  simp only [Set.mem_range, v]
  constructor
  · rintro (h | h | h | h | h | h) <;> subst h
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [X0]


abbrev Tr := Fin 6 × Fin 6 × Fin 6
abbrev dist (T : Tr) : Prop := T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2

def hm (P Q R : Pt) : Mt := (gdet R Q * P.1, gdet P R * Q.1, gdet R Q * P.2, gdet P R * Q.2)
def hT (T : Tr) : Mt := hm (P6 T.1) (P6 T.2.1) (P6 T.2.2)

abbrev maps {n m : ℕ} (M : Mt) (C : Fin n → Pt) (D : Fin m → Pt) : Prop :=
  (∀ s, ∃ t, gdet (gapp M (C s)) (D t) = 0) ∧ (∀ t, ∃ s, gdet (gapp M (C s)) (D t) = 0)
abbrev okM {n : ℕ} (M : Mt) (C : Fin n → Pt) : Prop := mdet M ≠ 0 ∧ ∀ s, gnz (C s) ∧ gnz (gapp M (C s))
abbrev okE (M : Mt) : Prop := gnz (gapp M e1) ∧ gnz (gapp M e2) ∧ gnz (gapp M e3)

def U4m : Fin 4 → GI := ![1, -1, gi 0 1, gi 0 (-1)]
def oct (a b : Fin 4) : Fin 3 → Mt :=
  ![(U4m a, 0, 0, 1), (0, U4m a, 1, 0), (U4m a, U4m a * U4m b, 1, -U4m b)]

def C5 : Fin 5 → Fin 6 → Pt :=
  ![![(1, 0), (0, 1), (1, 1), (-1, 1), (gi 0 1, 1), (gi 0 (-1), 1)],
    ![(1, 0), (0, 1), (1, 1), (2, 1), (gi 1 1, 1), (gi 1 (-1), 1)],
    ![(1, 0), (0, 1), (1, 1), (1, 2), (gi 1 1, 2), (gi 1 (-1), 2)],
    ![(1, 0), (0, 1), (1, 1), (gi 0 1, 1), (gi 1 1, 1), (gi 1 1, 2)],
    ![(1, 0), (0, 1), (1, 1), (gi 0 (-1), 1), (gi 1 (-1), 1), (gi 1 (-1), 2)]]

lemma F0 : (∀ i, gnz (P6 i)) ∧ ∀ i j, gdet (P6 i) (P6 j) = 0 → i = j := by decide +kernel

lemma F1 : ∀ T : Tr, dist T → okM (hT T) P6 ∧ okE (hT T) ∧ gdet (gapp (hT T) e1) (P6 T.1) = 0 ∧
    gdet (gapp (hT T) e2) (P6 T.2.1) = 0 ∧ gdet (gapp (hT T) e3) (P6 T.2.2) = 0 := by
  decide +kernel

lemma F2 : (Finset.univ.filter (fun T : Tr => dist T ∧ maps (hT T) P6 P6)).card = 24 := by
  decide +kernel

lemma F3a : ∀ a b k, okM (oct a b k) P6 ∧ maps (oct a b k) P6 P6 := by decide +kernel

lemma F3b : ∀ T : Tr, dist T → maps (hT T) P6 P6 → ∃ a b k, okE (oct a b k) ∧
    gdet (gapp (oct a b k) e1) (gapp (hT T) e1) = 0 ∧
    gdet (gapp (oct a b k) e2) (gapp (hT T) e2) = 0 ∧
    gdet (gapp (oct a b k) e3) (gapp (hT T) e3) = 0 := by
  decide +kernel

lemma F4a : ∀ T : Tr, dist T → ∃ m, okM (hT T) (C5 m) ∧ maps (hT T) (C5 m) P6 := by
  decide +kernel

lemma F4b : ∀ m, ∃ T : Tr, dist T ∧ okM (hT T) (C5 m) ∧ maps (hT T) (C5 m) P6 := by
  decide +kernel

lemma F4c : ∀ m, C5 m 0 = e1 ∧ C5 m 1 = e2 ∧ C5 m 2 = e3 := by decide +kernel

lemma F4d : (∀ m c, gnz (C5 m c)) ∧
    ∀ m m', m ≠ m' → ∃ c, ∀ c', gdet (C5 m c) (C5 m' c') ≠ 0 := by
  decide +kernel


def R {n : ℕ} (C : Fin n → Pt) : Set (OnePoint ℂ) := Set.range fun s => E (C s)

lemma image_eq {n m : ℕ} (M : Mt) (C : Fin n → Pt) (D : Fin m → Pt) (hM : okM M C)
    (hD : ∀ t, gnz (D t)) (h : maps M C D) : (fun x => G M • x) '' R C = R D := by
  ext y
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := h.1 s
    refine ⟨t, ?_⟩
    simp only
    rw [G_smul M hM.1 _ (hM.2 s).1]
    exact ((E_eq_iff _ _ (hM.2 s).2 (hD t)).2 ht).symm
  · rintro ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := h.2 t
    refine ⟨E (C s), ⟨s, rfl⟩, ?_⟩
    simp only
    rw [G_smul M hM.1 _ (hM.2 s).1]
    exact (E_eq_iff _ _ (hM.2 s).2 (hD t)).2 hs

lemma maps_of_image {n m : ℕ} (M : Mt) (C : Fin n → Pt) (D : Fin m → Pt) (hM : okM M C)
    (hD : ∀ t, gnz (D t)) (heq : (fun x => G M • x) '' R C = R D) : maps M C D := by
  constructor
  · intro s
    have : G M • E (C s) ∈ R D := by rw [← heq]; exact ⟨E (C s), ⟨s, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := this
    rw [G_smul M hM.1 _ (hM.2 s).1] at ht
    exact ⟨t, (E_eq_iff _ _ (hM.2 s).2 (hD t)).1 ht.symm⟩
  · intro t
    have : E (D t) ∈ (fun x => G M • x) '' R C := by rw [heq]; exact ⟨t, rfl⟩
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := this
    simp only at hs
    rw [G_smul M hM.1 _ (hM.2 s).1] at hs
    exact ⟨s, (E_eq_iff _ _ (hM.2 s).2 (hD t)).1 hs⟩

lemma X0_R : X0 = R P6 := X0_eq

lemma E6_inj {i j : Fin 6} (h : E (P6 i) = E (P6 j)) : i = j :=
  F0.2 i j ((E_eq_iff _ _ (F0.1 i) (F0.1 j)).1 h)

lemma hT_vals (T : Tr) (hd : dist T) :
    G (hT T) • (∞ : OnePoint ℂ) = E (P6 T.1) ∧
    G (hT T) • ((0 : ℂ) : OnePoint ℂ) = E (P6 T.2.1) ∧
    G (hT T) • ((1 : ℂ) : OnePoint ℂ) = E (P6 T.2.2) := by
  obtain ⟨hM, hE, d1, d2, d3⟩ := F1 T hd
  refine ⟨?_, ?_, ?_⟩
  · rw [← E_e1, G_smul _ hM.1 _ (by decide), E_eq_iff _ _ hE.1 (F0.1 _)]; exact d1
  · rw [← E_e2, G_smul _ hM.1 _ (by decide), E_eq_iff _ _ hE.2.1 (F0.1 _)]; exact d2
  · rw [← E_e3, G_smul _ hM.1 _ (by decide), E_eq_iff _ _ hE.2.2 (F0.1 _)]; exact d3

lemma P6_0 : E (P6 0) = ∞ := E_e1
lemma P6_1 : E (P6 1) = ((0 : ℂ) : OnePoint ℂ) := E_e2
lemma P6_2 : E (P6 2) = ((1 : ℂ) : OnePoint ℂ) := E_e3

lemma inf_ne_zero : (∞ : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) := OnePoint.infty_ne_coe _
lemma inf_ne_one : (∞ : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := OnePoint.infty_ne_coe _
lemma zero_ne_one' : ((0 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := by
  intro h; exact zero_ne_one (OnePoint.coe_injective h)

lemma stab_char (f : OnePoint ℂ → OnePoint ℂ) :
    f ∈ {f ∈ moebius | f '' X0 = X0} ↔
      ∃ T : Tr, (dist T ∧ maps (hT T) P6 P6) ∧ f = fun x => G (hT T) • x := by
  constructor
  · rintro ⟨⟨g, rfl⟩, hf⟩
    simp only at hf
    rw [X0_R] at hf
    have mem : ∀ x ∈ R P6, g • x ∈ R P6 := fun x hx => by rw [← hf]; exact ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem _ ⟨0, P6_0⟩
    obtain ⟨j, hj⟩ := mem _ ⟨1, P6_1⟩
    obtain ⟨k, hk⟩ := mem _ ⟨2, P6_2⟩
    have hd : dist (i, j, k) := by
      refine ⟨?_, ?_, ?_⟩ <;> intro e <;> simp only at e <;> subst e
      · exact inf_ne_zero (MulAction.injective g (hi.symm.trans hj))
      · exact inf_ne_one (MulAction.injective g (hi.symm.trans hk))
      · exact zero_ne_one' (MulAction.injective g (hj.symm.trans hk))
    obtain ⟨v1, v2, v3⟩ := hT_vals _ hd
    have hact : (fun x : OnePoint ℂ => g • x) = fun x => G (hT (i, j, k)) • x :=
      uniq _ _ (hi.symm.trans v1.symm) (hj.symm.trans v2.symm) (hk.symm.trans v3.symm)
    refine ⟨(i, j, k), ⟨hd, ?_⟩, hact⟩
    rw [hact] at hf
    exact maps_of_image _ _ _ (F1 _ hd).1 F0.1 hf
  · rintro ⟨T, ⟨hd, hmaps⟩, rfl⟩
    refine ⟨⟨G (hT T), rfl⟩, ?_⟩
    show (fun x : OnePoint ℂ => G (hT T) • x) '' X0 = X0
    rw [X0_R]
    exact image_eq _ _ _ (F1 _ hd).1 F0.1 hmaps

lemma U4_mem (a : Fin 4) : ((U4m a : GI) : ℂ) ∈ U4 := by
  fin_cases a <;> simp [U4m, U4, gi, GaussianInt.toComplex_def']

lemma U4_lift {u : ℂ} (hu : u ∈ U4) : ∃ a, ((U4m a : GI) : ℂ) = u := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [U4m]⟩
  · exact ⟨1, by simp [U4m]⟩
  · exact ⟨2, by simp [U4m, gi, GaussianInt.toComplex_def']⟩
  · exact ⟨3, by simp [U4m, gi, GaussianInt.toComplex_def']⟩

lemma oct_mat (a b : Fin 4) (k : Fin 3) :
    ((G (oct a b k) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ![!![((U4m a : GI) : ℂ), 0; 0, 1], !![0, ((U4m a : GI) : ℂ); 1, 0],
        !![((U4m a : GI) : ℂ), ((U4m a : GI) : ℂ) * ((U4m b : GI) : ℂ); 1, -((U4m b : GI) : ℂ)]] k := by
  rw [coe_G _ (F3a a b k).1.1]
  fin_cases k <;> simp [oct]

lemma part1 : {f ∈ moebius | f '' X0 = X0} =
    {f | ∃ g : GL (Fin 2) ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ octahedral ∧
      f = fun x => g • x} := by
  ext f
  constructor
  · intro hf
    obtain ⟨T, ⟨hd, hmaps⟩, rfl⟩ := (stab_char f).1 hf
    obtain ⟨a, b, k, hE, d1, d2, d3⟩ := F3b T hd hmaps
    have hO := (F3a a b k).1.1
    have hM := (F1 T hd).1.1
    have hE' := (F1 T hd).2.1
    have hact : (fun x : OnePoint ℂ => G (oct a b k) • x) = fun x => G (hT T) • x := by
      apply uniq
      · rw [← E_e1, G_smul _ hO _ (by decide), G_smul _ hM _ (by decide),
          E_eq_iff _ _ hE.1 hE'.1]; exact d1
      · rw [← E_e2, G_smul _ hO _ (by decide), G_smul _ hM _ (by decide),
          E_eq_iff _ _ hE.2.1 hE'.2.1]; exact d2
      · rw [← E_e3, G_smul _ hO _ (by decide), G_smul _ hM _ (by decide),
          E_eq_iff _ _ hE.2.2 hE'.2.2]; exact d3
    refine ⟨G (oct a b k), ?_, hact.symm⟩
    rw [oct_mat]
    refine ⟨_, U4_mem a, _, U4_mem b, ?_⟩
    fin_cases k <;> simp
  · rintro ⟨g, ⟨u, hu, w, hw, hM⟩, rfl⟩
    obtain ⟨a, rfl⟩ := U4_lift hu
    obtain ⟨b, rfl⟩ := U4_lift hw
    have key : ∃ k, g = G (oct a b k) := by
      rcases hM with h | h | h
      · exact ⟨0, Units.ext (by rw [h, oct_mat]; rfl)⟩
      · exact ⟨1, Units.ext (by rw [h, oct_mat]; rfl)⟩
      · exact ⟨2, Units.ext (by rw [h, oct_mat]; rfl)⟩
    obtain ⟨k, rfl⟩ := key
    refine ⟨⟨_, rfl⟩, ?_⟩
    show (fun x : OnePoint ℂ => G (oct a b k) • x) '' X0 = X0
    rw [X0_R]
    exact image_eq _ _ _ (F3a a b k).1 F0.1 (F3a a b k).2

lemma part2 : {f ∈ moebius | f '' X0 = X0}.ncard = 24 := by
  have e : {f ∈ moebius | f '' X0 = X0} = Set.range
      (fun T : {T : Tr // dist T ∧ maps (hT T) P6 P6} => fun x => G (hT T.1) • x) := by
    ext f
    rw [stab_char]
    constructor
    · rintro ⟨T, hT', rfl⟩; exact ⟨⟨T, hT'⟩, rfl⟩
    · rintro ⟨⟨T, hT'⟩, rfl⟩; exact ⟨T, hT', rfl⟩
  rw [e, Set.ncard_range_of_injective]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact F2
  · intro x y h
    obtain ⟨T, hd, _⟩ := x
    obtain ⟨T', hd', _⟩ := y
    obtain ⟨v1, v2, v3⟩ := hT_vals T hd
    obtain ⟨w1, w2, w3⟩ := hT_vals T' hd'
    have q1 := congrFun h ∞
    have q2 := congrFun h ((0 : ℂ) : OnePoint ℂ)
    have q3 := congrFun h ((1 : ℂ) : OnePoint ℂ)
    simp only at q1 q2 q3
    rw [v1, w1] at q1
    rw [v2, w2] at q2
    rw [v3, w3] at q3
    obtain ⟨t1, t2, t3⟩ := T
    obtain ⟨s1, s2, s3⟩ := T'
    simp only at q1 q2 q3
    apply Subtype.ext
    simp only [E6_inj q1, E6_inj q2, E6_inj q3]

lemma configs_shift (g : GL (Fin 2) ℂ) (Y : Set (OnePoint ℂ)) (hY : Y ∈ configs) :
    (fun x => g • x) '' Y ∈ configs := by
  obtain ⟨_, ⟨h, rfl⟩, rfl⟩ := hY
  refine ⟨_, ⟨g * h, rfl⟩, ?_⟩
  rw [Set.image_image]
  simp only [mul_smul]

lemma S0_eq : {Y ∈ configs | ∞ ∈ Y ∧ ((0 : ℂ) : OnePoint ℂ) ∈ Y ∧ ((1 : ℂ) : OnePoint ℂ) ∈ Y} =
    Set.range (fun m : Fin 5 => R (C5 m)) := by
  ext Y
  constructor
  · rintro ⟨⟨_, ⟨h, rfl⟩, rfl⟩, h1, h2, h3⟩
    simp only at h1 h2 h3
    rw [X0_R] at h1 h2 h3
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h1
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h2
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h3
    simp only at hi hj hk
    have hd : dist (i, j, k) := by
      refine ⟨?_, ?_, ?_⟩ <;> intro e <;> simp only at e <;> subst e
      · exact inf_ne_zero (hi.symm.trans hj)
      · exact inf_ne_one (hi.symm.trans hk)
      · exact zero_ne_one' (hj.symm.trans hk)
    have hi' : h⁻¹ • (∞ : OnePoint ℂ) = E (P6 i) := by rw [← hi, inv_smul_smul]
    have hj' : h⁻¹ • ((0 : ℂ) : OnePoint ℂ) = E (P6 j) := by rw [← hj, inv_smul_smul]
    have hk' : h⁻¹ • ((1 : ℂ) : OnePoint ℂ) = E (P6 k) := by rw [← hk, inv_smul_smul]
    obtain ⟨v1, v2, v3⟩ := hT_vals _ hd
    have hact : (fun x : OnePoint ℂ => h⁻¹ • x) = fun x => G (hT (i, j, k)) • x :=
      uniq _ _ (hi'.trans v1.symm) (hj'.trans v2.symm) (hk'.trans v3.symm)
    obtain ⟨m, hok, hmaps⟩ := F4a _ hd
    refine ⟨m, ?_⟩
    have := image_eq _ _ _ hok F0.1 hmaps
    rw [← hact] at this
    show R (C5 m) = (fun x => h • x) '' X0
    rw [X0_R, ← this, Set.image_image]
    simp only [smul_inv_smul, Set.image_id']
  · rintro ⟨m, rfl⟩
    obtain ⟨T, hd, hok, hmaps⟩ := F4b m
    have := image_eq _ _ _ hok F0.1 hmaps
    obtain ⟨c1, c2, c3⟩ := F4c m
    refine ⟨⟨_, ⟨(G (hT T))⁻¹, rfl⟩, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩, ⟨2, ?_⟩⟩
    · show R (C5 m) = (fun x => (G (hT T))⁻¹ • x) '' X0
      rw [X0_R, ← this, Set.image_image]
      simp only [inv_smul_smul, Set.image_id']
    · simp only; rw [c1]; exact E_e1
    · simp only; rw [c2]; exact E_e2
    · simp only; rw [c3]; exact E_e3

lemma part3 (a b c : OnePoint ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    {Y ∈ configs | a ∈ Y ∧ b ∈ Y ∧ c ∈ Y}.ncard = 5 := by
  obtain ⟨g, ga, gb, gc⟩ := exists_tri a b c hab hac hbc
  have e : {Y ∈ configs | a ∈ Y ∧ b ∈ Y ∧ c ∈ Y} = (fun Y => (fun x => g • x) '' Y) ''
      {Y ∈ configs | ∞ ∈ Y ∧ ((0 : ℂ) : OnePoint ℂ) ∈ Y ∧ ((1 : ℂ) : OnePoint ℂ) ∈ Y} := by
    ext Y
    constructor
    · rintro ⟨hY, h1, h2, h3⟩
      refine ⟨(fun x => g⁻¹ • x) '' Y, ⟨configs_shift _ _ hY, ⟨a, h1, ?_⟩, ⟨b, h2, ?_⟩,
        ⟨c, h3, ?_⟩⟩, ?_⟩
      · simp only; rw [← ga, inv_smul_smul]
      · simp only; rw [← gb, inv_smul_smul]
      · simp only; rw [← gc, inv_smul_smul]
      · simp only [Set.image_image, smul_inv_smul, Set.image_id']
    · rintro ⟨Y', ⟨hY', h1, h2, h3⟩, rfl⟩
      exact ⟨configs_shift _ _ hY', ⟨_, h1, ga⟩, ⟨_, h2, gb⟩, ⟨_, h3, gc⟩⟩
  rw [e, Set.ncard_image_of_injective _ (Set.image_injective.2 (MulAction.injective g)), S0_eq,
    Set.ncard_range_of_injective]
  · simp
  · intro m m' h
    by_contra hne
    obtain ⟨c, hc⟩ := F4d.2 m m' hne
    have : E (C5 m c) ∈ R (C5 m') := by
      show E (C5 m c) ∈ (fun m => R (C5 m)) m'
      rw [← h]; exact ⟨c, rfl⟩
    obtain ⟨c', hc'⟩ := this
    exact hc c' ((E_eq_iff _ _ (F4d.1 m c) (F4d.1 m' c')).1 hc'.symm)

end P97284

theorem OMA.solution : type_of% @OMA.S_mo_97284.main :=
  ⟨P97284.part1, P97284.part2, P97284.part3⟩
