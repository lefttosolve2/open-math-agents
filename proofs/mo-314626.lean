import OMAStatements.S_mo_314626
namespace OMA.MO314626

open Equiv Finset

/-- generic transfer cocycle -/
theorem tr_cocycle {G X K : Type*} [Group G] [Fintype X] [Mul K]
    (act : G → X → X) (hact : ∀ g h x, act (g * h) x = act g (act h x))
    (hact1 : ∀ x, act 1 x = x)
    (φ : X → G → K) (hφ : ∀ x g h, φ x (g * h) = φ (act h x) g * φ x h)
    (L : Set K) (hL : ∀ x g, φ x g ∈ L)
    (ω : K → K → K → ZMod 12)
    (hω : ∀ a b c d, a ∈ L → b ∈ L → c ∈ L → d ∈ L →
      ω b c d - ω (a * b) c d + ω a (b * c) d - ω a b (c * d) + ω a b c = 0) :
    OMA.S_mo_314626.IsThreeCocycle
      (fun g1 g2 g3 : G => ∑ x, ω (φ (act (g2 * g3) x) g1) (φ (act g3 x) g2) (φ x g3)) := by
  intro g1 g2 g3 g4
  have hb : Function.Bijective (act g4) := by
    constructor
    · intro x y h
      have := congrArg (act g4⁻¹) h
      simpa [← hact, hact1] using this
    · intro y
      exact ⟨act g4⁻¹ y, by rw [← hact]; simp [hact1]⟩
  have key : (∑ x, ω (φ (act (g2 * g3) x) g1) (φ (act g3 x) g2) (φ x g3)) =
      ∑ x, ω (φ (act (g2 * g3) (act g4 x)) g1) (φ (act g3 (act g4 x)) g2) (φ (act g4 x) g3) :=
    (Fintype.sum_bijective (act g4) hb _ _ (fun _ => rfl)).symm
  simp only
  rw [key]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro x _
  simp only [hact, hφ]
  exact hω _ _ _ _ (hL _ _) (hL _ _) (hL _ _) (hL _ _)

end OMA.MO314626
namespace OMA.MO314626

open Equiv Finset

theorem cocycle_add {G : Type*} [Mul G] (c d : G → G → G → ZMod 12)
    (hc : OMA.S_mo_314626.IsThreeCocycle c) (hd : OMA.S_mo_314626.IsThreeCocycle d) :
    OMA.S_mo_314626.IsThreeCocycle (fun a b e => c a b e + d a b e) := by
  intro g1 g2 g3 g4
  have h1 := hc g1 g2 g3 g4
  have h2 := hd g1 g2 g3 g4
  linear_combination h1 + h2

theorem cocycle_sub_cob {G : Type*} [Semigroup G] (c : G → G → G → ZMod 12) (f : G → G → ZMod 12)
    (hc : OMA.S_mo_314626.IsThreeCocycle c) :
    OMA.S_mo_314626.IsThreeCocycle
      (fun a b e => c a b e - (f b e - f (a * b) e + f a (b * e) - f a b)) := by
  intro g1 g2 g3 g4
  have h1 := hc g1 g2 g3 g4
  simp only [mul_assoc] at *
  linear_combination h1

def tD : List ℕ := [0, 0, 0, 2, 3, 3, 1, 0, 0, 0, 0, 1, 3, 3, 2, 0, 0, 2, 3, 3, 1, 0, 0, 0, 0, 2, 2, 2, 2, 3, 1, 1, 0, 0, 2, 1, 1, 1, 1, 3, 0, 0, 3, 1, 1, 1, 1, 2, 0, 3, 3, 3, 3, 1, 2, 2, 0, 1, 3, 3, 2, 0, 0, 0, 1, 1, 1, 3, 0, 0, 2, 1, 3, 3, 2, 3, 3, 3, 0, 2, 0, 2, 0, 3, 3, 1, 0, 2, 3, 2, 2, 2, 2, 1, 0, 3, 2, 2, 3, 1, 0, 0, 1, 3, 2, 2, 0, 3, 1, 1, 3, 0, 1, 3, 0, 0, 3, 3, 1, 2, 0, 1, 0, 1, 0, 3, 1, 3, 0, 0, 0, 2, 3, 3, 1, 0, 2, 2, 2, 0, 3, 0, 1, 0, 0, 3, 3, 2, 2, 2, 1, 3, 3, 2, 1, 2, 0, 1, 2, 3, 2, 1, 1, 3, 2, 3, 0, 1, 2, 2, 0, 2, 2, 1, 1, 1, 2, 1, 3, 1, 3, 3, 3, 2, 1, 1, 2, 0, 1, 3, 3, 2, 3, 3, 3, 1, 2, 2, 0, 3, 3, 3, 0, 2, 0, 1, 3, 2, 1, 1, 1, 1, 1, 2, 3, 0, 1, 1, 3, 1, 1, 3, 3, 2, 0, 3, 1, 2, 3, 2, 3, 3, 0, 0, 1, 0, 1, 2, 3, 0, 0, 2, 0, 1, 2, 1, 1, 2, 0, 3, 3, 0, 2, 3, 0, 0, 0, 0, 0, 2, 3, 3, 1, 0, 1, 3, 3, 0, 0, 2, 0, 3, 2, 1, 1, 2, 2, 1, 0, 0, 1, 3, 0, 2, 1, 3, 3, 0, 0, 2, 1, 3, 3, 1, 2, 3, 3, 3, 2, 1, 2, 2, 3, 0, 2, 3, 0, 1, 0, 1, 3, 1, 3, 1, 1, 1, 1, 3, 0, 1, 2, 2, 2, 0, 1, 1, 3, 2, 3, 1, 2, 0, 3, 1, 0, 2, 3, 2, 0, 1, 3, 0, 2, 3, 1, 2, 3, 2, 3, 2, 1, 0, 1, 3, 1, 3, 1, 3, 1, 3, 2, 2, 3, 1, 3, 3, 0, 1, 2, 3, 3, 3, 1, 2, 0, 0, 2, 1, 2, 2, 1, 0, 1, 1, 2, 2, 2, 0, 1, 1, 3, 2, 3, 0, 3, 3, 0, 2, 3, 0, 0, 0, 3, 1, 2, 0, 2, 2, 2, 2, 0, 3, 0, 1, 2, 3, 0, 1, 3, 2, 2, 1, 0, 2, 1, 2, 0, 3, 3, 3, 2, 3, 2, 1, 1, 2, 1, 0, 2, 1, 2, 0, 0, 2, 3, 0, 2, 3, 0, 0, 0, 2, 3, 3, 1, 0, 1, 2, 0, 0, 2, 0, 0, 1, 2, 2, 3, 2, 2, 0, 2, 0, 1, 3, 2, 0, 2, 1, 3, 3, 3, 2, 0, 0, 0, 3, 0, 3, 2, 1, 2, 0, 1, 1, 1, 1, 3, 0, 0, 2, 3, 0, 2, 2, 0, 2, 1, 2, 3, 0, 3, 2]

def tF : List ℕ := [0, 0, 1, 3, 2, 0, 3, 0, 3, 1, 2, 0, 3, 3, 0, 0, 3, 2, 0, 1, 2, 3, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def t3 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def d8i (a : Perm (Fin 4)) : ℕ := 2 * (a 0).val + (if a 1 = a 0 + 1 then 0 else 1)
def s3i4 (a : Perm (Fin 4)) : ℕ := 2 * (a 0).val + (if (a 1).val = ((a 0).val + 1) % 3 then 0 else 1)
def s3i (a : Perm (Fin 3)) : ℕ := 2 * (a 0).val + (if (a 1).val = ((a 0).val + 1) % 3 then 0 else 1)

def ωD (a b c : Perm (Fin 4)) : ZMod 12 :=
  3 * ((tD.getD (d8i a * 64 + d8i b * 8 + d8i c) 0 : ℕ) : ZMod 12)

def cD : Perm (Fin 4) := finRotate 4

def D8list : List (Perm (Fin 4)) :=
  [1, cD, cD^2, cD^3, swap 1 3, swap 1 3 * cD, swap 1 3 * cD^2, swap 1 3 * cD^3]

theorem ωD_cocycle : ∀ a ∈ D8list, ∀ b ∈ D8list, ∀ c ∈ D8list, ∀ d ∈ D8list,
    ωD b c d - ωD (a * b) c d + ωD a (b * c) d - ωD a b (c * d) + ωD a b c = 0 := by
  decide +kernel

end OMA.MO314626
namespace OMA.MO314626

open Equiv Finset

def partner : Fin 3 → Fin 4 → Fin 4 := ![![2,3,0,1],![1,0,3,2],![3,2,1,0]]
def enc : Fin 4 → Fin 3 := ![0,1,0,2]
def actP (g : Perm (Fin 4)) (x : Fin 3) : Fin 3 := enc (g (partner x (g⁻¹ 0)))
def rho : Fin 3 → Perm (Fin 4) := ![1, swap 1 2, swap 2 3]
def φ4 (x : Fin 3) (g : Perm (Fin 4)) : Perm (Fin 4) := (rho (actP g x))⁻¹ * g * rho x

theorem actP_mul : ∀ g h x, actP (g * h) x = actP g (actP h x) := by decide +kernel
theorem actP_one : ∀ x, actP 1 x = x := by decide +kernel
theorem φ4_mul (x : Fin 3) (g h : Perm (Fin 4)) : φ4 x (g * h) = φ4 (actP h x) g * φ4 x h := by
  simp [φ4, actP_mul, mul_assoc]
theorem φ4_mem : ∀ x g, φ4 x g ∈ D8list := by decide +kernel

def f4 (a b : Perm (Fin 4)) : ZMod 12 := 3 * ((tF.getD (s3i4 a * 6 + s3i4 b) 0 : ℕ) : ZMod 12)

def ω4 (a b c : Perm (Fin 4)) : ZMod 12 :=
  (∑ x : Fin 3, ωD (φ4 (actP (b * c) x) a) (φ4 (actP c x) b) (φ4 x c)) -
    (f4 b c - f4 (a * b) c + f4 a (b * c) - f4 a b)

theorem ω4_cocycle : OMA.S_mo_314626.IsThreeCocycle ω4 := by
  have := tr_cocycle actP actP_mul actP_one φ4 φ4_mul {a | a ∈ D8list} φ4_mem ωD
    (fun a b c d ha hb hc hd => ωD_cocycle a ha b hb c hc d hd)
  exact cocycle_sub_cob _ f4 this

def S3l4 : List (Perm (Fin 4)) :=
  [1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1]

theorem S3l4_mem : ∀ a : Perm (Fin 4), a 3 = 3 → a ∈ S3l4 := by decide +kernel

theorem ω4_van_l : ∀ a ∈ S3l4, ∀ b ∈ S3l4, ∀ c ∈ S3l4, ω4 a b c = 0 := by decide +kernel

theorem ω4_van (a b c : Perm (Fin 4)) (ha : a 3 = 3) (hb : b 3 = 3) (hc : c 3 = 3) :
    ω4 a b c = 0 :=
  ω4_van_l a (S3l4_mem a ha) b (S3l4_mem b hb) c (S3l4_mem c hc)

theorem ω4_eval : ∑ i ∈ range 4, ω4 cD (cD ^ i) cD = 3 := by decide +kernel

theorem ω4_tors (a b c : Perm (Fin 4)) : 4 * ω4 a b c = 0 := by
  have h : (4 : ZMod 12) * 3 = 0 := by decide
  simp only [ω4, ωD, f4, mul_sub, mul_add, Finset.mul_sum, ← mul_assoc, h, zero_mul,
    Finset.sum_const_zero, sub_zero, add_zero, sub_self]

def ω3 (a b c : Perm (Fin 3)) : ZMod 12 :=
  4 * ((t3.getD (s3i a * 36 + s3i b * 6 + s3i c) 0 : ℕ) : ZMod 12)

theorem ω3_cocycle : OMA.S_mo_314626.IsThreeCocycle ω3 := by
  unfold OMA.S_mo_314626.IsThreeCocycle; decide +kernel

theorem ω3_van : ∀ a b c : Perm (Fin 3), a 2 = 2 → b 2 = 2 → c 2 = 2 → ω3 a b c = 0 := by
  decide +kernel

theorem ω3_eval : ∑ i ∈ range 3, ω3 (finRotate 3) (finRotate 3 ^ i) (finRotate 3) = 4 := by
  decide +kernel

theorem ω3_tors (a b c : Perm (Fin 3)) : 3 * ω3 a b c = 0 := by
  have h : (3 : ZMod 12) * 4 = 0 := by decide
  simp only [ω3, ← mul_assoc, h, zero_mul]

end OMA.MO314626

namespace OMA.MO314626

open Equiv Finset

section Gen
variable {k n : ℕ} (hk : k ≤ n)

def eT : Fin k ≃ {i : Fin n // i.val < k} where
  toFun i := ⟨⟨i.val, lt_of_lt_of_le i.2 hk⟩, i.2⟩
  invFun j := ⟨j.1.val, j.2⟩
  left_inv i := rfl
  right_inv j := rfl

def TT (k n : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < k)

abbrev XX (k n : ℕ) := {s : Finset (Fin n) // s.card = k}

def actX (g : Perm (Fin n)) (x : XX k n) : XX k n := ⟨x.1.map g.toEmbedding, by simp [x.2]⟩

theorem actX_mul (g h : Perm (Fin n)) (x : XX k n) : actX (g * h) x = actX g (actX h x) := by
  apply Subtype.ext; simp [actX, Finset.map_map]; rfl

theorem actX_one (x : XX k n) : actX 1 x = x := by
  apply Subtype.ext; simp only [actX]; exact Finset.map_refl

noncomputable def σX (x : XX k n) : Perm (Fin n) :=
  if x.1 = TT k n then 1 else
    Equiv.extendSubtype ((eT hk).symm.trans (x.1.orderIsoOfFin x.2).toEquiv)

theorem σX_mem (x : XX k n) (i : Fin n) : i.val < k ↔ σX hk x i ∈ x.1 := by
  unfold σX
  split_ifs with h
  · simp [h, TT]
  · constructor
    · intro hi
      exact Equiv.extendSubtype_mem _ i hi
    · intro hi
      by_contra hc
      exact Equiv.extendSubtype_not_mem _ i hc hi

noncomputable def φX (x : XX k n) (g : Perm (Fin n)) : Perm (Fin n) :=
  (σX hk (actX g x))⁻¹ * g * σX hk x

theorem φX_mul (x : XX k n) (g h : Perm (Fin n)) :
    φX hk x (g * h) = φX hk (actX h x) g * φX hk x h := by
  simp only [φX, actX_mul]; group

def LL (k n : ℕ) : Set (Perm (Fin n)) := {a | ∀ i : Fin n, (a i).val < k ↔ i.val < k}

theorem φX_mem (x : XX k n) (g : Perm (Fin n)) : φX hk x g ∈ LL k n := by
  intro i
  simp only [φX, Perm.mul_apply]
  rw [σX_mem hk (actX g x), σX_mem hk x]
  simp [actX]


open Classical in
noncomputable def resK (a : Perm (Fin n)) : Perm (Fin k) :=
  if h : ∀ i : Fin n, (a i).val < k ↔ i.val < k then
    (eT hk).trans ((a.subtypePerm (p := fun i : Fin n => i.val < k) h).trans (eT hk).symm)
  else 1

theorem resK_apply (a : Perm (Fin n)) (ha : a ∈ LL k n) (i : Fin k) :
    ((resK hk a) i).val = (a ⟨i.val, lt_of_lt_of_le i.2 hk⟩).val := by
  have ha' : ∀ i : Fin n, (a i).val < k ↔ i.val < k := ha
  unfold resK
  rw [dif_pos ha']
  rfl

theorem LL_mul (a b : Perm (Fin n)) (ha : a ∈ LL k n) (hb : b ∈ LL k n) : a * b ∈ LL k n := by
  intro i; simp only [Perm.mul_apply]; rw [ha, hb]

theorem resK_mul (a b : Perm (Fin n)) (ha : a ∈ LL k n) (hb : b ∈ LL k n) :
    resK hk (a * b) = resK hk a * resK hk b := by
  ext i
  rw [resK_apply hk _ (LL_mul a b ha hb), Perm.mul_apply, Perm.mul_apply, resK_apply hk _ ha]
  congr 2
  apply Fin.ext
  rw [resK_apply hk _ hb]

noncomputable def CC (ω : Perm (Fin k) → Perm (Fin k) → Perm (Fin k) → ZMod 12)
    (g1 g2 g3 : Perm (Fin n)) : ZMod 12 :=
  ∑ x : XX k n, ω (resK hk (φX hk (actX (g2 * g3) x) g1)) (resK hk (φX hk (actX g3 x) g2))
    (resK hk (φX hk x g3))

theorem CC_cocycle (ω : Perm (Fin k) → Perm (Fin k) → Perm (Fin k) → ZMod 12)
    (hω : OMA.S_mo_314626.IsThreeCocycle ω) :
    OMA.S_mo_314626.IsThreeCocycle (CC hk ω) := by
  have := tr_cocycle actX actX_mul actX_one (φX hk) (φX_mul hk) (LL k n) (φX_mem hk)
    (fun a b c => ω (resK hk a) (resK hk b) (resK hk c))
    (fun a b c d ha hb hc hd => by
      rw [resK_mul hk _ _ ha hb, resK_mul hk _ _ hb hc, resK_mul hk _ _ hc hd]
      exact hω _ _ _ _)
  exact this

theorem CC_tors (ω : Perm (Fin k) → Perm (Fin k) → Perm (Fin k) → ZMod 12) (m : ZMod 12)
    (hm : ∀ a b c, m * ω a b c = 0) (g1 g2 g3 : Perm (Fin n)) : m * CC hk ω g1 g2 g3 = 0 := by
  unfold CC
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero (fun x _ => hm _ _ _)

noncomputable def ιK : Perm (Fin k) →* Perm (Fin n) := Perm.extendDomainHom (eT hk)


theorem ιK_val (a : Perm (Fin k)) (j : Fin n) (h : j.val < k) :
    ((ιK hk a) j).val = (a ⟨j.val, h⟩).val := by
  show ((a.extendDomain (eT hk)) j).val = _
  rw [Perm.extendDomain_apply_subtype (b := j) (h := h)]
  rfl

theorem ιK_ge (a : Perm (Fin k)) (j : Fin n) (h : ¬ j.val < k) : (ιK hk a) j = j := by
  show (a.extendDomain (eT hk)) j = j
  exact Perm.extendDomain_apply_not_subtype _ _ h

theorem ιK_LL (a : Perm (Fin k)) : ιK hk a ∈ LL k n := by
  intro j
  by_cases h : j.val < k
  · rw [ιK_val hk a j h]; simp [h]
  · rw [ιK_ge hk a j h]

theorem resK_ιK (a : Perm (Fin k)) : resK hk (ιK hk a) = a := by
  ext i
  rw [resK_apply hk _ (ιK_LL hk a), ιK_val hk a _ i.2]

include hk in
theorem TT_card : (TT k n).card = k := by
  unfold TT
  rw [Fin.card_filter_val_lt]; omega

def TX : XX k n := ⟨TT k n, TT_card hk⟩

theorem actX_TX (a : Perm (Fin k)) : actX (ιK hk a) (TX hk) = TX hk := by
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [actX, TX, Finset.mem_map, TT, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨z, hz, rfl⟩ := hy
    exact (ιK_LL hk a z).2 hz
  · simp [actX, TX]

theorem actX_ne (a : Perm (Fin k)) (x : XX k n) (hx : x ≠ TX hk) : actX (ιK hk a) x ≠ TX hk := by
  intro h
  apply hx
  have := congrArg (actX (ιK hk a⁻¹)) h
  rw [← actX_mul, ← map_mul, inv_mul_cancel, map_one, actX_one, actX_TX] at this
  exact this

theorem σX_TX : σX hk (TX hk) = 1 := by
  simp [σX, TX]

theorem φX_TX (a : Perm (Fin k)) : φX hk (TX hk) (ιK hk a) = ιK hk a := by
  unfold φX; rw [actX_TX, σX_TX]; group

theorem max_ge (hk0 : 0 < k) (x : XX k n) (hx : x ≠ TX hk) (H) : k ≤ (x.1.max' H).val := by
  by_contra hc
  apply hx
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [TX, TT, Finset.mem_filter, Finset.mem_univ, true_and]
    have := Finset.le_max' x.1 y hy
    have h2 : y.val ≤ (x.1.max' H).val := this
    omega
  · rw [x.2]; exact (TT_card hk).le

theorem σX_last (hk0 : 0 < k) (x : XX k n) (hx : x ≠ TX hk) (H) :
    σX hk x ⟨k - 1, by omega⟩ = x.1.max' H := by
  have hx' : x.1 ≠ TT k n := fun h => hx (Subtype.ext h)
  unfold σX
  rw [if_neg hx', Equiv.extendSubtype_apply_of_mem _ (⟨k - 1, by omega⟩ : Fin n)
    (show ((⟨k - 1, by omega⟩ : Fin n)).val < k by simp; omega)]
  exact (Finset.coe_orderIsoOfFin_apply _ _ _).trans (Finset.orderEmbOfFin_last x.2 hk0)

theorem max_act (a : Perm (Fin k)) (hk0 : 0 < k) (x : XX k n) (hx : x ≠ TX hk) (H H') :
    (actX (ιK hk a) x).1.max' H' = x.1.max' H := by
  have hge := max_ge hk hk0 x hx H
  have hfix : ιK hk a (x.1.max' H) = x.1.max' H := ιK_ge hk a _ (by omega)
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [actX, Finset.mem_map] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    by_cases hzk : z.val < k
    · have := (ιK_LL hk a z).2 hzk
      show ((ιK hk a) z).val ≤ _
      omega
    · show (ιK hk a) z ≤ _
      rw [ιK_ge hk a z hzk]; exact Finset.le_max' _ _ hz
  · apply Finset.le_max'
    simp only [actX, Finset.mem_map]
    exact ⟨_, Finset.max'_mem _ _, hfix⟩

theorem φX_last (a : Perm (Fin k)) (hk0 : 0 < k) (x : XX k n) (hx : x ≠ TX hk) :
    φX hk x (ιK hk a) ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by
  have hne : x.1.Nonempty := by rw [← Finset.card_pos, x.2]; exact hk0
  have hne' : (actX (ιK hk a) x).1.Nonempty := by
    rw [← Finset.card_pos, (actX (ιK hk a) x).2]; exact hk0
  unfold φX
  rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq, σX_last hk hk0 x hx hne,
    σX_last hk hk0 _ (actX_ne hk a x hx) hne', max_act hk a hk0 x hx hne hne']
  exact ιK_ge hk a _ (by have := max_ge hk hk0 x hx hne; omega)

theorem resK_last (a : Perm (Fin k)) (hk0 : 0 < k) (x : XX k n) (hx : x ≠ TX hk) :
    resK hk (φX hk x (ιK hk a)) ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ := by
  apply Fin.ext
  rw [resK_apply hk _ (φX_mem hk _ _)]
  simp only
  rw [φX_last hk a hk0 x hx]

theorem CC_res (ω : Perm (Fin k) → Perm (Fin k) → Perm (Fin k) → ZMod 12) (hk0 : 0 < k)
    (hvan : ∀ a b c : Perm (Fin k), a ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ →
      b ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ → c ⟨k - 1, by omega⟩ = ⟨k - 1, by omega⟩ →
      ω a b c = 0)
    (a b c : Perm (Fin k)) : CC hk ω (ιK hk a) (ιK hk b) (ιK hk c) = ω a b c := by
  unfold CC
  rw [Finset.sum_eq_single (TX hk)]
  · rw [← map_mul, actX_TX, actX_TX, φX_TX, φX_TX, φX_TX, resK_ιK, resK_ιK, resK_ιK]
  · intro x _ hx
    rw [← map_mul]
    apply hvan
    · exact resK_last hk a hk0 _ (actX_ne hk _ x hx)
    · exact resK_last hk b hk0 _ (actX_ne hk _ x hx)
    · exact resK_last hk c hk0 _ hx
  · intro h; exact absurd (Finset.mem_univ _) h

end Gen


end OMA.MO314626

namespace OMA.MO314626
open Equiv Finset

theorem cob_eval {G : Type*} [Group G] (F : G → G → G → ZMod 12)
    (hF : OMA.S_mo_314626.IsThreeCoboundary F) (g : G) (m : ℕ) (hm : g ^ m = 1) :
    ∑ i ∈ range m, F g (g ^ i) g = 0 := by
  obtain ⟨f, hf⟩ := hF
  have h1 : ∀ i, F g (g ^ i) g = (f g (g ^ (i + 1)) - f g (g ^ i)) -
      (f (g ^ (i + 1)) g - f (g ^ i) g) := by
    intro i
    rw [hf, ← pow_succ', ← pow_succ]
    ring
  have t1 := Finset.sum_range_sub (fun i => f g (g ^ i)) m
  have t2 := Finset.sum_range_sub (fun i => f (g ^ i) g) m
  simp only [h1]
  rw [Finset.sum_sub_distrib, t1, t2]
  simp [hm]

theorem cD_pow : cD ^ 4 = 1 := by decide +kernel
theorem rot3_pow : finRotate 3 ^ 3 = 1 := by decide +kernel

theorem van4 : ∀ a b c : Equiv.Perm (Fin 4), a ⟨4 - 1, by omega⟩ = ⟨4 - 1, by omega⟩ →
      b ⟨4 - 1, by omega⟩ = ⟨4 - 1, by omega⟩ → c ⟨4 - 1, by omega⟩ = ⟨4 - 1, by omega⟩ →
      ω4 a b c = 0 := fun a b c ha hb hc => ω4_van a b c ha hb hc
theorem van3 : ∀ a b c : Equiv.Perm (Fin 3), a ⟨3 - 1, by omega⟩ = ⟨3 - 1, by omega⟩ →
      b ⟨3 - 1, by omega⟩ = ⟨3 - 1, by omega⟩ → c ⟨3 - 1, by omega⟩ = ⟨3 - 1, by omega⟩ →
      ω3 a b c = 0 := fun a b c ha hb hc => ω3_van a b c ha hb hc

theorem final_arith : ∀ α t s : ZMod 12, 3 * t = 0 → 4 * s = 0 → α * (3 + t) = 0 →
    α * (4 + s) = 0 → α = 0 := by decide +kernel

end OMA.MO314626

open OMA.MO314626 in
theorem OMA.solution : type_of% @OMA.S_mo_314626.main := by
  intro n hn
  have h4 : 4 ≤ n := hn
  have h3 : 3 ≤ n := by omega
  refine ⟨fun a b c => CC (k := 4) h4 ω4 a b c + CC (k := 3) h3 ω3 a b c,
    cocycle_add _ _ (CC_cocycle h4 ω4 ω4_cocycle) (CC_cocycle h3 ω3 ω3_cocycle), ?_⟩
  intro α hα hcob
  have e1 := cob_eval _ hcob (ιK h4 cD) 4 (by rw [← map_pow, cD_pow, map_one])
  have e2 := cob_eval _ hcob (ιK h3 (finRotate 3)) 3
    (by rw [← map_pow, rot3_pow, map_one])
  have key1 : ∀ i : ℕ, CC h4 ω4 (ιK h4 cD) (ιK h4 cD ^ i) (ιK h4 cD) = ω4 cD (cD ^ i) cD :=
    fun i => by rw [← map_pow]; exact CC_res h4 ω4 (by omega) van4 _ _ _
  have key2 : ∀ i : ℕ, CC h3 ω3 (ιK h3 (finRotate 3)) (ιK h3 (finRotate 3) ^ i)
      (ιK h3 (finRotate 3)) = ω3 (finRotate 3) (finRotate 3 ^ i) (finRotate 3) :=
    fun i => by rw [← map_pow]; exact CC_res h3 ω3 (by omega) van3 _ _ _
  have E1 : α * (3 + ∑ i ∈ Finset.range 4, CC h3 ω3 (ιK h4 cD) (ιK h4 cD ^ i) (ιK h4 cD)) = 0 := by
    rw [← ω4_eval, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans e1
    show _ = α * (_ + _)
    rw [key1]
  have E2 : α * (4 + ∑ i ∈ Finset.range 3, CC h4 ω4 (ιK h3 (finRotate 3)) (ιK h3 (finRotate 3) ^ i)
      (ιK h3 (finRotate 3))) = 0 := by
    rw [← ω3_eval, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans e2
    show _ = α * (_ + _)
    rw [key2, add_comm]
  refine hα (final_arith α _ _ ?_ ?_ E1 E2)
  · rw [Finset.mul_sum]
    exact Finset.sum_eq_zero (fun i _ => CC_tors h3 ω3 3 ω3_tors _ _ _)
  · rw [Finset.mul_sum]
    exact Finset.sum_eq_zero (fun i _ => CC_tors h4 ω4 4 ω4_tors _ _ _)
