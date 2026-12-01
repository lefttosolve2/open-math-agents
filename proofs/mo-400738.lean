import OMAStatements.S_mo_400738
import Mathlib

namespace OMA.W195b

open OMA.S_mo_400738

def B (m : ℕ) (u w : V m) : ZMod 2 := ∑ i, (u.1 i * w.2 i + u.2 i * w.1 i)

lemma z2a : ∀ a : ZMod 2, a + a = 0 := by decide
lemma z2m : ∀ a c : ZMod 2, a * c + c * a = 0 := by decide
lemma z2sq : ∀ a : ZMod 2, a * a = a := by decide
lemma z2c : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma vadd_self {m : ℕ} (y : V m) : y + y = 0 := by
  ext i <;> simp [z2a]

lemma B_add_left {m : ℕ} (x y z : V m) : B m (x + y) z = B m x z + B m y z := by
  simp only [B, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

lemma B_comm {m : ℕ} (x y : V m) : B m x y = B m y x := by
  simp only [B]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma B_add_right {m : ℕ} (x y z : V m) : B m z (x + y) = B m z x + B m z y := by
  rw [B_comm, B_add_left, B_comm x, B_comm y]

lemma B_smul_left {m : ℕ} (c : ZMod 2) (x z : V m) : B m (c • x) z = c * B m x z := by
  simp only [B, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

lemma B_smul_right {m : ℕ} (c : ZMod 2) (x z : V m) : B m z (c • x) = c * B m z x := by
  rw [B_comm, B_smul_left, B_comm]

lemma B_self {m : ℕ} (x : V m) : B m x x = 0 := by
  simp only [B]
  apply Finset.sum_eq_zero
  intro i _
  exact z2m _ _

lemma q_add {m : ℕ} (x y : V m) : q m (x + y) = q m x + q m y + B m x y := by
  simp only [q, B, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

lemma q_smul {m : ℕ} (c : ZMod 2) (x : V m) : q m (c • x) = c * q m x := by
  simp only [q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rw [show c * x.1 i * (c * x.2 i) = (c * c) * (x.1 i * x.2 i) by ring, z2sq]

lemma b_eq {m : ℕ} (u w : V m) : b m u w = B m u w := by
  simp only [b, q_add]
  ring

/-- Eichler-type map. -/
def Emap {m : ℕ} (s u : V m) : V m →ₗ[ZMod 2] V m where
  toFun x := x + B m x s • u + B m x u • s
  map_add' x y := by
    simp only [B_add_left, add_smul]
    abel
  map_smul' c x := by
    simp only [B_smul_left, smul_add, mul_smul, RingHom.id_apply]

lemma Emap_apply {m : ℕ} (s u x : V m) : Emap s u x = x + B m x s • u + B m x u • s := rfl

lemma Emap_invol {m : ℕ} (s u : V m) (hus : B m u s = 0) (huu : B m u u = 0)
    (hss : B m s s = 0) : Function.Involutive (Emap s u) := by
  intro x
  have h1 : B m (Emap s u x) s = B m x s := by
    simp [Emap_apply, B_add_left, B_smul_left, hus, hss]
  have h2 : B m (Emap s u x) u = B m x u := by
    rw [B_comm u s] at hus
    simp [Emap_apply, B_add_left, B_smul_left, huu, hus]
  rw [Emap_apply (x := Emap s u x), h1, h2, Emap_apply]
  rw [show x + B m x s • u + B m x u • s + B m x s • u + B m x u • s =
      x + (B m x s • u + B m x s • u) + (B m x u • s + B m x u • s) by abel]
  simp [vadd_self]

lemma Emap_iso {m : ℕ} (s u : V m) (hus : B m u s = 0) (hu : q m u = 0) (hs : q m s = 0)
    (x : V m) : q m (Emap s u x) = q m x := by
  rw [Emap_apply, q_add, q_add, q_smul, q_smul, hu, hs, B_add_left, B_smul_right,
    B_smul_right, B_smul_left, B_smul_right, hus]
  have := z2m (B m x s) (B m x u)
  linear_combination this

def Rmap {m : ℕ} (a : V m) : V m →ₗ[ZMod 2] V m where
  toFun x := x + B m x a • a
  map_add' x y := by
    simp only [B_add_left, add_smul]
    abel
  map_smul' c x := by
    simp only [B_smul_left, smul_add, mul_smul, RingHom.id_apply]

lemma Rmap_apply {m : ℕ} (a x : V m) : Rmap a x = x + B m x a • a := rfl

lemma Rmap_invol {m : ℕ} (a : V m) : Function.Involutive (Rmap a) := by
  intro x
  have h1 : B m (Rmap a x) a = B m x a := by
    simp [Rmap_apply, B_add_left, B_smul_left, B_self]
  rw [Rmap_apply (x := Rmap a x), h1, Rmap_apply, add_assoc, vadd_self, add_zero]

lemma Rmap_iso {m : ℕ} (a : V m) (ha : q m a = 1) (x : V m) : q m (Rmap a x) = q m x := by
  rw [Rmap_apply, q_add, q_smul, ha, B_smul_right, z2sq, mul_one, add_assoc, z2a, add_zero]

def Good {m : ℕ} (v : V m) (g : V m ≃ₗ[ZMod 2] V m) : Prop := (∀ x, q m (g x) = q m x) ∧ g v = v

lemma good_trans {m : ℕ} {v : V m} {g h : V m ≃ₗ[ZMod 2] V m} (hg : Good v g) (hh : Good v h) :
    Good v (g.trans h) := by
  refine ⟨fun x => ?_, ?_⟩
  · simp [hg.1, hh.1]
  · simp [hg.2, hh.2]

lemma step1 {m : ℕ} (v x x' : V m) (hx : q m x = 0) (hx' : q m x' = 0) (h1 : B m x x' = 1)
    (hv : B m v x = B m v x') : ∃ g, Good v g ∧ g x = x' := by
  let a := x + x'
  have ha : q m a = 1 := by simp [a, q_add, hx, hx', h1]
  have hva : B m v a = 0 := by simp [a, B_add_right, hv, z2a]
  refine ⟨LinearEquiv.ofInvolutive (Rmap a) (Rmap_invol a), ⟨fun y => Rmap_iso a ha y, ?_⟩, ?_⟩
  · simp [Rmap_apply, hva]
  · simp only [LinearEquiv.coe_ofInvolutive, Rmap_apply]
    have : B m x a = 1 := by simp [a, B_add_right, B_self, h1]
    rw [this, one_smul]
    simp only [a]
    rw [← add_assoc, vadd_self, zero_add]

lemma L1 {m : ℕ} (x : V m) (hx : x ≠ 0) : ∃ s, B m x s = 1 := by
  by_cases h : x.1 = 0
  · have h2 : x.2 ≠ 0 := by
      intro h2; apply hx; exact Prod.ext h h2
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h2
    refine ⟨(Pi.single k 1, 0), ?_⟩
    have hk1 : x.2 k = 1 := by
      rcases z2c (x.2 k) with h3 | h3
      · exact absurd h3 hk
      · exact h3
    simp [B, Pi.single_apply, hk1]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    refine ⟨(0, Pi.single k 1), ?_⟩
    have hk1 : x.1 k = 1 := by
      rcases z2c (x.1 k) with h3 | h3
      · exact absurd h3 hk
      · exact h3
    simp [B, Pi.single_apply, hk1]

lemma L2 {m : ℕ} (P W : V m) (hW : W ≠ 0) (hWP : W ≠ P) : ∃ s, B m P s = 0 ∧ B m W s = 1 := by
  obtain ⟨s1, hs1⟩ := L1 W hW
  rcases z2c (B m P s1) with h | h
  · exact ⟨s1, h, hs1⟩
  have hne : W + P ≠ 0 := by
    intro h0
    apply hWP
    have := congrArg (· + P) h0
    simpa [add_assoc, vadd_self] using this
  obtain ⟨s2, hs2⟩ := L1 (W + P) hne
  rw [B_add_left] at hs2
  rcases z2c (B m P s2) with h' | h'
  · refine ⟨s2, h', ?_⟩
    rw [h', add_zero] at hs2
    exact hs2
  · refine ⟨s1 + s2, by simp [B_add_right, h, h', z2a], ?_⟩
    rw [h'] at hs2
    have : B m W s2 = 0 := by
      rcases z2c (B m W s2) with h3 | h3
      · exact h3
      · rw [h3] at hs2; exact absurd hs2 (by decide)
    simp [B_add_right, hs1, this]

lemma L3 {m : ℕ} (P W W' : V m) (hW : W ≠ 0) (hWP : W ≠ P) (hW' : W' ≠ 0) (hWP' : W' ≠ P) :
    ∃ s, B m P s = 0 ∧ B m W s = 1 ∧ B m W' s = 1 := by
  obtain ⟨sa, ha1, ha2⟩ := L2 P W hW hWP
  obtain ⟨sb, hb1, hb2⟩ := L2 P W' hW' hWP'
  rcases z2c (B m W' sa) with h | h
  · rcases z2c (B m W sb) with h' | h'
    · exact ⟨sa + sb, by simp [B_add_right, ha1, hb1], by simp [B_add_right, ha2, h'],
        by simp [B_add_right, h, hb2]⟩
    · exact ⟨sb, hb1, h', hb2⟩
  · exact ⟨sa, ha1, ha2, h⟩

end OMA.W195b

open OMA.W195b in
theorem OMA.solution : type_of% @OMA.S_mo_400738.main := by
  intro m v w w' hv0 hqv hqw hw0 hwv hqw' hw0' hw'v
  constructor
  · rintro ⟨g, hg, hgv, hgw⟩
    have e1 : OMA.S_mo_400738.b m v w' =
        OMA.S_mo_400738.q m (g v + g w) - OMA.S_mo_400738.q m (g v) -
          OMA.S_mo_400738.q m (g w) := by
      rw [hgv, hgw]; rfl
    rw [e1, ← map_add, hg, hg, hg]
    rfl
  · intro hb
    rw [b_eq, b_eq] at hb
    rcases z2c (B m w w') with h | h
    · obtain ⟨s, hs1, hs2, hs3⟩ := L3 v w w' hw0 hwv hw0' hw'v
      rcases z2c (OMA.S_mo_400738.q m s) with hq | hq
      · have hus : B m (w + w') s = 0 := by rw [B_add_left, hs2, hs3]; decide
        have huu : B m (w + w') (w + w') = 0 := B_self _
        have hu : OMA.S_mo_400738.q m (w + w') = 0 := by rw [q_add, hqw, hqw', h]; decide
        refine ⟨LinearEquiv.ofInvolutive (Emap s (w + w')) (Emap_invol s _ hus huu (B_self s)),
          fun y => Emap_iso s _ hus hu hq y, ?_, ?_⟩
        · simp only [LinearEquiv.coe_ofInvolutive, Emap_apply, hs1, B_add_right, hb, z2a,
            zero_smul, add_zero]
        · simp only [LinearEquiv.coe_ofInvolutive, Emap_apply, hs2, B_add_right, B_self, h,
            add_zero, zero_smul, one_smul]
          rw [← add_assoc, vadd_self, zero_add]
      · let g1 := LinearEquiv.ofInvolutive (Rmap s) (Rmap_invol s)
        have hg1 : Good v g1 := ⟨fun y => Rmap_iso s hq y, by
          simp only [g1, LinearEquiv.coe_ofInvolutive, Rmap_apply, hs1, zero_smul, add_zero]⟩
        have hg1w : g1 w = w + s := by
          simp only [g1, LinearEquiv.coe_ofInvolutive, Rmap_apply, hs2, one_smul]
        have hqy : OMA.S_mo_400738.q m (w + s) = 0 := by rw [q_add, hqw, hq, hs2]; decide
        have hyw : B m (w + s) w' = 1 := by rw [B_add_left, h, B_comm, hs3]; decide
        have hvy : B m v (w + s) = B m v w' := by rw [B_add_right, hs1, add_zero, hb]
        obtain ⟨g2, hg2, hg2w⟩ := step1 v (w + s) w' hqy hqw' hyw hvy
        refine ⟨g1.trans g2, (good_trans hg1 hg2).1, (good_trans hg1 hg2).2, ?_⟩
        simp [hg1w, hg2w]
    · obtain ⟨g, hg, hgw⟩ := step1 v w w' hqw hqw' h hb
      exact ⟨g, hg.1, hg.2, hgw⟩
