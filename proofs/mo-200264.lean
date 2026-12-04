import OMAStatements.S_mo_200264
import Mathlib

namespace OMA.MO200264

open OMA.S_mo_200264

def Pz : Fin 11 → Fin 3 → ℤ := ![![0,0,9], ![0,0,-9], ![9,0,0], ![0,9,0], ![-9,-9,0], ![4,4,4],
  ![-4,0,4], ![0,-4,4], ![4,4,-4], ![-4,0,-4], ![0,-4,-4]]

noncomputable def P : Fin 11 → Fin 3 → ℝ := fun i k => (Pz i k : ℝ)

def Cz : Fin 11 → Fin 3 → ℤ := ![![0,0,1], ![0,0,-1], ![1,0,0], ![0,1,0], ![-1,0,0], ![1,1,1],
  ![-2,1,1], ![1,-2,1], ![1,1,-1], ![-2,1,-1], ![1,-2,-1]]

def ap : Fin 18 → Fin 11 := ![5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10]
def uu : Fin 18 → Fin 11 := ![0, 0, 2, 0, 0, 3, 0, 0, 2, 1, 1, 2, 1, 1, 3, 1, 1, 2]
def ww : Fin 18 → Fin 11 := ![2, 3, 3, 3, 4, 4, 2, 4, 4, 2, 3, 3, 3, 4, 4, 2, 4, 4]
def tw : Fin 18 → Fin 18 := ![6, 3, 11, 1, 7, 14, 0, 4, 17, 15, 12, 2, 10, 16, 5, 9, 13, 8]

def facet (f : Fin 18) : Finset (Fin 11) := {ap f, uu f, ww f}

def detZ (a b c s : Fin 11) : ℤ :=
  (Pz b 0 - Pz a 0) * ((Pz c 1 - Pz a 1) * (Pz s 2 - Pz a 2) - (Pz c 2 - Pz a 2) * (Pz s 1 - Pz a 1))
  - (Pz b 1 - Pz a 1) * ((Pz c 0 - Pz a 0) * (Pz s 2 - Pz a 2) - (Pz c 2 - Pz a 2) * (Pz s 0 - Pz a 0))
  + (Pz b 2 - Pz a 2) * ((Pz c 0 - Pz a 0) * (Pz s 1 - Pz a 1) - (Pz c 1 - Pz a 1) * (Pz s 0 - Pz a 0))

def dz (c x : Fin 3 → ℤ) : ℤ := c 0 * x 0 + c 1 * x 1 + c 2 * x 2

theorem DT : ∀ a b c : Fin 11, a ≠ b → a ≠ c → b ≠ c →
    ((∃ f : Fin 18, a ∈ facet f ∧ b ∈ facet f ∧ c ∈ facet f) ∧
      ∀ s, s ≠ a → s ≠ b → s ≠ c → detZ a b c s ≠ 0) ∨
    (∃ p q, 0 < detZ a b c p ∧ detZ a b c q < 0) := by decide

theorem FO : ∀ f : Fin 18, (∀ s, s ∉ facet f → detZ (ap f) (uu f) (ww f) s < 0) ∨
    (∀ s, s ∉ facet f → 0 < detZ (ap f) (uu f) (ww f) s) := by decide

theorem C1 : ∀ f : Fin 18, 5 ≤ (ap f).val ∧ (uu f).val < 5 ∧ (ww f).val < 5 := by decide

theorem C2 : ∀ f g : Fin 18, uu f ∈ facet g → ww f ∈ facet g → g = f ∨ g = tw f := by decide

theorem C3 : ∀ f : Fin 18, tw (tw f) = f := by decide

theorem C4 : ∀ v : Fin 11, ∃ f : Fin 18, v ∈ facet f := by decide

theorem C6 : ∀ f : Fin 18, (facet f).card = 3 := by decide

theorem C7 : ∀ f : Fin 18,
    (Finset.univ.filter (fun v : Fin 11 => 5 ≤ v.val ∧ v ∉ facet f)).card = 5 ∧
    (Finset.univ.filter (fun v : Fin 11 => v.val < 5 ∧ v ∉ facet f)).card = 3 := by decide

theorem CV : ∀ i j : Fin 11, j ≠ i → dz (Cz i) (Pz j) < dz (Cz i) (Pz i) := by decide

theorem CI : ∀ i j : Fin 11, (∀ k, Pz i k = Pz j k) → i = j := by decide

theorem detZ_self (a b c : Fin 11) : detZ a b c a = 0 ∧ detZ a b c b = 0 ∧ detZ a b c c = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold detZ; ring)

theorem sum3 (c x : Fin 3 → ℝ) : ∑ k, c k * x k = c 0 * x 0 + c 1 * x 1 + c 2 * x 2 :=
  Fin.sum_univ_three _

theorem castsum (c : Fin 3 → ℤ) (i : Fin 11) :
    ∑ k, (c k : ℝ) * P i k = ((dz c (Pz i) : ℤ) : ℝ) := by
  rw [sum3]; simp only [P, dz]; push_cast; ring

/-- real determinant, as cast of `detZ` -/
theorem detZ_cast (a b c s : Fin 11) : ((detZ a b c s : ℤ) : ℝ) =
    (P b 0 - P a 0) * ((P c 1 - P a 1) * (P s 2 - P a 2) - (P c 2 - P a 2) * (P s 1 - P a 1))
    - (P b 1 - P a 1) * ((P c 0 - P a 0) * (P s 2 - P a 2) - (P c 2 - P a 2) * (P s 0 - P a 0))
    + (P b 2 - P a 2) * ((P c 0 - P a 0) * (P s 1 - P a 1) - (P c 1 - P a 1) * (P s 0 - P a 0)) := by
  simp only [detZ, P]; push_cast; ring

/-- if `c` is orthogonal to three vectors with nonzero determinant then `c = 0` -/
theorem L_zero (c0 c1 c2 u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ)
    (hu : c0 * u0 + c1 * u1 + c2 * u2 = 0) (hv : c0 * v0 + c1 * v1 + c2 * v2 = 0)
    (hw : c0 * w0 + c1 * w1 + c2 * w2 = 0)
    (hd : u0 * (v1 * w2 - v2 * w1) - u1 * (v0 * w2 - v2 * w0) + u2 * (v0 * w1 - v1 * w0) ≠ 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  set d := u0 * (v1 * w2 - v2 * w1) - u1 * (v0 * w2 - v2 * w0) + u2 * (v0 * w1 - v1 * w0) with hdd
  have e0 : c0 * d = 0 := by
    rw [hdd]; linear_combination (v1 * w2 - v2 * w1) * hu + (w1 * u2 - w2 * u1) * hv + (u1 * v2 - u2 * v1) * hw
  have e1 : c1 * d = 0 := by
    rw [hdd]; linear_combination (v2 * w0 - v0 * w2) * hu + (w2 * u0 - w0 * u2) * hv + (u2 * v0 - u0 * v2) * hw
  have e2 : c2 * d = 0 := by
    rw [hdd]; linear_combination (v0 * w1 - v1 * w0) * hu + (w0 * u1 - w1 * u0) * hv + (u0 * v1 - u1 * v0) * hw
  exact ⟨(mul_eq_zero.1 e0).resolve_right hd, (mul_eq_zero.1 e1).resolve_right hd,
    (mul_eq_zero.1 e2).resolve_right hd⟩

/-- the face is everything once the normal vanishes -/
theorem face_univ_of_zero {F : Finset (Fin 11)} (c : Fin 3 → ℝ) (b : ℝ)
    (hiff : ∀ i, (∑ k, c k * P i k = b ↔ i ∈ F)) (a : Fin 11) (ha : a ∈ F)
    (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 0) : F = Finset.univ := by
  have hb : b = 0 := by
    have := (hiff a).2 ha; rw [sum3, h0, h1, h2] at this; linarith
  ext i; simp only [Finset.mem_univ, iff_true]
  exact (hiff i).1 (by rw [sum3, h0, h1, h2, hb]; ring)

theorem face_triple_left {F : Finset (Fin 11)} (hF : IsFace P F) (a b c : Fin 11)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hdet : ∀ s, s ≠ a → s ≠ b → s ≠ c → detZ a b c s ≠ 0) :
    F = Finset.univ ∨ F = {a, b, c} := by
  obtain ⟨cv, bv, hle, hiff⟩ := hF
  by_cases hex : ∃ s ∈ F, s ≠ a ∧ s ≠ b ∧ s ≠ c
  · obtain ⟨s, hs, hsa, hsb, hsc⟩ := hex
    left
    have ea := (hiff a).2 ha; have eb := (hiff b).2 hb; have ec := (hiff c).2 hc
    have es := (hiff s).2 hs
    rw [sum3] at ea eb ec es
    have hd := hdet s hsa hsb hsc
    have hd' : ((detZ a b c s : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hd
    rw [detZ_cast] at hd'
    obtain ⟨h0, h1, h2⟩ := L_zero (cv 0) (cv 1) (cv 2) (P b 0 - P a 0) (P b 1 - P a 1) (P b 2 - P a 2)
      (P c 0 - P a 0) (P c 1 - P a 1) (P c 2 - P a 2) (P s 0 - P a 0) (P s 1 - P a 1) (P s 2 - P a 2)
      (by linarith) (by linarith) (by linarith) hd'
    exact face_univ_of_zero cv bv hiff a ha h0 h1 h2
  · right
    push Not at hex
    apply Finset.Subset.antisymm
    · intro s hs
      by_cases hsa : s = a
      · simp [hsa]
      by_cases hsb : s = b
      · simp [hsb]
      have := hex s hs hsa hsb
      simp [this]
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> assumption

theorem face_triple_right {F : Finset (Fin 11)} (hF : IsFace P F) (a b c : Fin 11)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (p q : Fin 11)
    (hp : 0 < detZ a b c p) (hq : detZ a b c q < 0) : F = Finset.univ := by
  obtain ⟨cv, bv, hle, hiff⟩ := hF
  have ea := (hiff a).2 ha; have eb := (hiff b).2 hb; have ec := (hiff c).2 hc
  have lp := hle p; have lq := hle q
  rw [sum3] at ea eb ec lp lq
  have hp' : (0 : ℝ) < ((detZ a b c p : ℤ) : ℝ) := by exact_mod_cast hp
  have hq' : ((detZ a b c q : ℤ) : ℝ) < 0 := by exact_mod_cast hq
  rw [detZ_cast] at hp' hq'
  set u0 := P b 0 - P a 0; set u1 := P b 1 - P a 1; set u2 := P b 2 - P a 2
  set v0 := P c 0 - P a 0; set v1 := P c 1 - P a 1; set v2 := P c 2 - P a 2
  set Dp := u0 * (v1 * (P p 2 - P a 2) - v2 * (P p 1 - P a 1)) - u1 * (v0 * (P p 2 - P a 2) - v2 * (P p 0 - P a 0))
    + u2 * (v0 * (P p 1 - P a 1) - v1 * (P p 0 - P a 0)) with hDp
  set Dq := u0 * (v1 * (P q 2 - P a 2) - v2 * (P q 1 - P a 1)) - u1 * (v0 * (P q 2 - P a 2) - v2 * (P q 0 - P a 0))
    + u2 * (v0 * (P q 1 - P a 1) - v1 * (P q 0 - P a 0)) with hDq
  have hu : cv 0 * u0 + cv 1 * u1 + cv 2 * u2 = 0 := by simp only [u0, u1, u2]; linarith
  have hv : cv 0 * v0 + cv 1 * v1 + cv 2 * v2 = 0 := by simp only [v0, v1, v2]; linarith
  set α := cv 0 * (P p 0 - P a 0) + cv 1 * (P p 1 - P a 1) + cv 2 * (P p 2 - P a 2) with hα
  set β := cv 0 * (P q 0 - P a 0) + cv 1 * (P q 1 - P a 1) + cv 2 * (P q 2 - P a 2) with hβ
  have hαle : α ≤ 0 := by rw [hα]; linarith
  have hβle : β ≤ 0 := by rw [hβ]; linarith
  have key : α * Dq = β * Dp := by
    rw [hα, hβ, hDp, hDq]
    linear_combination
      ((u0 * ((P p 1 - P a 1) * (P q 2 - P a 2) - (P p 2 - P a 2) * (P q 1 - P a 1))
        - u1 * ((P p 0 - P a 0) * (P q 2 - P a 2) - (P p 2 - P a 2) * (P q 0 - P a 0))
        + u2 * ((P p 0 - P a 0) * (P q 1 - P a 1) - (P p 1 - P a 1) * (P q 0 - P a 0)))) * hv
      - ((v0 * ((P p 1 - P a 1) * (P q 2 - P a 2) - (P p 2 - P a 2) * (P q 1 - P a 1))
        - v1 * ((P p 0 - P a 0) * (P q 2 - P a 2) - (P p 2 - P a 2) * (P q 0 - P a 0))
        + v2 * ((P p 0 - P a 0) * (P q 1 - P a 1) - (P p 1 - P a 1) * (P q 0 - P a 0)))) * hu
  have hα0 : α = 0 := by
    have h1 : 0 ≤ α * Dq := mul_nonneg_of_nonpos_of_nonpos hαle hq'.le
    have h2 : β * Dp ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβle hp'.le
    have h3 : α * Dq = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right hq'.ne
  obtain ⟨h0, h1, h2⟩ := L_zero (cv 0) (cv 1) (cv 2) u0 u1 u2 v0 v1 v2
    (P p 0 - P a 0) (P p 1 - P a 1) (P p 2 - P a 2) hu hv (by rw [← hα0]) hp'.ne'
  exact face_univ_of_zero cv bv hiff a ha h0 h1 h2

theorem face_class {F : Finset (Fin 11)} (hF : IsFace P F) (hne : F ≠ Finset.univ)
    (a b c : Fin 11) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) : ∃ f, F = facet f := by
  rcases DT a b c hab hac hbc with ⟨⟨f, hfa, hfb, hfc⟩, hdet⟩ | ⟨p, q, hp, hq⟩
  · rcases face_triple_left hF a b c ha hb hc hdet with h | h
    · exact absurd h hne
    · refine ⟨f, ?_⟩
      rw [h]
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [C6 f, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
  · exact absurd (face_triple_right hF a b c ha hb hc p q hp hq) hne

theorem face_of_det (a b c : Fin 11) (σ : ℝ)
    (hσ : ∀ x, x ∉ ({a, b, c} : Finset (Fin 11)) → σ * ((detZ a b c x : ℤ) : ℝ) < 0) :
    IsFace P {a, b, c} := by
  set u0 := P b 0 - P a 0; set u1 := P b 1 - P a 1; set u2 := P b 2 - P a 2
  set v0 := P c 0 - P a 0; set v1 := P c 1 - P a 1; set v2 := P c 2 - P a 2
  let cv : Fin 3 → ℝ := ![σ * (u1 * v2 - u2 * v1), σ * (u2 * v0 - u0 * v2), σ * (u0 * v1 - u1 * v0)]
  have key : ∀ x, ∑ k, cv k * P x k - ∑ k, cv k * P a k = σ * ((detZ a b c x : ℤ) : ℝ) := by
    intro x
    rw [detZ_cast, sum3, sum3]
    simp only [cv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, u0, u1, u2, v0, v1, v2]
    ring
  refine ⟨cv, ∑ k, cv k * P a k, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ ({a, b, c} : Finset (Fin 11))
    · have : detZ a b c x = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (detZ_self _ _ _).1
        · exact (detZ_self _ _ _).2.1
        · exact (detZ_self _ _ _).2.2
      have := key x; rw [show ((detZ a b c x : ℤ) : ℝ) = 0 by exact_mod_cast ‹detZ a b c x = 0›] at this
      linarith
    · have := key x; have := hσ x hx; linarith
  · constructor
    · intro h
      by_contra hx
      have := key x; have := hσ x hx; linarith
    · intro hx
      have : detZ a b c x = 0 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (detZ_self _ _ _).1
        · exact (detZ_self _ _ _).2.1
        · exact (detZ_self _ _ _).2.2
      have := key x; rw [show ((detZ a b c x : ℤ) : ℝ) = 0 by exact_mod_cast ‹detZ a b c x = 0›] at this
      linarith

theorem facet_face (f : Fin 18) : IsFace P (facet f) := by
  rcases FO f with h | h
  · exact face_of_det _ _ _ 1 (fun x hx => by
      have := h x hx; have : ((detZ (ap f) (uu f) (ww f) x : ℤ) : ℝ) < 0 := by exact_mod_cast this
      linarith)
  · exact face_of_det _ _ _ (-1) (fun x hx => by
      have := h x hx; have : (0 : ℝ) < ((detZ (ap f) (uu f) (ww f) x : ℤ) : ℝ) := by exact_mod_cast this
      linarith)

theorem facet_iff (F : Finset (Fin 11)) : IsFacet P F ↔ ∃ f, F = facet f := by
  constructor
  · rintro ⟨hF, hc⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hne : ({a, b, c} : Finset (Fin 11)) ≠ Finset.univ := by
      intro h; have := congrArg Finset.card h; rw [hc] at this; simp at this
    exact face_class hF hne a b c hab hac hbc (by simp) (by simp) (by simp)
  · rintro ⟨f, rfl⟩
    exact ⟨facet_face f, C6 f⟩

theorem vertex_face (i : Fin 11) : IsFace P {i} := by
  refine ⟨fun k => (Cz i k : ℝ), ∑ k, (Cz i k : ℝ) * P i k, fun j => ?_, fun j => ?_⟩
  · rw [castsum, castsum]
    by_cases hj : j = i
    · rw [hj]
    · have := CV i j hj
      exact_mod_cast this.le
  · rw [castsum, castsum, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hj
      have := CV i j hj
      have h' : dz (Cz i) (Pz j) = dz (Cz i) (Pz i) := by exact_mod_cast h
      omega
    · rintro rfl; rfl

theorem simplicial : IsSimplicial3Polytope P := by
  refine ⟨?_, vertex_face, ?_, ?_⟩
  · intro i j h
    apply CI
    intro k
    have h2 : (Pz i k : ℝ) = Pz j k := congrFun h k
    exact_mod_cast h2
  · intro c b h
    have e0 := h 0; have e1 := h 1; have e2 := h 2; have e3 := h 3
    simp only [sum3, P, Pz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at e0 e1 e2 e3
    push_cast at e0 e1 e2 e3
    funext k
    fin_cases k <;> simp <;> linarith
  · intro F hF hne
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hTF, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ F.card by omega)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hT
    obtain ⟨f, hf⟩ := face_class hF hne a b c hab hac hbc (hTF (by simp)) (hTF (by simp))
      (hTF (by simp))
    rw [hf, C6] at hlt
    omega

theorem mem_facet_apex {f : Fin 18} {v : Fin 11} (hv : v ∈ facet f) (h5 : 5 ≤ v.val) :
    v = ap f := by
  obtain ⟨_, hu, hw⟩ := C1 f
  simp only [facet, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h
  · exact h
  · rw [h] at h5; omega
  · rw [h] at h5; omega

theorem uu_mem_erase (f : Fin 18) : uu f ∈ (facet f).erase (ap f) := by
  obtain ⟨h1, hu, _⟩ := C1 f
  refine Finset.mem_erase.2 ⟨fun h => ?_, by simp [facet]⟩
  rw [h] at hu; omega

theorem ww_mem_erase (f : Fin 18) : ww f ∈ (facet f).erase (ap f) := by
  obtain ⟨h1, _, hw⟩ := C1 f
  refine Finset.mem_erase.2 ⟨fun h => ?_, by simp [facet]⟩
  rw [h] at hw; omega

theorem comb {N : ℕ} (s : Fin N → Finset (Fin 11)) (fj : Fin N → Fin 18)
    (hfj : ∀ j, s j = facet (fj j)) (hinj : Function.Injective s)
    (hsurj : ∀ f, ∃ j, s j = facet f)
    (hsh : ∀ i j : Fin N, i < j →
      ∃ k, k < j ∧ ∃ v ∈ s j, s i ∩ s j ⊆ (s j).erase v ∧ (s j).erase v ⊆ s k)
    (hmono : Monotone (fun j => (restriction s j).card)) : False := by
  classical
  have happ : ∀ v, ∃ j, v ∈ s j := by
    intro v; obtain ⟨f, hf⟩ := C4 v; obtain ⟨j, hj⟩ := hsurj f; exact ⟨j, hj ▸ hf⟩
  have hN : 0 < N := by
    obtain ⟨j, _⟩ := happ 0; exact lt_of_le_of_lt (Nat.zero_le _) j.isLt
  set j0 : Fin N := ⟨0, hN⟩ with hj0
  have hj0le : ∀ j : Fin N, j0 ≤ j := fun j => Fin.mk_le_of_le_val (Nat.zero_le _)
  have hfirst : ∀ v, ∃ j, v ∈ s j ∧ ∀ i, i < j → v ∉ s i := by
    intro v
    obtain ⟨j1, hj1⟩ := happ v
    obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter (fun j => v ∈ s j)).exists_min_image id
      ⟨j1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj1⟩⟩
    refine ⟨j, (Finset.mem_filter.1 hj).2, fun i hi hv => ?_⟩
    have := hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    exact absurd this (not_le.2 hi)
  choose fst hfst1 hfst2 using hfirst
  have fst_unique : ∀ v k, v ∈ s k → (∀ i, i < k → v ∉ s i) → fst v = k := by
    intro v k hk hmin
    rcases lt_trichotomy (fst v) k with h | h | h
    · exact absurd (hfst1 v) (hmin _ h)
    · exact h
    · exact absurd hk (hfst2 v k h)
  have hR_first : ∀ v, restriction s (fst v) ⊆ {v} := by
    intro v x hx
    simp only [restriction, Finset.mem_filter] at hx
    obtain ⟨_, i, hi, hsub⟩ := hx
    by_contra hne
    rw [Finset.mem_singleton] at hne
    exact hfst2 v i hi (hsub (Finset.mem_erase.2 ⟨Ne.symm hne, hfst1 v⟩))
  have hR_pos : ∀ j : Fin N, j0 < j → (restriction s j).Nonempty := by
    intro j hj
    obtain ⟨k, hk, v, hv, -, hsub⟩ := hsh j0 j hj
    exact ⟨v, Finset.mem_filter.2 ⟨hv, k, hk, hsub⟩⟩
  have hR_new : ∀ k x, restriction s k = {x} → ∀ i, i < k → x ∉ s i := by
    intro k x hRk i hi hxi
    obtain ⟨k', hk', w, hw, hsub1, hsub2⟩ := hsh i k hi
    have hwR : w ∈ restriction s k := Finset.mem_filter.2 ⟨hw, k', hk', hsub2⟩
    rw [hRk, Finset.mem_singleton] at hwR
    have hxk : x ∈ s k := by
      have : x ∈ restriction s k := by rw [hRk]; exact Finset.mem_singleton_self x
      exact (Finset.mem_filter.1 this).1
    have := hsub1 (Finset.mem_inter.2 ⟨hxi, hxk⟩)
    rw [hwR] at this
    exact (Finset.mem_erase.1 this).1 rfl
  -- the predecessor of an apex
  have hK : ∀ a : Fin 11, ∃ k : Fin N, (5 ≤ a.val → a ∉ s j0 →
      k < fst a ∧ (s (fst a)).erase a ⊆ s k) := by
    intro a
    by_cases h : 5 ≤ a.val ∧ a ∉ s j0
    · have hlt : j0 < fst a := by
        rcases (hj0le (fst a)).lt_or_eq with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hfst1 a) h.2
      obtain ⟨x, hx⟩ := hR_pos (fst a) hlt
      have hR : restriction s (fst a) = {a} :=
        (Finset.Nonempty.subset_singleton_iff ⟨x, hx⟩).1 (hR_first a)
      have ha : a ∈ restriction s (fst a) := by rw [hR]; exact Finset.mem_singleton_self a
      obtain ⟨_, k, hk, hsub⟩ := Finset.mem_filter.1 ha
      exact ⟨k, fun _ _ => ⟨hk, hsub⟩⟩
    · exact ⟨j0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose K hKspec using hK
  -- structure: s (K a) is the twin of s (fst a)
  have hKtw : ∀ a : Fin 11, 5 ≤ a.val → a ∉ s j0 →
      a = ap (fj (fst a)) ∧ fj (K a) = tw (fj (fst a)) := by
    intro a h5 h0
    obtain ⟨hlt, hsub⟩ := hKspec a h5 h0
    have hapex : a = ap (fj (fst a)) := mem_facet_apex (hfj (fst a) ▸ hfst1 a) h5
    refine ⟨hapex, ?_⟩
    have hu : uu (fj (fst a)) ∈ facet (fj (K a)) := by
      have h := uu_mem_erase (fj (fst a)); rw [← hapex, ← hfj (fst a)] at h
      rw [← hfj (K a)]; exact hsub h
    have hw : ww (fj (fst a)) ∈ facet (fj (K a)) := by
      have h := ww_mem_erase (fj (fst a)); rw [← hapex, ← hfj (fst a)] at h
      rw [← hfj (K a)]; exact hsub h
    rcases C2 _ _ hu hw with h | h
    · exfalso
      have : s (K a) = s (fst a) := by rw [hfj, hfj, h]
      exact absurd (hinj this) (ne_of_lt hlt)
    · exact h
  set A0 := Finset.univ.filter (fun a : Fin 11 => 5 ≤ a.val ∧ a ∉ s j0) with hA0
  set O0 := Finset.univ.filter (fun v : Fin 11 => v.val < 5 ∧ v ∉ s j0) with hO0
  set tgt := insert j0 (O0.image fst) with htgt
  have hmaps : ∀ a ∈ A0, K a ∈ tgt := by
    intro a ha
    obtain ⟨_, h5, h0⟩ := Finset.mem_filter.1 ha
    obtain ⟨hlt, hsub⟩ := hKspec a h5 h0
    obtain ⟨hapex, htw⟩ := hKtw a h5 h0
    rcases (hj0le (K a)).lt_or_eq with hpos | hzero
    · apply Finset.mem_insert_of_mem
      -- restriction of K a is a singleton
      have hne := hR_pos (K a) hpos
      have hle1 : (restriction s (K a)).card ≤ 1 := by
        have h1 := hmono hlt.le
        have h2 : (restriction s (fst a)).card ≤ 1 := by
          have := Finset.card_le_card (hR_first a); simpa using this
        exact le_trans h1 h2
      have hc1 : (restriction s (K a)).card = 1 := by
        have := hne.card_pos; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hc1
      have hxnew := hR_new (K a) x hx
      have hxR : x ∈ restriction s (K a) := by rw [hx]; exact Finset.mem_singleton_self x
      obtain ⟨hxk, k2, hk2, hsub2⟩ := Finset.mem_filter.1 hxR
      have hx5 : x.val < 5 := by
        by_contra hx5
        push Not at hx5
        have hxap : x = ap (fj (K a)) := mem_facet_apex (hfj (K a) ▸ hxk) hx5
        have hu : uu (fj (K a)) ∈ facet (fj k2) := by
          have h := uu_mem_erase (fj (K a)); rw [← hxap, ← hfj (K a)] at h
          rw [← hfj k2]; exact hsub2 h
        have hw : ww (fj (K a)) ∈ facet (fj k2) := by
          have h := ww_mem_erase (fj (K a)); rw [← hxap, ← hfj (K a)] at h
          rw [← hfj k2]; exact hsub2 h
        rcases C2 _ _ hu hw with h | h
        · have : s k2 = s (K a) := by rw [hfj, hfj, h]
          exact absurd (hinj this) (ne_of_lt hk2)
        · rw [htw, C3] at h
          have : s k2 = s (fst a) := by rw [hfj, hfj, h]
          have := hinj this
          rw [this] at hk2
          exact absurd (lt_trans hk2 hlt) (lt_irrefl _)
      have hx0 : x ∉ s j0 := hxnew j0 hpos
      have hfx : fst x = K a := fst_unique x (K a) hxk hxnew
      exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx5, hx0⟩, hfx⟩
    · rw [← hzero]; exact Finset.mem_insert_self _ _
  have hinjK : Set.InjOn K A0 := by
    intro a ha a' ha' heq
    obtain ⟨_, h5, h0⟩ := Finset.mem_filter.1 ha
    obtain ⟨_, h5', h0'⟩ := Finset.mem_filter.1 ha'
    obtain ⟨hapex, htw⟩ := hKtw a h5 h0
    obtain ⟨hapex', htw'⟩ := hKtw a' h5' h0'
    rw [heq, htw'] at htw
    have : fj (fst a') = fj (fst a) := by
      have := congrArg tw htw; rwa [C3, C3] at this
    rw [hapex, hapex', this]
  have hcard := Finset.card_le_card_of_injOn K hmaps hinjK
  have hA0c : A0.card = 5 := by
    rw [hA0, hfj j0]; exact (C7 _).1
  have hO0c : O0.card = 3 := by
    rw [hO0, hfj j0]; exact (C7 _).2
  have htc : tgt.card ≤ 4 := by
    calc tgt.card ≤ (O0.image fst).card + 1 := Finset.card_insert_le _ _
      _ ≤ O0.card + 1 := by have := Finset.card_image_le (s := O0) (f := fst); omega
      _ = 4 := by rw [hO0c]
  omega

end OMA.MO200264

theorem OMA.solution : type_of% @OMA.S_mo_200264.main := by
  refine ⟨11, OMA.MO200264.P, OMA.MO200264.simplicial, ?_⟩
  intro N s ⟨hinj, hfac, hall, hsh⟩ hmono
  have hfj : ∀ j, ∃ f, s j = OMA.MO200264.facet f :=
    fun j => (OMA.MO200264.facet_iff (s j)).1 (hfac j)
  choose fj hfj using hfj
  exact OMA.MO200264.comb s fj hfj hinj
    (fun f => hall _ ((OMA.MO200264.facet_iff _).2 ⟨f, rfl⟩)) hsh hmono
