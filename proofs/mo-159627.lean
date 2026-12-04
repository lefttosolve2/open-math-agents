import OMAStatements.S_mo_159627
import Mathlib

namespace OMA.X_mo_159627
open SimpleGraph OMA.S_mo_159627

lemma inv_of_step {α β : Type*} (f : Equiv.Perm α) (P : α → β) (h : ∀ x, P (f x) = P x) :
    ∀ (n : ℤ) (x : α), P ((f ^ n) x) = P x := by
  have hinv : ∀ x, P (f⁻¹ x) = P x := by
    intro x
    have := h (f⁻¹ x)
    simp at this
    exact this.symm
  intro n
  induction n using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    exact h x
  | pred n ih =>
    intro x
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv]

lemma sameCycle_of_iter {α : Type*} (f : Equiv.Perm α) (x y : α) (k : ℕ)
    (h : (⇑f)^[k] x = y) : f.SameCycle x y :=
  ⟨k, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact h⟩

/-- counting the cycles of a permutation through an invariant labelling -/
lemma card_quot_eq {α : Type*} (f : Equiv.Perm α) (m : ℕ) (c : α → Fin m)
    (hinv : ∀ x, c (f x) = c x)
    (hsame : ∀ x y, c x = c y → ∃ k : ℕ, (⇑f)^[k] x = y)
    (hsurj : ∀ i, ∃ x, c x = i) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) = m := by
  have key : ∀ x y, f.SameCycle x y ↔ c x = c y := by
    intro x y
    constructor
    · rintro ⟨n, hn⟩
      rw [← hn]
      exact (inv_of_step f c hinv n x).symm
    · intro hxy
      obtain ⟨k, hk⟩ := hsame x y hxy
      exact sameCycle_of_iter f x y k hk
  let g : Quotient (Equiv.Perm.SameCycle.setoid f) → Fin m :=
    Quotient.lift c (fun a b hab => (key a b).1 hab)
  have hg : Function.Bijective g := by
    constructor
    · intro p q hpq
      induction p using Quotient.inductionOn
      induction q using Quotient.inductionOn
      exact Quotient.sound ((key _ _).2 hpq)
    · intro i
      obtain ⟨x, hx⟩ := hsurj i
      exact ⟨Quotient.mk _ x, hx⟩
  rw [Nat.card_eq_of_bijective g hg, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- a lower bound on cycle lengths bounds the number of cycles -/
lemma card_quot_le {α : Type*} [Fintype α] (f : Equiv.Perm α) (k : ℕ)
    (h : ∀ x : α, ∀ i : ℕ, 0 < i → i < k → (f ^ i) x ≠ x) :
    k * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) ≤ Fintype.card α := by
  classical
  let q : α → Quotient (Equiv.Perm.SameCycle.setoid f) := Quotient.mk _
  have hcard : Fintype.card α =
      ∑ c : Quotient (Equiv.Perm.SameCycle.setoid f),
        (Finset.univ.filter (fun x => q x = c)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (q x))
  rw [Nat.card_eq_fintype_card, hcard, mul_comm, ← smul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro c _
  induction c using Quotient.inductionOn with
  | h x =>
  have hinj : Set.InjOn (fun i : ℕ => (f ^ i) x) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · apply h ((f ^ i) x) (j - i) (by omega) (by omega)
      simp only at hij
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
      exact hij.symm
    · apply h ((f ^ j) x) (i - j) (by omega) (by omega)
      simp only at hij
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
      exact hij
  calc k = ((Finset.range k).image (fun i : ℕ => (f ^ i) x)).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ _ := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_image, Finset.mem_range] at hy
        obtain ⟨i, _, rfl⟩ := hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q]
        apply Quotient.sound
        exact ⟨-(i : ℤ), by simp⟩

end OMA.X_mo_159627
namespace OMA.X_mo_159627
open SimpleGraph OMA.S_mo_159627

section rot
variable {V : Type*} (G : SimpleGraph V) (rot rinv : V → V → V)
  (h1 : ∀ u v, G.Adj u v → G.Adj u (rot u v))
  (h2 : ∀ u v, G.Adj u v → G.Adj u (rinv u v))
  (h3 : ∀ u v, G.Adj u v → rinv u (rot u v) = v)
  (h4 : ∀ u v, G.Adj u v → rot u (rinv u v) = v)

def rotPerm : Equiv.Perm G.Dart where
  toFun d := ⟨(d.fst, rot d.fst d.snd), h1 _ _ d.adj⟩
  invFun d := ⟨(d.fst, rinv d.fst d.snd), h2 _ _ d.adj⟩
  left_inv d := by
    apply Dart.ext
    simp only
    rw [h3 _ _ d.adj]
  right_inv d := by
    apply Dart.ext
    simp only
    rw [h4 _ _ d.adj]

lemma rotPerm_apply (d : G.Dart) :
    (rotPerm G rot rinv h1 h2 h3 h4 d).toProd = (d.fst, rot d.fst d.snd) := rfl

lemma rotPerm_iter (k : ℕ) (d : G.Dart) :
    ((⇑(rotPerm G rot rinv h1 h2 h3 h4))^[k] d).toProd = (d.fst, (rot d.fst)^[k] d.snd) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rotPerm_apply]
    have hf := congrArg Prod.fst ih
    have hs := congrArg Prod.snd ih
    simp only at hf hs
    rw [hf, hs]

lemma rotPerm_isRotation (B : ℕ)
    (hreach : ∀ u v w, G.Adj u v → G.Adj u w → ∃ k, k < B ∧ (rot u)^[k] v = w) :
    IsRotation G (rotPerm G rot rinv h1 h2 h3 h4) := by
  intro d d'
  constructor
  · rintro ⟨n, hn⟩
    rw [← hn]
    exact (inv_of_step _ (fun e : G.Dart => e.fst) (fun e => rfl) n d).symm
  · intro h
    obtain ⟨k, _, hk⟩ := hreach d.fst d.snd d'.snd d.adj (h ▸ d'.adj)
    apply sameCycle_of_iter _ d d' k
    apply Dart.ext
    rw [rotPerm_iter, hk, h]

lemma facePerm_toProd (σ : Equiv.Perm G.Dart) (d : G.Dart) :
    facePerm G σ d = σ d.symm := rfl

lemma rot_face_iter (k : ℕ) (d : G.Dart) :
    ((⇑(facePerm G (rotPerm G rot rinv h1 h2 h3 h4)))^[k] d).toProd =
      (fun p : V × V => (p.2, rot p.2 p.1))^[k] d.toProd := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', facePerm_toProd,
      rotPerm_apply, ← ih]
    rfl

lemma rot_numFaces_quot (m B : ℕ) (c : V → V → Fin m)
    (hc : ∀ u v, G.Adj u v → c v (rot v u) = c u v)
    (hsame : ∀ u v u' v', G.Adj u v → G.Adj u' v' → c u v = c u' v' →
      ∃ k, k < B ∧ (fun p : V × V => (p.2, rot p.2 p.1))^[k] (u, v) = (u', v'))
    (hsurj : ∀ i, ∃ u v, G.Adj u v ∧ c u v = i) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (facePerm G (rotPerm G rot rinv h1 h2 h3 h4)))) = m := by
  apply card_quot_eq _ m (fun d => c d.fst d.snd)
  · intro d
    exact hc d.fst d.snd d.adj
  · intro x y hxy
    obtain ⟨k, _, hk⟩ := hsame x.fst x.snd y.fst y.snd x.adj y.adj hxy
    refine ⟨k, ?_⟩
    apply Dart.ext
    rw [rot_face_iter]
    exact hk
  · intro i
    obtain ⟨u, v, huv, hi⟩ := hsurj i
    exact ⟨⟨(u, v), huv⟩, hi⟩

end rot

section lower
variable {V : Type*} (G : SimpleGraph V)

lemma rot_fst {σ : Equiv.Perm G.Dart} (hσ : IsRotation G σ) (d : G.Dart) :
    (σ d).fst = d.fst :=
  ((hσ d (σ d)).1 ⟨1, by simp⟩).symm

lemma face_fst {σ : Equiv.Perm G.Dart} (hσ : IsRotation G σ) (d : G.Dart) :
    (facePerm G σ d).fst = d.snd := by
  rw [facePerm_toProd, rot_fst G hσ]
  rfl

lemma face_ne1 {σ : Equiv.Perm G.Dart} (hσ : IsRotation G σ) (d : G.Dart) :
    facePerm G σ d ≠ d := by
  intro h
  have := face_fst G hσ d
  rw [h] at this
  exact G.ne_of_adj d.adj this

lemma face_ne2 {σ : Equiv.Perm G.Dart} (hσ : IsRotation G σ)
    (hdeg : ∀ d : G.Dart, ∃ d' : G.Dart, d'.fst = d.fst ∧ d' ≠ d) (d : G.Dart) :
    facePerm G σ (facePerm G σ d) ≠ d := by
  intro h
  set e := facePerm G σ d with he
  have h1 : e.fst = d.snd := face_fst G hσ d
  have h2 : d.fst = e.snd := by
    have := face_fst G hσ e
    rw [h] at this
    exact this
  have hed : e = d.symm := by
    apply Dart.ext
    exact Prod.ext h1 h2.symm
  have hfix : σ d.symm = d.symm := by
    rw [← facePerm_toProd, ← he, hed]
  obtain ⟨d', hd'1, hd'2⟩ := hdeg d.symm
  obtain ⟨n, hn⟩ := (hσ d.symm d').2 hd'1.symm
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix n] at hn
  exact hd'2 hn.symm

lemma face_ne3 {σ : Equiv.Perm G.Dart} (hσ : IsRotation G σ) (part : V → Bool)
    (hpart : ∀ u v, G.Adj u v → part u ≠ part v) (d : G.Dart) :
    facePerm G σ (facePerm G σ (facePerm G σ d)) ≠ d := by
  have step : ∀ e : G.Dart, part (facePerm G σ e).fst = !part e.fst := by
    intro e
    rw [face_fst G hσ]
    have := hpart _ _ e.adj
    revert this
    cases part e.fst <;> cases part e.snd <;> simp
  intro h
  have := congrArg (fun e : G.Dart => part e.fst) h
  simp only [step] at this
  revert this
  cases part d.fst <;> simp

/-- genus at least one from a bound on faces -/
lemma one_le_genus [Fintype V] [DecidableRel G.Adj] (k : ℕ) (σ0 : Equiv.Perm G.Dart)
    (g0 : ℕ) (hσ0 : IsRotation G σ0)
    (heq0 : (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) + (numFaces G σ0 : ℤ) =
      2 * (Nat.card G.ConnectedComponent : ℤ) - 2 * (g0 : ℤ))
    (hlen : ∀ σ, IsRotation G σ → ∀ d i, 0 < i → i < k → ((facePerm G σ) ^ i) d ≠ d)
    (hiso : ∀ v, ∃ w, G.Adj v w) [Nonempty V]
    (hbound : ∀ F : ℕ, k * F ≤ Fintype.card G.Dart →
      (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) + F < 2) :
    1 ≤ genus G := by
  by_contra hlt
  push_neg at hlt
  have h0 : genus G = 0 := by omega
  have hne : {g : ℕ | ∃ σ : Equiv.Perm G.Dart, IsRotation G σ ∧
    (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) + (numFaces G σ : ℤ) =
      2 * (Nat.card G.ConnectedComponent : ℤ) - 2 * (g : ℤ)}.Nonempty := ⟨g0, σ0, hσ0, heq0⟩
  have hmem := Nat.sInf_mem hne
  unfold genus at h0
  rw [h0] at hmem
  obtain ⟨σ, hσ, heq⟩ := hmem
  have hiso' : Set.ncard {v : V | ∀ w : V, ¬ G.Adj v w} = 0 := by
    rw [Set.ncard_eq_zero]
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact hiso v
  have hF := card_quot_le (facePerm G σ) k (hlen σ hσ)
  have hb := hbound _ hF
  have hc : 1 ≤ Nat.card G.ConnectedComponent := by
    have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.arbitrary V)⟩
    have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk
      (fun c => c.exists_rep)
    exact Nat.card_pos
  unfold numFaces at heq
  rw [hiso'] at heq
  push_cast at heq
  omega

end lower
end OMA.X_mo_159627
namespace OMA.X_mo_159627
def rot_g : Fin 9 → Fin 9 → Fin 9 := ![![0, 7, 0, 1, 8, 4, 5, 6, 3], ![3, 0, 0, 5, 7, 6, 8, 0, 4], ![0, 0, 0, 4, 5, 3, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 0], ![7, 0, 0, 0, 0, 0, 0, 8, 1], ![1, 8, 0, 0, 0, 0, 0, 0, 6], ![1, 6, 0, 0, 0, 0, 7, 0, 0]]

def rinv_g : Fin 9 → Fin 9 → Fin 9 := ![![0, 3, 0, 8, 5, 6, 7, 1, 4], ![7, 0, 0, 0, 8, 3, 5, 4, 6], ![0, 0, 0, 5, 3, 4, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 8, 0, 0, 0, 0, 0, 0, 7], ![6, 0, 0, 0, 0, 0, 8, 0, 1], ![7, 0, 0, 0, 0, 0, 1, 6, 0]]

def c_g : Fin 9 → Fin 9 → Fin 10 := ![![0, 3, 0, 0, 1, 2, 4, 5, 6], ![5, 0, 0, 3, 6, 7, 2, 0, 8], ![0, 0, 0, 7, 0, 1, 0, 0, 0], ![3, 7, 0, 0, 0, 0, 0, 0, 0], ![6, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 2, 7, 0, 0, 0, 0, 0, 0], ![2, 8, 0, 0, 0, 0, 0, 4, 9], ![4, 5, 0, 0, 0, 0, 9, 0, 0], ![0, 6, 0, 0, 0, 0, 8, 9, 0]]

def rot_k5 : Fin 9 → Fin 9 → Fin 9 := ![![0, 7, 0, 0, 0, 0, 8, 6, 1], ![8, 0, 0, 0, 0, 0, 7, 0, 6], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![7, 8, 0, 0, 0, 0, 0, 1, 0], ![1, 8, 0, 0, 0, 0, 0, 0, 6], ![6, 7, 0, 0, 0, 0, 1, 0, 0]]

def rinv_k5 : Fin 9 → Fin 9 → Fin 9 := ![![0, 8, 0, 0, 0, 0, 7, 1, 6], ![7, 0, 0, 0, 0, 0, 8, 6, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![8, 7, 0, 0, 0, 0, 0, 0, 1], ![6, 0, 0, 0, 0, 0, 8, 0, 1], ![7, 6, 0, 0, 0, 0, 0, 1, 0]]

def c_k5 : Fin 9 → Fin 9 → Fin 5 := ![![0, 0, 0, 0, 0, 0, 1, 2, 3], ![2, 0, 0, 0, 0, 0, 4, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![3, 0, 0, 0, 0, 0, 0, 1, 4], ![1, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 4, 0, 0, 0, 0, 3, 0, 0]]

def rot_k33 : Fin 9 → Fin 9 → Fin 9 := ![![0, 0, 0, 4, 5, 3, 0, 0, 0], ![0, 0, 0, 5, 3, 4, 0, 0, 0], ![0, 0, 0, 5, 3, 4, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]]

def rinv_k33 : Fin 9 → Fin 9 → Fin 9 := ![![0, 0, 0, 5, 3, 4, 0, 0, 0], ![0, 0, 0, 4, 5, 3, 0, 0, 0], ![0, 0, 0, 4, 5, 3, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0], ![1, 2, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]]

def c_k33 : Fin 9 → Fin 9 → Fin 3 := ![![0, 0, 0, 0, 1, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]]
end OMA.X_mo_159627
namespace OMA.X_mo_159627
open SimpleGraph OMA.S_mo_159627

abbrev A33 (u v : Fin 9) : Prop :=
  (u.val < 3 ∧ 3 ≤ v.val ∧ v.val < 6) ∨ (v.val < 3 ∧ 3 ≤ u.val ∧ u.val < 6)
abbrev inS (u : Fin 9) : Prop := u.val ≤ 1 ∨ 6 ≤ u.val
abbrev A5 (u v : Fin 9) : Prop := inS u ∧ inS v ∧ u ≠ v

def Gr : SimpleGraph (Fin 9) where
  Adj u v := A33 u v ∨ A5 u v
  symm := ⟨fun u v h => by
    unfold A33 A5 inS at *
    omega⟩
  loopless := ⟨fun u h => by
    unfold A33 A5 inS at h
    omega⟩

instance : DecidableRel Gr.Adj := fun u v => inferInstanceAs (Decidable (A33 u v ∨ A5 u v))

lemma two_mul_ncard {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 2 * G.edgeSet.ncard = Fintype.card G.Dart := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, dart_card_eq_twice_card_edges]

lemma ncc_one {V : Type*} (G : SimpleGraph V) (v0 : V) (h : ∀ v, G.Reachable v0 v) :
    Nat.card G.ConnectedComponent = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨G.connectedComponentMk v0, ?_⟩
  intro c
  induction c using ConnectedComponent.ind with
  | h v => exact ConnectedComponent.eq.2 (h v).symm

lemma reach_of {V : Type*} (G : SimpleGraph V) (v0 : V)
    (h : ∀ v, v = v0 ∨ G.Adj v0 v ∨ ∃ w, G.Adj v0 w ∧ G.Adj w v) :
    ∀ v, G.Reachable v0 v := by
  intro v
  rcases h v with h | h | ⟨w, h1, h2⟩
  · rw [h]
  · exact h.reachable
  · exact h1.reachable.trans h2.reachable

end OMA.X_mo_159627
namespace OMA.X_mo_159627
open SimpleGraph OMA.S_mo_159627

lemma g1 : ∀ u v, Gr.Adj u v → Gr.Adj u (rot_g u v) := by decide
lemma g2 : ∀ u v, Gr.Adj u v → Gr.Adj u (rinv_g u v) := by decide
lemma g3 : ∀ u v, Gr.Adj u v → rinv_g u (rot_g u v) = v := by decide
lemma g4 : ∀ u v, Gr.Adj u v → rot_g u (rinv_g u v) = v := by decide
lemma g5 : ∀ u v w, Gr.Adj u v → Gr.Adj u w → ∃ k, k < 7 ∧ (rot_g u)^[k] v = w := by decide
lemma g6 : ∀ u v, Gr.Adj u v → c_g v (rot_g v u) = c_g u v := by decide
lemma g7 : ∀ i, ∃ u v, Gr.Adj u v ∧ c_g u v = i := by decide
lemma g8 : ∀ u v u' v', Gr.Adj u v → Gr.Adj u' v' → c_g u v = c_g u' v' →
      ∃ k, k < 7 ∧ (fun p : Fin 9 × Fin 9 => (p.2, rot_g p.2 p.1))^[k] (u, v) = (u', v') := by
  decide
lemma g9 : Fintype.card Gr.Dart = 38 := by decide
lemma g10 : ∀ v, v = 0 ∨ Gr.Adj 0 v ∨ ∃ w, Gr.Adj 0 w ∧ Gr.Adj w v := by decide

end OMA.X_mo_159627
namespace OMA.X_mo_159627
open SimpleGraph OMA.S_mo_159627

lemma hisoG : ∀ v, ∃ w, Gr.Adj v w := by decide

lemma genus_Gr : genus Gr ≤ 1 := by
  apply Nat.sInf_le
  refine ⟨rotPerm Gr rot_g rinv_g g1 g2 g3 g4, rotPerm_isRotation _ _ _ _ _ _ _ 7 g5, ?_⟩
  have hF : numFaces Gr (rotPerm Gr rot_g rinv_g g1 g2 g3 g4) = 10 := by
    unfold numFaces
    rw [rot_numFaces_quot Gr rot_g rinv_g g1 g2 g3 g4 10 7 c_g g6 g8 g7]
    have : {v : Fin 9 | ∀ w, ¬ Gr.Adj v w} = ∅ := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
      exact hisoG v
    rw [this, Set.ncard_empty]
  have hE : Gr.edgeSet.ncard = 19 := by
    have := two_mul_ncard Gr
    rw [g9] at this
    omega
  have hC : Nat.card Gr.ConnectedComponent = 1 := ncc_one Gr 0 (reach_of Gr 0 g10)
  rw [hF, hE, hC, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

def H33 : Gr.Subgraph where
  verts := {v | v.val < 6}
  Adj u v := A33 u v
  adj_sub h := Or.inl h
  edge_vert {u v} h := by
    show u.val < 6
    unfold A33 at h
    omega
  symm := ⟨fun u v h => by
    unfold A33 at *
    omega⟩

def H5 : Gr.Subgraph where
  verts := {v | inS v}
  Adj u v := A5 u v
  adj_sub h := Or.inr h
  edge_vert {u v} h := h.1
  symm := ⟨fun u v h => by
    unfold A5 inS at *
    omega⟩

instance : DecidablePred (· ∈ H33.verts) := fun v => inferInstanceAs (Decidable (v.val < 6))
instance : DecidablePred (· ∈ H5.verts) := fun v => inferInstanceAs (Decidable (inS v))
instance : Fintype H33.verts := Subtype.fintype _
instance : Fintype H5.verts := Subtype.fintype _
instance : DecidableRel H33.coe.Adj := fun u v => inferInstanceAs (Decidable (A33 u.val v.val))
instance : DecidableRel H5.coe.Adj := fun u v => inferInstanceAs (Decidable (A5 u.val v.val))

lemma m33 : ∀ a b : Fin 9, (rot_k33 a b).val < 6 ∧ (rinv_k33 a b).val < 6 := by decide
lemma m5 : ∀ a b : Fin 9, inS (rot_k5 a b) ∧ inS (rinv_k5 a b) := by decide

def r33 (u v : H33.verts) : H33.verts := ⟨rot_k33 u.val v.val, (m33 _ _).1⟩
def ri33 (u v : H33.verts) : H33.verts := ⟨rinv_k33 u.val v.val, (m33 _ _).2⟩
def r5 (u v : H5.verts) : H5.verts := ⟨rot_k5 u.val v.val, (m5 _ _).1⟩
def ri5 (u v : H5.verts) : H5.verts := ⟨rinv_k5 u.val v.val, (m5 _ _).2⟩

lemma a1 : ∀ u v, H33.coe.Adj u v → H33.coe.Adj u (r33 u v) := by decide
lemma a2 : ∀ u v, H33.coe.Adj u v → H33.coe.Adj u (ri33 u v) := by decide
lemma a3 : ∀ u v, H33.coe.Adj u v → ri33 u (r33 u v) = v := by decide
lemma a4 : ∀ u v, H33.coe.Adj u v → r33 u (ri33 u v) = v := by decide
lemma a5 : ∀ u v w, H33.coe.Adj u v → H33.coe.Adj u w → ∃ k, k < 4 ∧ (r33 u)^[k] v = w := by
  decide
lemma a6 : ∀ u v, H33.coe.Adj u v → c_k33 v.val (r33 v u).val = c_k33 u.val v.val := by decide
lemma a7 : ∀ i, ∃ u v, H33.coe.Adj u v ∧ c_k33 u.val v.val = i := by decide
lemma a8 : ∀ u v u' v', H33.coe.Adj u v → H33.coe.Adj u' v' →
    c_k33 u.val v.val = c_k33 u'.val v'.val →
      ∃ k, k < 10 ∧ (fun p : H33.verts × H33.verts => (p.2, r33 p.2 p.1))^[k] (u, v) = (u', v') := by
  decide
lemma a9 : Fintype.card H33.coe.Dart = 18 := by decide
lemma a10 : ∀ v, v = ⟨0, by decide⟩ ∨ H33.coe.Adj ⟨0, by decide⟩ v ∨
    ∃ w, H33.coe.Adj ⟨0, by decide⟩ w ∧ H33.coe.Adj w v := by decide
lemma a11 : ∀ v : H33.verts, ∃ w, H33.coe.Adj v w := by decide
lemma a12 : ∀ u v : H33.verts, H33.coe.Adj u v → ∃ w, H33.coe.Adj u w ∧ w ≠ v := by decide
lemma a13 : ∀ u v : H33.verts, H33.coe.Adj u v →
    decide (u.val.val < 3) ≠ decide (v.val.val < 3) := by decide
lemma a14 : Fintype.card H33.verts = 6 := by decide

lemma b1 : ∀ u v, H5.coe.Adj u v → H5.coe.Adj u (r5 u v) := by decide
lemma b2 : ∀ u v, H5.coe.Adj u v → H5.coe.Adj u (ri5 u v) := by decide
lemma b3 : ∀ u v, H5.coe.Adj u v → ri5 u (r5 u v) = v := by decide
lemma b4 : ∀ u v, H5.coe.Adj u v → r5 u (ri5 u v) = v := by decide
lemma b5 : ∀ u v w, H5.coe.Adj u v → H5.coe.Adj u w → ∃ k, k < 5 ∧ (r5 u)^[k] v = w := by
  decide
lemma b6 : ∀ u v, H5.coe.Adj u v → c_k5 v.val (r5 v u).val = c_k5 u.val v.val := by decide
lemma b7 : ∀ i, ∃ u v, H5.coe.Adj u v ∧ c_k5 u.val v.val = i := by decide
lemma b8 : ∀ u v u' v', H5.coe.Adj u v → H5.coe.Adj u' v' →
    c_k5 u.val v.val = c_k5 u'.val v'.val →
      ∃ k, k < 8 ∧ (fun p : H5.verts × H5.verts => (p.2, r5 p.2 p.1))^[k] (u, v) = (u', v') := by
  decide
lemma b9 : Fintype.card H5.coe.Dart = 20 := by decide
lemma b10 : ∀ v, v = ⟨0, by decide⟩ ∨ H5.coe.Adj ⟨0, by decide⟩ v ∨
    ∃ w, H5.coe.Adj ⟨0, by decide⟩ w ∧ H5.coe.Adj w v := by decide
lemma b11 : ∀ v : H5.verts, ∃ w, H5.coe.Adj v w := by decide
lemma b12 : ∀ u v : H5.verts, H5.coe.Adj u v → ∃ w, H5.coe.Adj u w ∧ w ≠ v := by decide
lemma b14 : Fintype.card H5.verts = 5 := by decide

end OMA.X_mo_159627
namespace OMA.X_mo_159627
open SimpleGraph OMA.S_mo_159627

lemma face_pow {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm G.Dart) (d : G.Dart) :
    ((facePerm G σ) ^ 1) d = facePerm G σ d ∧
    ((facePerm G σ) ^ 2) d = facePerm G σ (facePerm G σ d) ∧
    ((facePerm G σ) ^ 3) d = facePerm G σ (facePerm G σ (facePerm G σ d)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]

lemma genus_H33 : 1 ≤ genus H33.coe := by
  have : Nonempty H33.verts := ⟨⟨0, by decide⟩⟩
  have hE : H33.coe.edgeSet.ncard = 9 := by
    have := two_mul_ncard H33.coe
    rw [a9] at this
    omega
  have hV : Nat.card H33.verts = 6 := by rw [Nat.card_eq_fintype_card, a14]
  have hC : Nat.card H33.coe.ConnectedComponent = 1 := ncc_one _ _ (reach_of _ _ a10)
  have hdeg : ∀ d : H33.coe.Dart, ∃ d' : H33.coe.Dart, d'.fst = d.fst ∧ d' ≠ d := by
    intro d
    obtain ⟨w, hw, hne⟩ := a12 d.fst d.snd d.adj
    exact ⟨⟨(d.fst, w), hw⟩, rfl, fun h => hne (congrArg (fun e : H33.coe.Dart => e.snd) h)⟩
  apply one_le_genus H33.coe 4 (rotPerm H33.coe r33 ri33 a1 a2 a3 a4) 1
    (rotPerm_isRotation _ _ _ _ _ _ _ 4 a5)
  · have hF : numFaces H33.coe (rotPerm H33.coe r33 ri33 a1 a2 a3 a4) = 3 := by
      unfold numFaces
      rw [rot_numFaces_quot H33.coe r33 ri33 a1 a2 a3 a4 3 10 (fun u v => c_k33 u.val v.val)
        a6 a8 a7]
      have : {v : H33.verts | ∀ w, ¬ H33.coe.Adj v w} = ∅ := by
        ext v
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
        exact a11 v
      rw [this, Set.ncard_empty]
    rw [hF, hE, hV, hC]
    norm_num
  · intro σ hσ d i hi1 hi2
    obtain ⟨e1, e2, e3⟩ := face_pow H33.coe σ d
    interval_cases i
    · rw [e1]; exact face_ne1 _ hσ d
    · rw [e2]; exact face_ne2 _ hσ hdeg d
    · rw [e3]; exact face_ne3 _ hσ (fun u => decide (u.val.val < 3)) a13 d
  · exact a11
  · intro F hF
    rw [a9] at hF
    rw [hE, hV]
    push_cast
    omega

lemma genus_H5 : 1 ≤ genus H5.coe := by
  have : Nonempty H5.verts := ⟨⟨0, by decide⟩⟩
  have hE : H5.coe.edgeSet.ncard = 10 := by
    have := two_mul_ncard H5.coe
    rw [b9] at this
    omega
  have hV : Nat.card H5.verts = 5 := by rw [Nat.card_eq_fintype_card, b14]
  have hC : Nat.card H5.coe.ConnectedComponent = 1 := ncc_one _ _ (reach_of _ _ b10)
  have hdeg : ∀ d : H5.coe.Dart, ∃ d' : H5.coe.Dart, d'.fst = d.fst ∧ d' ≠ d := by
    intro d
    obtain ⟨w, hw, hne⟩ := b12 d.fst d.snd d.adj
    exact ⟨⟨(d.fst, w), hw⟩, rfl, fun h => hne (congrArg (fun e : H5.coe.Dart => e.snd) h)⟩
  apply one_le_genus H5.coe 3 (rotPerm H5.coe r5 ri5 b1 b2 b3 b4) 1
    (rotPerm_isRotation _ _ _ _ _ _ _ 5 b5)
  · have hF : numFaces H5.coe (rotPerm H5.coe r5 ri5 b1 b2 b3 b4) = 5 := by
      unfold numFaces
      rw [rot_numFaces_quot H5.coe r5 ri5 b1 b2 b3 b4 5 8 (fun u v => c_k5 u.val v.val)
        b6 b8 b7]
      have : {v : H5.verts | ∀ w, ¬ H5.coe.Adj v w} = ∅ := by
        ext v
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
        exact b11 v
      rw [this, Set.ncard_empty]
    rw [hF, hE, hV, hC]
    norm_num
  · intro σ hσ d i hi1 hi2
    obtain ⟨e1, e2, _⟩ := face_pow H5.coe σ d
    interval_cases i
    · rw [e1]; exact face_ne1 _ hσ d
    · rw [e2]; exact face_ne2 _ hσ hdeg d
  · exact b11
  · intro F hF
    rw [b9] at hF
    rw [hE, hV]
    push_cast
    omega

lemma hdisj : Disjoint H33.edgeSet H5.edgeSet := by
  rw [Set.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | h u v =>
    rw [Subgraph.mem_edgeSet] at he1 he2
    exact (by decide : ∀ u v : Fin 9, ¬ (A33 u v ∧ A5 u v)) u v ⟨he1, he2⟩

lemma hcap : (H33.verts ∩ H5.verts).ncard ≤ 2 := by
  have h : H33.verts ∩ H5.verts = {0, 1} := by
    ext v
    have := (by decide : ∀ v : Fin 9, (v.val < 6 ∧ inS v) ↔ (v = 0 ∨ v = 1)) v
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact this
  rw [h, Set.ncard_pair (by decide)]

end OMA.X_mo_159627

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159627.main) := by
  intro h
  have key := h (Fin 9) OMA.X_mo_159627.Gr 2 ![OMA.X_mo_159627.H33, OMA.X_mo_159627.H5] (by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨OMA.X_mo_159627.hdisj, OMA.X_mo_159627.hcap⟩
    · refine ⟨OMA.X_mo_159627.hdisj.symm, ?_⟩
      have := OMA.X_mo_159627.hcap
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Set.inter_comm]
      exact this
    · exact absurd rfl hij)
  rw [Fin.sum_univ_two] at key
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at key
  have h1 := OMA.X_mo_159627.genus_H33
  have h2 := OMA.X_mo_159627.genus_H5
  have h3 := OMA.X_mo_159627.genus_Gr
  omega
