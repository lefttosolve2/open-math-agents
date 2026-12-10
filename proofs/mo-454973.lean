import OMAStatements.S_mo_454973
import Mathlib

namespace OMA.P454973
open OMA.S_mo_454973

def sq : Fin 12 → Fin 3 → Fin 3 → Fin 3 :=
  ![![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]], ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]], ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]], ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]], ![![1, 0, 2], ![0, 2, 1], ![2, 1, 0]], ![![1, 0, 2], ![2, 1, 0], ![0, 2, 1]], ![![1, 2, 0], ![0, 1, 2], ![2, 0, 1]], ![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]], ![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]], ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]], ![![2, 1, 0], ![0, 2, 1], ![1, 0, 2]], ![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]]]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem tab : ∀ a b : Fin 3, a ≠ b → ∀ c : Fin 3, a ≠ c → b ≠ c → ∀ d : Fin 3, a ≠ d →
    ∀ e : Fin 3, d ≠ e → b ≠ e → ∀ f : Fin 3, d ≠ f → e ≠ f → c ≠ f →
    ∀ g : Fin 3, a ≠ g → d ≠ g → ∀ h : Fin 3, g ≠ h → b ≠ h → e ≠ h →
    ∀ i : Fin 3, g ≠ i → h ≠ i → c ≠ i → f ≠ i →
    ∃ k : Fin 12, sq k 0 0 = a ∧ sq k 0 1 = b ∧ sq k 0 2 = c ∧ sq k 1 0 = d ∧ sq k 1 1 = e ∧
      sq k 1 2 = f ∧ sq k 2 0 = g ∧ sq k 2 1 = h ∧ sq k 2 2 = i := by
  decide +kernel

theorem latin_enum (L : Fin 3 → Fin 3 → Fin 3) (hL : Latin L) : ∃ k, ∀ x y, L x y = sq k x y := by
  obtain ⟨hr, hc⟩ := hL
  have r : ∀ x y z : Fin 3, y ≠ z → L x y ≠ L x z := fun x y z hyz h => hyz (hr x y z h)
  have c : ∀ x y z : Fin 3, y ≠ z → L y x ≠ L z x := fun x y z hyz h => hyz (hc x y z h)
  obtain ⟨k, h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := tab (L 0 0) (L 0 1) (r 0 0 1 (by decide))
    (L 0 2) (r 0 0 2 (by decide)) (r 0 1 2 (by decide)) (L 1 0) (c 0 0 1 (by decide))
    (L 1 1) (r 1 0 1 (by decide)) (c 1 0 1 (by decide))
    (L 1 2) (r 1 0 2 (by decide)) (r 1 1 2 (by decide)) (c 2 0 1 (by decide))
    (L 2 0) (c 0 0 2 (by decide)) (c 0 1 2 (by decide))
    (L 2 1) (r 2 0 1 (by decide)) (c 1 0 2 (by decide)) (c 1 1 2 (by decide))
    (L 2 2) (r 2 0 2 (by decide)) (r 2 1 2 (by decide)) (c 2 0 2 (by decide)) (c 2 1 2 (by decide))
  refine ⟨k, fun x y => ?_⟩
  fin_cases x <;> fin_cases y
  · exact h00.symm
  · exact h01.symm
  · exact h02.symm
  · exact h10.symm
  · exact h11.symm
  · exact h12.symm
  · exact h20.symm
  · exact h21.symm
  · exact h22.symm

def pm : Fin 72 → Fin 12 × Fin 12 :=
  ![(0, 1), (0, 2), (0, 5), (0, 6), (0, 9), (0, 10), (1, 0), (1, 3), (1, 4), (1, 7), (1, 8), (1, 11), (2, 0), (2, 3), (2, 4), (2, 7), (2, 8), (2, 11), (3, 1), (3, 2), (3, 5), (3, 6), (3, 9), (3, 10), (4, 1), (4, 2), (4, 5), (4, 6), (4, 9), (4, 10), (5, 0), (5, 3), (5, 4), (5, 7), (5, 8), (5, 11), (6, 0), (6, 3), (6, 4), (6, 7), (6, 8), (6, 11), (7, 1), (7, 2), (7, 5), (7, 6), (7, 9), (7, 10), (8, 1), (8, 2), (8, 5), (8, 6), (8, 9), (8, 10), (9, 0), (9, 3), (9, 4), (9, 7), (9, 8), (9, 11), (10, 0), (10, 3), (10, 4), (10, 7), (10, 8), (10, 11), (11, 1), (11, 2), (11, 5), (11, 6), (11, 9), (11, 10)]

theorem orth_enum : ∀ i j : Fin 12,
    (∀ p q : Fin 3 × Fin 3, sq i p.1 p.2 = sq i q.1 q.2 → sq j p.1 p.2 = sq j q.1 q.2 → p = q) →
    ∃ k : Fin 72, pm k = (i, j) := by
  decide +kernel
def pf0 : Equiv.Perm (Fin 3) where
  toFun := ![0, 1, 2]
  invFun := ![0, 1, 2]
  left_inv := by decide
  right_inv := by decide

def pf1 : Equiv.Perm (Fin 3) where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv := by decide
  right_inv := by decide

def pf2 : Equiv.Perm (Fin 3) where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv := by decide
  right_inv := by decide

def pf3 : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by decide
  right_inv := by decide

def pf4 : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv := by decide
  right_inv := by decide

def pf5 : Equiv.Perm (Fin 3) where
  toFun := ![2, 1, 0]
  invFun := ![2, 1, 0]
  left_inv := by decide
  right_inv := by decide

def pf : Fin 6 → Equiv.Perm (Fin 3) := ![pf0, pf1, pf2, pf3, pf4, pf5]

def w1 : Fin 72 → Fin 6 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def w2 : Fin 72 → Fin 6 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def w3 : Fin 72 → Fin 6 := ![0, 0, 3, 4, 2, 4, 0, 1, 5, 2, 4, 2, 0, 0, 4, 3, 4, 2, 1, 0, 2, 5, 2, 4, 5, 4, 0, 2, 1, 2, 3, 2, 0, 4, 0, 4, 4, 5, 2, 0, 2, 1, 2, 3, 4, 0, 4, 0, 4, 4, 0, 2, 0, 3, 2, 2, 1, 4, 0, 5, 4, 4, 2, 0, 3, 0, 2, 2, 4, 1, 5, 0]

def w4 : Fin 72 → Fin 6 := ![0, 0, 4, 3, 4, 2, 0, 0, 4, 3, 4, 2, 0, 1, 5, 2, 4, 2, 0, 1, 5, 2, 4, 2, 4, 5, 2, 0, 2, 1, 4, 5, 2, 0, 2, 1, 3, 2, 0, 4, 0, 4, 3, 2, 0, 4, 0, 4, 4, 4, 2, 0, 3, 0, 4, 4, 2, 0, 3, 0, 2, 2, 1, 4, 0, 5, 2, 2, 1, 4, 0, 5]

def ws : Fin 72 → Bool := ![true, false, false, true, true, false, true, false, false, true, true, false, false, true, true, false, false, true, false, true, true, false, false, true, false, true, true, false, false, true, false, true, true, false, false, true, true, false, false, true, true, false, true, false, false, true, true, false, true, false, false, true, true, false, true, false, false, true, true, false, false, true, true, false, false, true, false, true, true, false, false, true]

def wt : Fin 72 → Bool := ![false, false, false, false, true, true, true, false, false, false, true, true, true, false, false, false, true, true, true, true, false, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false, true, true, false, true, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, true, true, true, false, false, false, true, true, true, false, false, false, true, true, true, true]

def sw (b : Bool) : Equiv.Perm (Square 3) := if b then Equiv.prodComm _ _ else Equiv.refl _

theorem sw_cases (b : Bool) : sw b = Equiv.refl _ ∨ sw b = Equiv.prodComm _ _ := by
  cases b
  · left; rfl
  · right; rfl

def T3 : Equiv.Perm (Square 3) where
  toFun p := (p.1 + p.2, p.1 + 2 * p.2)
  invFun p := (2 * p.1 - p.2, p.2 - p.1)
  left_inv := by decide
  right_inv := by decide

theorem T3_wm : WellMixing T3 := by
  unfold WellMixing Latin
  decide +kernel

theorem iso_ok : ∀ k : Fin 72, ∀ p : Square 3,
    T3 p = sw (wt k) (Equiv.prodCongr (pf (w1 k)) (pf (w2 k))
      ((fun q : Square 3 => (sq (pm k).1 q.1 q.2, sq (pm k).2 q.1 q.2))
        (Equiv.prodCongr (pf (w3 k)) (pf (w4 k)) (sw (ws k) p)))) := by
  decide +kernel

theorem part3 : ∃ T : Equiv.Perm (Square 3), WellMixing T ∧ ∀ S, WellMixing S → Isotopic T S := by
  refine ⟨T3, T3_wm, fun S hS => ?_⟩
  obtain ⟨h1, h2, -, -⟩ := hS
  obtain ⟨i, hi⟩ := latin_enum _ h1
  obtain ⟨j, hj⟩ := latin_enum _ h2
  have hSf : ∀ q : Square 3, S q = (sq i q.1 q.2, sq j q.1 q.2) := by
    intro q
    rw [← hi, ← hj]
  obtain ⟨k, hk⟩ := orth_enum i j (fun p q e1 e2 => by
    apply S.injective
    rw [hSf p, hSf q, e1, e2])
  refine ⟨pf (w1 k), pf (w2 k), pf (w3 k), pf (w4 k), sw (ws k), sw (wt k), sw_cases _, sw_cases _, ?_⟩
  ext1 p
  have := iso_ok k p
  rw [hk] at this
  simp only [Equiv.trans_apply]
  rw [this, hSf]

theorem part2 : ∀ T : Equiv.Perm (Square 2), ¬ WellMixing T := by
  intro T hT
  obtain ⟨⟨r1, c1⟩, ⟨r2, c2⟩, -, -⟩ := hT
  have key : ∀ a b c d : Fin 2, a ≠ b → a ≠ c → b ≠ d → c ≠ d → a = d := by decide
  have e1 := key _ _ _ _ (fun h => absurd (r1 0 0 1 h) (by decide)) (fun h => absurd (c1 0 0 1 h) (by decide))
    (fun h => absurd (c1 1 0 1 h) (by decide)) (fun h => absurd (r1 1 0 1 h) (by decide))
  have e2 := key _ _ _ _ (fun h => absurd (r2 0 0 1 h) (by decide)) (fun h => absurd (c2 0 0 1 h) (by decide))
    (fun h => absurd (c2 1 0 1 h) (by decide)) (fun h => absurd (r2 1 0 1 h) (by decide))
  have : T (0, 0) = T (1, 1) := Prod.ext e1 e2
  exact absurd (T.injective this) (by decide)

theorem part1 : ∀ n ≤ 1, ∃ T : Equiv.Perm (Square n), WellMixing T ∧ ∀ S, WellMixing S → Isotopic T S := by
  intro n hn
  have hsub : Subsingleton (Fin n) := by
    interval_cases n <;> infer_instance
  refine ⟨Equiv.refl _, ⟨⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩⟩, fun S _ => ?_⟩
  refine ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    Or.inl rfl, Or.inl rfl, ?_⟩
  ext1 p
  exact Subsingleton.elim _ _

end OMA.P454973

theorem OMA.solution : type_of% @OMA.S_mo_454973.main :=
  ⟨OMA.P454973.part1, OMA.P454973.part2, OMA.P454973.part3⟩
