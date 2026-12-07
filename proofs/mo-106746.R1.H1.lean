import OMAReductions.R_mo_106746_R1
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin


namespace OMA.MO106746Upper

open OMA.S_mo_106746

private def pairVertex (a b : Fin 5) (hne : a ≠ b) : Vertex 5 2 :=
  ⟨{a, b}, by simp [hne]⟩

def vertexAt : Fin 10 → Vertex 5 2 :=
  ![pairVertex 0 1 (by decide), pairVertex 0 2 (by decide),
    pairVertex 0 3 (by decide), pairVertex 0 4 (by decide),
    pairVertex 1 2 (by decide), pairVertex 1 3 (by decide),
    pairVertex 1 4 (by decide), pairVertex 2 3 (by decide),
    pairVertex 2 4 (by decide), pairVertex 3 4 (by decide)]

private theorem vertexAt_injective : Function.Injective vertexAt := by
  change ∀ a b : Fin 10, vertexAt a = vertexAt b → a = b
  decide +kernel

private theorem vertex_cover : ∀ a b : Fin 5, a ≠ b →
    ∃ i : Fin 10, (vertexAt i).val = ({a, b} : Finset (Fin 5)) := by decide +kernel

private theorem vertexAt_surjective : Function.Surjective vertexAt := by
  intro S
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp S.property
  obtain ⟨i, hi⟩ := vertex_cover a b hab
  exact ⟨i, Subtype.ext (hi.trans he.symm)⟩

noncomputable def vertexEquiv : Fin 10 ≃ Vertex 5 2 :=
  Equiv.ofBijective vertexAt ⟨vertexAt_injective, vertexAt_surjective⟩

theorem card_vertices : Nat.card (Vertex 5 2) = 10 := by
  simpa only [Nat.card_fin] using (Nat.card_congr vertexEquiv).symm

def sourceAt (d : Fin 60) : Fin 10 := ⟨d.val / 6, by omega⟩

def targetAt : Fin 60 → Fin 10 :=
  ![1, 2, 3, 4, 5, 6, 0, 2, 3, 4, 7, 8, 0, 1, 3, 5, 7, 9,
    0, 1, 2, 6, 8, 9, 0, 1, 5, 6, 7, 8, 0, 2, 4, 6, 7, 9,
    0, 3, 4, 5, 8, 9, 1, 2, 4, 5, 8, 9, 1, 3, 4, 6, 7, 9, 2, 3, 5, 6, 7, 8]

private instance adjDec (a b : Vertex 5 2) : Decidable ((johnson 5 2).Adj a b) :=
  inferInstanceAs (Decidable (a ≠ b ∧ (a.val ∩ b.val).card + 1 = 2))

private theorem dart_valid : ∀ d : Fin 60,
    (johnson 5 2).Adj (vertexAt (sourceAt d)) (vertexAt (targetAt d)) := by decide +kernel

def dartAt (d : Fin 60) : (johnson 5 2).Dart :=
  ⟨(vertexAt (sourceAt d), vertexAt (targetAt d)), dart_valid d⟩

private theorem dart_keys : ∀ a b : Fin 60,
    sourceAt a = sourceAt b → targetAt a = targetAt b → a = b := by decide +kernel

private theorem dart_cover : ∀ a b : Fin 10,
    (johnson 5 2).Adj (vertexAt a) (vertexAt b) →
    ∃ d : Fin 60, sourceAt d = a ∧ targetAt d = b := by decide +kernel

private theorem dartAt_injective : Function.Injective dartAt := by
  intro d e h
  apply dart_keys d e
  · exact vertexAt_injective (congrArg (fun z : (johnson 5 2).Dart => z.fst) h)
  · exact vertexAt_injective (congrArg (fun z : (johnson 5 2).Dart => z.snd) h)

private theorem dartAt_surjective : Function.Surjective dartAt := by
  intro d
  obtain ⟨a, ha⟩ := vertexAt_surjective d.fst
  obtain ⟨b, hb⟩ := vertexAt_surjective d.snd
  obtain ⟨i, hi, hj⟩ := dart_cover a b (by simpa only [ha, hb] using d.adj)
  refine ⟨i, SimpleGraph.Dart.ext _ _ (Prod.ext ?_ ?_)⟩
  · change vertexAt (sourceAt i) = d.fst
    rw [hi, ha]
  · change vertexAt (targetAt i) = d.snd
    rw [hj, hb]

noncomputable def dartEquiv : Fin 60 ≃ (johnson 5 2).Dart :=
  Equiv.ofBijective dartAt ⟨dartAt_injective, dartAt_surjective⟩

theorem card_darts : Nat.card (johnson 5 2).Dart = 60 := by
  simpa only [Nat.card_fin] using (Nat.card_congr dartEquiv).symm

def dartCode (u : Fin 10) (j : Fin 6) : Fin 60 := ⟨u.val * 6 + j.val, by omega⟩

theorem source_dartCode (u : Fin 10) (j : Fin 6) : sourceAt (dartCode u j) = u := by
  apply Fin.ext
  change (u.val * 6 + j.val) / 6 = u.val
  omega

def neighborAt (u : Fin 10) (j : Fin 6) : Fin 10 := targetAt (dartCode u j)

theorem neighbor_adj (u : Fin 10) (j : Fin 6) :
    (johnson 5 2).Adj (vertexAt u) (vertexAt (neighborAt u j)) := by
  simpa only [source_dartCode, neighborAt] using dart_valid (dartCode u j)

theorem neighborAt_injective (u : Fin 10) : Function.Injective (neighborAt u) := by
  intro i j h
  have h' := dart_keys (dartCode u i) (dartCode u j) (by simp only [source_dartCode]) h
  apply Fin.ext
  have := congrArg Fin.val h'
  change u.val * 6 + i.val = u.val * 6 + j.val at this
  omega

theorem neighbor_cover : ∀ a b : Fin 10,
    (johnson 5 2).Adj (vertexAt a) (vertexAt b) →
    ∃ j : Fin 6, neighborAt a j = b := by decide +kernel

end OMA.MO106746Upper


namespace OMA.MO106746Upper

open OMA.S_mo_106746

/- The entries give permutations and orbit labels on the lexicographically
   indexed darts. The face partition has 14 triangles, two quadrilaterals,
   and two pentagons. -/
private def nextAt : Fin 60 → Fin 60 :=
  ![3, 2, 0, 5, 1, 4, 8, 10, 11, 6, 9, 7, 16, 17, 12,
    13, 15, 14, 20, 18, 23, 22, 19, 21, 25, 28, 29, 24, 26, 27,
    33, 32, 34, 35, 30, 31, 38, 41, 40, 36, 37, 39, 47, 45, 42,
    44, 43, 46, 49, 51, 52, 50, 53, 48, 59, 54, 57, 55, 56, 58]
private def prevAt : Fin 60 → Fin 60 :=
  ![2, 4, 1, 0, 5, 3, 9, 11, 6, 10, 7, 8, 14, 15, 17,
    16, 12, 13, 19, 22, 18, 23, 21, 20, 27, 24, 28, 29, 25, 26,
    34, 35, 31, 30, 32, 33, 39, 40, 36, 41, 38, 37, 44, 46, 45,
    43, 47, 42, 53, 48, 51, 49, 50, 52, 55, 57, 58, 56, 59, 54]
private def reverseAt : Fin 60 → Fin 60 :=
  ![6, 12, 18, 24, 30, 36, 0, 13, 19, 25, 42, 48, 1, 7, 20,
    31, 43, 54, 2, 8, 14, 37, 49, 55, 3, 9, 32, 38, 44, 50,
    4, 15, 26, 39, 45, 56, 5, 21, 27, 33, 51, 57, 10, 16, 28,
    34, 52, 58, 11, 22, 29, 40, 46, 59, 17, 23, 35, 41, 47, 53]
private def vertexSteps : Fin 60 → ℕ :=
  ![0, 2, 1, 5, 3, 4, 0, 3, 5, 1, 2, 4, 0, 3, 1,
    4, 5, 2, 0, 1, 5, 3, 2, 4, 0, 5, 3, 1, 4, 2,
    0, 3, 2, 5, 1, 4, 0, 3, 5, 1, 4, 2, 0, 3, 1,
    2, 4, 5, 0, 5, 3, 4, 2, 1, 0, 1, 3, 2, 4, 5]
private def faceLabel : Fin 60 → Fin 18 :=
  ![0, 1, 2, 3, 4, 5, 3, 6, 0, 7, 8, 9, 2, 8, 10,
    11, 1, 6, 0, 9, 2, 12, 13, 10, 5, 3, 14, 15, 7, 11,
    1, 8, 11, 4, 14, 16, 4, 13, 5, 16, 15, 12, 7, 11, 14,
    1, 17, 8, 6, 9, 15, 13, 11, 17, 10, 12, 8, 16, 17, 6]
private def faceRep : Fin 18 → Fin 60 :=
  ![0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 14, 15, 21, 22, 26,
    27, 35, 46]
private def faceSteps : Fin 60 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 1, 0,
    0, 3, 3, 1, 1, 2, 0, 0, 2, 1, 2, 0, 0, 2, 3,
    1, 2, 4, 2, 2, 0, 1, 1, 2, 1, 2, 2, 1, 1, 1,
    2, 0, 4, 1, 2, 1, 2, 2, 2, 1, 1, 3, 2, 1, 2]
private def indexRotation : Equiv.Perm (Fin 60) :=
  ⟨nextAt, prevAt, by change ∀ d, prevAt (nextAt d) = d; decide +kernel,
    by change ∀ d, nextAt (prevAt d) = d; decide +kernel⟩

private def indexReverse : Equiv.Perm (Fin 60) :=
  ⟨reverseAt, reverseAt, by change ∀ d, reverseAt (reverseAt d) = d; decide +kernel,
    by change ∀ d, reverseAt (reverseAt d) = d; decide +kernel⟩

private def indexFace := indexRotation * indexReverse

private theorem rotation_source :
    ∀ d, sourceAt (indexRotation d) = sourceAt d := by decide +kernel

private theorem rotation_visit :
    ∀ d, (indexRotation ^ vertexSteps d) d = dartCode (sourceAt d) 0 := by decide +kernel

private theorem reverse_match :
    ∀ d, dartAt (indexReverse d) = (dartAt d).symm := by decide +kernel

private theorem face_label_step :
    ∀ d, faceLabel (indexFace d) = faceLabel d := by decide +kernel

private theorem face_visit :
    ∀ d, (indexFace ^ faceSteps d) d = faceRep (faceLabel d) := by decide +kernel

private theorem face_label_rep :
    ∀ i, faceLabel (faceRep i) = i := by decide +kernel

/- The orbit labelling argument is adapted from OMA.MO157894Finite. -/
private theorem cycle_label_iff {α β : Type*} (p : Equiv.Perm α) (label : α → β)
    (rep : β → α) (steps : α → ℕ) (hstep : ∀ d, label (p d) = label d)
    (hrep : ∀ d, (p ^ steps d) d = rep (label d)) (x y : α) :
    p.SameCycle x y ↔ label x = label y := by
  have hnat (i : ℕ) (z : α) : label ((p^i) z) = label z := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨j,rfl | rfl⟩ := Int.eq_nat_or_neg j
    · simpa only [zpow_natCast] using (hnat j x).symm
    · have h := hnat j ((p^j)⁻¹ x)
      have hr : (p^j) ((p^j)⁻¹ x) = x := by simp
      rw [hr] at h
      simpa only [zpow_neg, zpow_natCast] using h
  · intro h
    have hx : p.SameCycle x (rep (label x)) :=
      ⟨(steps x : ℤ), by simpa only [zpow_natCast] using hrep x⟩
    have hy : p.SameCycle y (rep (label y)) :=
      ⟨(steps y : ℤ), by simpa only [zpow_natCast] using hrep y⟩
    rw [h] at hx
    exact hx.trans hy.symm

private theorem card_of_cycle_labels {α β : Type*} (p : Equiv.Perm α) (label : α → β)
    (hiff : ∀ x y, p.SameCycle x y ↔ label x = label y)
    (hs : Function.Surjective label) : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) = Nat.card β := by
  let eval : Quotient (Equiv.Perm.SameCycle.setoid p) → β := Quotient.lift label (fun a b h => (hiff a b).mp h)
  have hi : Function.Injective eval := by
    intro a b
    induction a using Quotient.inductionOn with
    | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
        exact fun h => Quotient.sound ((hiff a b).mpr h)
  have hs' : Function.Surjective eval := by
    intro b
    obtain ⟨a,ha⟩ := hs b
    exact ⟨Quotient.mk _ a,ha⟩
  exact Nat.card_congr (Equiv.ofBijective eval ⟨hi,hs'⟩)

private theorem sameCycle_on_equiv {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α)
    (a b : α) : (e.permCongrHom p).SameCycle (e a) (e b) ↔ p.SameCycle a b := by
  have hmap (z : ℤ) : (e.permCongrHom p ^ z) (e a) = e ((p ^ z) a) := by
    rw [← map_zpow]
    simp [Equiv.permCongrHom_coe]
  change (∃ z : ℤ, (e.permCongrHom p ^ z) (e a) = e b) ↔ (∃ z : ℤ, (p ^ z) a = b)
  simp_rw [hmap, e.injective.eq_iff]

/-- The genus-two rotation, transported from the table indexed by the sixty darts. -/
noncomputable def rotation : Equiv.Perm (johnson 5 2).Dart :=
  dartEquiv.permCongrHom indexRotation

theorem rotation_isRotation : isRotation (johnson 5 2) rotation := by
  intro d e
  obtain ⟨i, rfl⟩ := dartEquiv.surjective d
  obtain ⟨j, rfl⟩ := dartEquiv.surjective e
  change (dartEquiv.permCongrHom indexRotation).SameCycle (dartEquiv i) (dartEquiv j) ↔ _
  rw [sameCycle_on_equiv,
    cycle_label_iff indexRotation sourceAt (fun v => dartCode v 0) vertexSteps rotation_source rotation_visit]
  change sourceAt i = sourceAt j ↔ vertexEquiv (sourceAt i) = vertexEquiv (sourceAt j)
  exact vertexEquiv.injective.eq_iff.symm

private theorem transport_reverse :
    dartEquiv.permCongrHom indexReverse = reverseDart (johnson 5 2) := by
  apply Equiv.ext
  intro d
  obtain ⟨i, rfl⟩ := dartEquiv.surjective d
  simp only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  change dartAt (indexReverse i) = (dartAt i).symm
  exact reverse_match i

private theorem transport_face :
    dartEquiv.permCongrHom indexFace = rotation * reverseDart (johnson 5 2) := by
  rw [indexFace, map_mul, transport_reverse, rotation]

theorem rotation_faces : faces (johnson 5 2) rotation = 18 := by
  unfold faces
  rw [← transport_face]
  let label (d : (johnson 5 2).Dart) := faceLabel (dartEquiv.symm d)
  have hiff (d e : (johnson 5 2).Dart) :
      (dartEquiv.permCongrHom indexFace).SameCycle d e ↔ label d = label e := by
    obtain ⟨i, rfl⟩ := dartEquiv.surjective d
    obtain ⟨j, rfl⟩ := dartEquiv.surjective e
    rw [sameCycle_on_equiv]
    simpa only [label, Equiv.symm_apply_apply] using
      cycle_label_iff indexFace faceLabel faceRep faceSteps face_label_step face_visit i j
  have hs (i : Fin 18) : ∃ d, label d = i :=
    ⟨dartEquiv (faceRep i), by simpa only [label, Equiv.symm_apply_apply] using face_label_rep i⟩
  exact (card_of_cycle_labels (dartEquiv.permCongrHom indexFace) label hiff hs).trans (Nat.card_fin 18)

theorem realizes_genus_two :
    ∃ r : Equiv.Perm (johnson 5 2).Dart, isRotation (johnson 5 2) r ∧
      2 + Nat.card (johnson 5 2).Dart / 2 =
        2*2 + Nat.card (Vertex 5 2) + faces (johnson 5 2) r :=
  ⟨rotation, rotation_isRotation, by rw [card_darts, card_vertices, rotation_faces]⟩

theorem genus_le_two : genus 5 2 ≤ 2 := by
  unfold genus orientableGenus
  rw [if_neg (by rw [card_darts]; decide)]
  exact Nat.sInf_le realizes_genus_two

end OMA.MO106746Upper


namespace OMA.MO106746Lower

open Finset
open scoped BigOperators

abbrev Orbit {α : Type*} (p : Equiv.Perm α) :=
  Quotient (Equiv.Perm.SameCycle.setoid p)

private def orbitOf {α : Type*} (p : Equiv.Perm α) (a : α) : Orbit p := Quotient.mk _ a

@[simp] private theorem orbit_step {α : Type*} (p : Equiv.Perm α) (d : α) :
    orbitOf p (p d) = orbitOf p d :=
  Quotient.sound ((Equiv.Perm.sameCycle_apply_left).2 (Equiv.Perm.SameCycle.refl p d))

/-- When every orbit has at least three elements, the three-fold orbit bound is
sharp precisely when every orbit has size three. In that case an invariant
subset must have size divisible by three. -/
theorem count_triangle_orbits {α : Type*} [Fintype α] (p : Equiv.Perm α)
    (h1 : ∀ a, p a ≠ a) (h2 : ∀ a, p (p a) ≠ a) :
    3 * Nat.card (Orbit p) ≤ Nat.card α ∧
      (3 * Nat.card (Orbit p) = Nat.card α →
        (∀ a, p (p (p a)) = a) ∧
        ∀ I : α → Prop, (∀ a, I (p a) ↔ I a) → 3 ∣ Nat.card {a // I a}) := by
  classical
  let _ : Fintype (Orbit p) := Fintype.ofFinite _
  let fiber (q : Orbit p) := (univ : Finset α).filter fun a => orbitOf p a = q
  let tri (d : α) : Finset α := {d, p d, p (p d)}
  have hcard : ∀ d, (tri d).card = 3 := by
    intro d
    have h01 : d ≠ p d := Ne.symm (h1 d)
    have h02 : d ≠ p (p d) := Ne.symm (h2 d)
    have h12 : p d ≠ p (p d) := p.injective.ne h01
    simp [tri, h01, h02, h12]
  have hsub {d : α} {q : Orbit p} (hd : orbitOf p d = q) : tri d ⊆ fiber q := by
    intro a ha
    simp only [tri, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [fiber, hd]
  have hmin (q : Orbit p) : 3 ≤ (fiber q).card := by
    obtain ⟨d, hd⟩ := Quotient.exists_rep q
    exact (hcard d) ▸ Finset.card_le_card (hsub hd)
  have hsum : ∑ q, (fiber q).card = Fintype.card α := by
    rw [← Finset.card_univ]
    symm
    exact Finset.card_eq_sum_card_fiberwise (f := orbitOf p) (t := univ) (fun _ _ => mem_univ _)
  have hconstant : ∑ _ : Orbit p, (3 : ℕ) = 3 * Nat.card (Orbit p) := by
    simp [Nat.card_eq_fintype_card, Nat.mul_comm]
  constructor
  · rw [← hconstant, Nat.card_eq_fintype_card, ← hsum]
    exact Finset.sum_le_sum fun q _ => hmin q
  intro heq
  have hevery (q : Orbit p) : (fiber q).card = 3 := by
    by_contra hn
    have hlt : ∑ _ : Orbit p, (3 : ℕ) < ∑ q, (fiber q).card :=
      Finset.sum_lt_sum (fun r _ => hmin r) ⟨q, mem_univ _, lt_of_le_of_ne (hmin q) (Ne.symm hn)⟩
    rw [hconstant, hsum, ← Nat.card_eq_fintype_card, heq] at hlt
    exact (lt_irrefl _) hlt
  have htri {d : α} {q : Orbit p} (hd : orbitOf p d = q) : tri d = fiber q := by
    apply Finset.eq_of_subset_of_card_le (hsub hd)
    rw [hcard, hevery]
  constructor
  · intro d
    have hd : p (p (p d)) ∈ tri d := by rw [htri rfl]; simp [fiber]
    simp only [tri, mem_insert, mem_singleton] at hd
    rcases hd with h | h | h
    · exact h
    · exact (h2 d (p.injective h)).elim
    · exact (h1 d (p.injective (p.injective h))).elim
  intro I hI
  let _ : Fintype {a // I a} := Fintype.ofFinite _
  let S : Finset α := univ.filter I
  have hS : Fintype.card {a // I a} = S.card := Fintype.card_of_subtype S (by simp [S])
  rw [Nat.card_eq_fintype_card, hS,
    Finset.card_eq_sum_card_fiberwise (f := orbitOf p) (t := univ) (fun _ _ => mem_univ _)]
  apply Finset.dvd_sum
  intro q _
  obtain ⟨d, hd⟩ := Quotient.exists_rep q
  change orbitOf p d = q at hd
  have hf : S.filter (fun a => orbitOf p a = q) = (fiber q).filter I := by
    ext a
    simp [S, fiber, and_comm]
  rw [hf, ← htri hd]
  by_cases h : I d
  · have h' : (tri d).filter I = tri d := by
      apply Finset.filter_eq_self.mpr
      intro a ha
      simp only [tri, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simpa only [hI] using h
    rw [h', hcard]
  · have h' : (tri d).filter I = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro a ha
      simp only [tri, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simpa only [hI] using h
    simp [h']

end OMA.MO106746Lower


namespace OMA.MO106746Lower

/-- Two triangular layers with a matching between corresponding vertices. -/
def prismAdj (i j : Fin 6) : Prop :=
  i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)

instance : DecidableRel prismAdj := fun i j => by
  unfold prismAdj
  infer_instance

private def neighbor (i : Fin 6) (j : Fin 3) : Fin 6 :=
  (![ (![1, 2, 3] : Fin 3 → Fin 6), ![0, 2, 4], ![0, 1, 5],
       ![0, 4, 5], ![1, 3, 5], ![2, 3, 4]] : Fin 6 → Fin 3 → Fin 6) i j

private theorem neighbor_complete : ∀ i j : Fin 6, prismAdj i j →
    ∃ k : Fin 3, neighbor i k = j := by decide +kernel

private def selected (c : Fin 6 → Fin 3) : Fin 6 → Fin 6 := fun i => neighbor i (c i)

private def Good (f : Fin 6 → Fin 6) : Prop :=
  (∀ i j, f i = f j → i = j) →
  (∀ i, ∃ k : Fin 6, (f^[k.val]) 0 = i) →
  (Finset.univ.filter (fun i : Fin 6 => i.val / 3 ≠ (f i).val / 3)).card = 2

set_option maxRecDepth 8192 in
private theorem checked0 : ∀ c : Fin 5 → Fin 3, Good (selected (Fin.cases 0 c)) := by
  unfold Good
  decide +kernel

set_option maxRecDepth 8192 in
private theorem checked1 : ∀ c : Fin 5 → Fin 3, Good (selected (Fin.cases 1 c)) := by
  unfold Good
  decide +kernel

set_option maxRecDepth 8192 in
private theorem checked2 : ∀ c : Fin 5 → Fin 3, Good (selected (Fin.cases 2 c)) := by
  unfold Good
  decide +kernel

private theorem all_prism_cycles (c : Fin 6 → Fin 3) : Good (selected c) := by
  have hc : Fin.cases (c 0) (fun i => c i.succ) = c := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [← hc]
  generalize he : c 0 = first
  fin_cases first
  · exact checked0 _
  · exact checked1 _
  · exact checked2 _

private theorem pow_eq_iterate (p : Equiv.Perm (Fin 6)) (k : ℕ) (i : Fin 6) :
    (p ^ k) i = ((p : Fin 6 → Fin 6)^[k]) i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

/-- A Hamiltonian cycle in the triangular prism traverses exactly two matching edges. -/
theorem prism_cross_card (p : Equiv.Perm (Fin 6))
    (hcycle : ∀ i, ∃ k : Fin 6, (p ^ k.val) 0 = i)
    (hlinks : ∀ i, prismAdj i (p i)) :
    (Finset.univ.filter (fun i : Fin 6 => i.val / 3 ≠ (p i).val / 3)).card = 2 := by
  choose c hc using fun i => neighbor_complete i (p i) (hlinks i)
  have he : selected c = p := funext hc
  have ht := all_prism_cycles c
  rw [he] at ht
  exact ht (fun _ _ h => p.injective h) (fun i => by simpa only [pow_eq_iterate] using hcycle i)

end OMA.MO106746Lower


namespace OMA.MO106746Lower

open OMA.S_mo_106746
open OMA.MO106746Upper (vertexAt vertexEquiv card_vertices card_darts)
open SimpleGraph

private abbrev J := johnson 5 2
private abbrev D := J.Dart

local instance decidableAdjJ : DecidableRel J.Adj := fun a b => by
  change Decidable (a ≠ b ∧ (a.val ∩ b.val).card + 1 = 2)
  infer_instance

private def links : Fin 10 → Fin 6 → Fin 10 := ![
  ![1, 2, 3, 4, 5, 6], ![0, 2, 3, 4, 7, 8], ![0, 1, 3, 5, 7, 9],
  ![0, 1, 2, 6, 8, 9], ![0, 5, 6, 1, 7, 8], ![0, 4, 6, 2, 7, 9],
  ![0, 4, 5, 3, 8, 9], ![1, 4, 8, 2, 5, 9], ![1, 4, 7, 3, 6, 9],
  ![2, 5, 7, 3, 6, 8]]

private theorem link_adj : ∀ v i, J.Adj (vertexAt v) (vertexAt (links v i)) := by decide +kernel

private theorem links_injective : ∀ v i j, links v i = links v j → i = j := by decide +kernel

private theorem links_all : ∀ v w, J.Adj (vertexAt v) (vertexAt w) → ∃ i, links v i = w := by
  decide +kernel

private theorem link_pair : ∀ v i j,
    J.Adj (vertexAt (links v i)) (vertexAt (links v j)) ↔
      (i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)) := by
  decide +kernel

private theorem link_cross : ∀ v i j,
    (((vertexAt (links v i)).val ∩ (vertexAt v).val ∩ (vertexAt (links v j)).val).card = 0) ↔
      i.val / 3 ≠ j.val / 3 := by
  decide +kernel

private abbrev Out (v : Fin 10) := {d : D // d.fst = vertexAt v}

private def outAt (v : Fin 10) (i : Fin 6) : Out v :=
  ⟨⟨(vertexAt v, vertexAt (links v i)), link_adj v i⟩, rfl⟩

private noncomputable def outEquiv (v : Fin 10) : Fin 6 ≃ Out v :=
  Equiv.ofBijective (outAt v) (by
    constructor
    · intro i j h
      apply links_injective v i j
      exact vertexEquiv.injective (congrArg (fun d : Out v => d.val.snd) h)
    · intro d
      obtain ⟨w, hw⟩ := vertexEquiv.surjective d.val.snd
      change vertexAt w = d.val.snd at hw
      have h : J.Adj (vertexAt v) (vertexAt w) := by
        rw [← d.property, hw]
        exact d.val.adj
      obtain ⟨i, hi⟩ := links_all v w h
      refine ⟨i, Subtype.ext (Dart.ext _ _ (Prod.ext d.property.symm ?_))⟩
      change vertexAt (links v i) = d.val.snd
      simpa only [hi] using hw)

private theorem rot_source {r : Equiv.Perm D} (hr : isRotation J r) (d : D) :
    (r d).fst = d.fst :=
  (hr (r d) d).1 (Equiv.Perm.SameCycle.refl r d).apply_left

private abbrev face (r : Equiv.Perm D) : Equiv.Perm D := r * reverseDart J

private theorem face_source {r : Equiv.Perm D} (hr : isRotation J r) (d : D) :
    (face r d).fst = d.snd := rot_source hr d.symm

private theorem rotation_ne_self {r : Equiv.Perm D} (hr : isRotation J r) (d : D) :
    r d ≠ d := by
  intro he
  obtain ⟨v, hv⟩ := vertexEquiv.surjective d.fst
  have same (i : Fin 6) : d = (outAt v i).val := by
    exact ((hr d (outAt v i).val).2 hv.symm).eq_of_left he
  have ht := (same 0).symm.trans (same 1)
  have hf : (0 : Fin 6) = 1 := (outEquiv v).injective (Subtype.ext ht)
  exact (by decide : (0 : Fin 6) ≠ 1) hf

private theorem face_ne_self {r : Equiv.Perm D} (hr : isRotation J r) (d : D) :
    face r d ≠ d := by
  intro he
  have hs := face_source hr d
  rw [he] at hs
  exact d.fst_ne_snd hs

private theorem face_ne_two {r : Equiv.Perm D} (hr : isRotation J r) (d : D) :
    face r (face r d) ≠ d := by
  intro he
  have hfst := face_source hr d
  have hsnd := face_source hr (face r d)
  rw [he] at hsnd
  have ht : face r d = d.symm := Dart.ext _ _ (Prod.ext hfst hsnd.symm)
  exact rotation_ne_self hr d.symm ht

private theorem corner_adj {r : Equiv.Perm D} (hr : isRotation J r)
    (cube : ∀ d, face r (face r (face r d)) = d) (d : D) : J.Adj d.snd (r d).snd := by
  have h₀ : face r d.symm = r d := by change r d.symm.symm = r d; rw [Dart.symm_symm]
  have ha := face_source hr (face r d.symm)
  rw [h₀] at ha
  have hb := face_source hr (face r (face r d.symm))
  rw [cube, h₀] at hb
  have hc := (face r (r d)).adj.symm
  have hd : d.symm.fst = d.snd := rfl
  simpa only [ha, ← hb, hd] using hc

private def crosses (r : Equiv.Perm D) (d : D) : Prop :=
  (d.snd.val ∩ d.fst.val ∩ (r d).snd.val).card = 0

private theorem in_out_fiber {r : Equiv.Perm D} (hr : isRotation J r) (v : Fin 10) (d : D) :
    (r d).fst = vertexAt v ↔ d.fst = vertexAt v := by rw [rot_source hr]

private theorem count_at_vertex {r : Equiv.Perm D} (hr : isRotation J r)
    (cube : ∀ d, face r (face r (face r d)) = d) (v : Fin 10) :
    Nat.card {d : Out v // crosses r d.val} = 2 := by
  classical
  let e := outEquiv v
  let sub := r.subtypePerm (p := fun d : D => d.fst = vertexAt v) (in_out_fiber hr v)
  let q := e.symm.permCongrHom sub
  have apply_eq (i : Fin 6) : e (q i) = sub (e i) := by
    change e (e.symm (sub (e i))) = _
    exact e.apply_symm_apply _
  have one_cycle (i j : Fin 6) : q.SameCycle i j := by
    have hs : sub.SameCycle (e i) (e j) := by
      apply Equiv.Perm.sameCycle_subtypePerm.mpr
      exact (hr (e i).val (e j).val).2 ((e i).property.trans (e j).property.symm)
    obtain ⟨z, hz⟩ := hs
    use z
    rw [show q ^ z = e.symm.permCongrHom (sub ^ z) from (map_zpow _ _ _).symm]
    change e.symm ((sub ^ z) (e i)) = j
    rw [hz, e.symm_apply_apply]
  have visited (i : Fin 6) : ∃ k : Fin 6, (q ^ k.val) 0 = i := by
    have hcycle : q.IsCycleOn (Finset.univ : Finset (Fin 6)) := by
      refine ⟨?_, fun x _ y _ => one_cycle x y⟩
      rw [Finset.coe_univ]
      exact q.bijective.bijOn_univ
    obtain ⟨k, hk, hki⟩ := hcycle.exists_pow_eq (Finset.mem_univ (0 : Fin 6)) (Finset.mem_univ i)
    exact ⟨⟨k, by simpa using hk⟩, hki⟩
  have hside (i : Fin 6) : (r (outAt v i).val).snd = vertexAt (links v (q i)) := by
    exact (congrArg (fun d : Out v => d.val.snd) (apply_eq i)).symm
  have hlinks (i : Fin 6) : prismAdj i (q i) := by
    unfold prismAdj
    apply (link_pair v i (q i)).mp
    have h := corner_adj hr cube (outAt v i).val
    rw [hside] at h
    exact h
  have hequiv : {i : Fin 6 // i.val / 3 ≠ (q i).val / 3} ≃ {d : Out v // crosses r d.val} := by
    apply e.subtypeEquiv
    intro i
    change _ ↔ crosses r (outAt v i).val
    rw [crosses, hside]
    exact (link_cross v i (q i)).symm
  rw [← Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact prism_cross_card q visited hlinks

private theorem cross_card {r : Equiv.Perm D} (hr : isRotation J r)
    (cube : ∀ d, face r (face r (face r d)) = d) : Nat.card {d : D // crosses r d} = 20 := by
  let s : {d : D // crosses r d} → Fin 10 := fun d => vertexEquiv.symm d.val.fst
  have equiv (v : Fin 10) : {d : {d : D // crosses r d} // s d = v} ≃
      {d : Out v // crosses r d.val} :=
    { toFun := fun d => ⟨⟨d.val.val, vertexEquiv.symm_apply_eq.mp d.property⟩, d.val.property⟩
      invFun := fun d => ⟨⟨d.val.val, d.property⟩, vertexEquiv.symm_apply_eq.mpr d.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv s), Nat.card_sigma]
  simp [Nat.card_congr (equiv _), count_at_vertex hr cube]

private def triangularType (r : Equiv.Perm D) (d : D) : Prop := crosses r d.symm

private theorem triangular_invariant {r : Equiv.Perm D} (hr : isRotation J r)
    (cube : ∀ d, face r (face r (face r d)) = d) (d : D) :
    triangularType r (face r d) ↔ triangularType r d := by
  change (((face r d).fst.val ∩ (face r d).snd.val ∩ (face r (face r d)).snd.val).card = 0) ↔
    ((d.fst.val ∩ d.snd.val ∩ (face r d).snd.val).card = 0)
  have hb := face_source hr (face r (face r d))
  rw [cube] at hb
  rw [face_source hr d, ← hb]
  have eq : d.snd.val ∩ (face r d).snd.val ∩ d.fst.val =
      d.fst.val ∩ d.snd.val ∩ (face r d).snd.val := by
    ext t
    simp [and_left_comm, and_comm]
  rw [eq]

theorem realizing_genus_ge_two {g : ℕ} (r : Equiv.Perm D) (hr : isRotation J r)
    (he : 2 + Nat.card D / 2 = 2 * g + Nat.card (Vertex 5 2) + faces J r) : 2 ≤ g := by
  have h := count_triangle_orbits (face r) (face_ne_self hr) (face_ne_two hr)
  change 3 * faces J r ≤ Nat.card D ∧ _ at h
  rw [card_darts] at h he
  rw [card_vertices] at he
  by_contra hn
  have ht : 3 * faces J r = 60 := by omega
  obtain ⟨cube, hdvd⟩ := h.2 ht
  have htype := hdvd (triangularType r) (triangular_invariant hr cube)
  have hreindex : Nat.card {d : D // triangularType r d} = Nat.card {d : D // crosses r d} :=
    Nat.card_congr ((reverseDart J).subtypeEquiv fun _ => Iff.rfl)
  rw [hreindex, cross_card hr cube] at htype
  omega

end OMA.MO106746Lower

open OMA.S_mo_106746 OMA.MO106746Upper OMA.MO106746Lower in
theorem OMA.solution : OMA.R_mo_106746_R1.H1 := by
  change orientableGenus (johnson 5 2) = 2
  unfold orientableGenus
  rw [if_neg (by rw [OMA.MO106746Upper.card_darts]; decide)]
  have hg : (2 : ℕ) ∈ {g : ℕ | ∃ r : Equiv.Perm (johnson 5 2).Dart,
      isRotation (johnson 5 2) r ∧
      2 + Nat.card (johnson 5 2).Dart / 2 = 2 * g + Nat.card (Vertex 5 2) +
        faces (johnson 5 2) r} := by
    refine ⟨rotation, rotation_isRotation, ?_⟩
    rw [card_darts, card_vertices, rotation_faces] <;> decide
  apply le_antisymm (csInf_le' hg)
  apply le_csInf ⟨2, hg⟩
  rintro g ⟨r, hr, hEuler⟩
  exact realizing_genus_ge_two r hr hEuler
