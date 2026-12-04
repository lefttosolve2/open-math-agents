import OMAStatements.S_mo_467929
import Mathlib

/-!
The equivalence sends a coherent tuple `u` to the masks given by its columns together with
the permutations `u i`; the inverse forgets the masks (they are recovered as the columns).
Counting both sides gives the closed sum. For the divisibility, each `matchCard A i t` is
divisible by `automs A i`: the automorphisms of card `i` form a subgroup `H`, and the set of
inverses of matching permutations is a union of left cosets of `H`, so its size is a multiple
of the size of `H` (`QuotientGroup.card_preimage_mk`).
-/

open OMA.S_mo_467929 in
theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  intro n _ A
  have hcol : ∀ (s : Fiberwise A) (e : EdgePos n),
      column A (fun i => (s.2 i).1) e = (s.1 e).1 := by
    intro s e
    ext i
    simp only [column, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((s.2 i).2 e).symm
  have key2 : ∀ (t1 t2 : EdgePos n → Mask n), t1 = t2 →
      ∀ (q1 : ∀ i : Vertex n, {p : Lab n // ∀ e, (i ∈ (t1 e).val ↔ entry A i p e = true)})
        (q2 : ∀ i : Vertex n, {p : Lab n // ∀ e, (i ∈ (t2 e).val ↔ entry A i p e = true)}),
      (∀ i, (q1 i).1 = (q2 i).1) → (⟨t1, q1⟩ : Fiberwise A) = ⟨t2, q2⟩ := by
    intro t1 t2 h
    subst h
    intro q1 q2 hq
    have h2 : q1 = q2 := funext fun i => Subtype.ext (hq i)
    rw [h2]
  let E : Coherent A ≃ Fiberwise A :=
    { toFun := fun u => ⟨fun e => ⟨column A u.1 e, u.2 e⟩, fun i => ⟨u.1 i, fun e => by
          simp only [column, Finset.mem_filter, Finset.mem_univ, true_and]⟩⟩
      invFun := fun s => ⟨fun i => (s.2 i).1, fun e => by rw [hcol s e]; exact (s.1 e).2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨t, ps⟩
        exact key2 _ _ (funext fun e => Subtype.ext (hcol ⟨t, ps⟩ e)) _ _ fun _ => rfl }
  have hcard : ∀ {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p],
      Nat.card {x // p x} = (Finset.univ.filter p).card := by
    intro α _ p _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcount : countCoherent A = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
    calc countCoherent A = Nat.card (Coherent A) :=
          (hcard (fun u : Vertex n → Lab n => ∀ e, allowed n (column A u e))).symm
      _ = Nat.card (Fiberwise A) := Nat.card_congr E
      _ = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
        rw [Nat.card_sigma]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Nat.card_pi]
        refine Finset.prod_congr rfl fun i _ => ?_
        exact hcard (fun p : Lab n => ∀ e, (i ∈ (t e).val ↔ entry A i p e = true))
  have key : ∀ (H : Subgroup (Lab n)) (S : Set (Lab n)),
      (∀ q ∈ S, ∀ h ∈ H, q * h ∈ S) → Nat.card H ∣ Nat.card S := by
    intro H S hS
    have hc := QuotientGroup.card_preimage_mk H (QuotientGroup.mk '' S)
    have hpre : (QuotientGroup.mk ⁻¹' (QuotientGroup.mk '' S : Set (Lab n ⧸ H)) : Set (Lab n))
        = S := by
      ext a
      constructor
      · rintro ⟨q, hq, hqa⟩
        have h1 : q⁻¹ * a ∈ H := QuotientGroup.eq.mp hqa
        have h2 := hS q hq _ h1
        rwa [mul_inv_cancel_left] at h2
      · intro ha
        exact ⟨a, ha, rfl⟩
    rw [hpre] at hc
    rw [hc]
    exact dvd_mul_right _ _
  have hdiv : ∀ i t, automs A i ∣ matchCard A i t := by
    intro i t
    let H : Subgroup (Lab n) :=
      { carrier := {σ | ∀ x y, A i (σ x) (σ y) = A i x y}
        mul_mem' := by
          intro a b ha hb x y
          have ha' : ∀ x y, A i (a x) (a y) = A i x y := ha
          have hb' : ∀ x y, A i (b x) (b y) = A i x y := hb
          exact (ha' (b x) (b y)).trans (hb' x y)
        one_mem' := fun _ _ => rfl
        inv_mem' := by
          intro a ha x y
          have ha' : ∀ x y, A i (a x) (a y) = A i x y := ha
          have h1 := ha' (a⁻¹ x) (a⁻¹ y)
          have hx : ∀ z, a (a⁻¹ z) = z := fun z => a.apply_symm_apply z
          rw [hx, hx] at h1
          exact h1.symm }
    let S : Set (Lab n) := {q | ∀ e, (i ∈ (t e).val ↔ entry A i q⁻¹ e = true)}
    have hS : ∀ q ∈ S, ∀ h ∈ H, q * h ∈ S := by
      intro q hq h hh
      have hq' : ∀ e, (i ∈ (t e).val ↔ entry A i q⁻¹ e = true) := hq
      have hh' : ∀ x y, A i (h⁻¹ x) (h⁻¹ y) = A i x y := H.inv_mem hh
      show ∀ e, (i ∈ (t e).val ↔ entry A i (q * h)⁻¹ e = true)
      intro e
      have h3 : entry A i (q * h)⁻¹ e = entry A i q⁻¹ e := by
        simp only [entry, mul_inv_rev, Equiv.Perm.mul_apply, hh']
      rw [h3]
      exact hq' e
    have e1 : Nat.card H = automs A i := by
      change Nat.card {p : Lab n // ∀ x y, A i (p x) (p y) = A i x y} = _
      exact hcard (fun p : Lab n => ∀ x y, A i (p x) (p y) = A i x y)
    have e2 : Nat.card {p : Lab n // ∀ e, (i ∈ (t e).val ↔ entry A i p e = true)}
        = Nat.card S :=
      Nat.card_congr (Equiv.subtypeEquiv (Equiv.inv (Lab n)) fun a => by
        show (∀ e, (i ∈ (t e).val ↔ entry A i a e = true)) ↔
          ∀ e, (i ∈ (t e).val ↔ entry A i a⁻¹⁻¹ e = true)
        rw [inv_inv])
    have e3 : matchCard A i t = Nat.card S := by
      rw [← e2]
      exact (hcard (fun p : Lab n => ∀ e, (i ∈ (t e).val ↔ entry A i p e = true))).symm
    rw [← e1, e3]
    exact key H S hS
  refine ⟨⟨E⟩, hcount, ?_⟩
  rw [hcount]
  exact Finset.dvd_sum fun t _ => Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hdiv i t
