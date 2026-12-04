import OMAStatements.S_mo_240470

namespace OMA.X_mo_240470

open MulAction

theorem abelian_action_bound {H X : Type*} [Group H] [MulAction H X] [Finite X]
    (comm : ∀ g h : H, g * h = h * g)
    (faithful : ∀ g h : H, (∀ x : X, g • x = h • x) → g = h) :
    Nat.card H ≤ 2 ^ Nat.card X := by
  classical
  let Q := Quotient (orbitRel H X)
  let cls : X → Q := Quotient.mk (orbitRel H X)
  let encode (g : H) : Set X := Set.range fun q : Q => g • q.out
  have same_class (g : H) (x : X) : cls (g • x) = cls x :=
    Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩)
  have out_class (q : Q) : cls q.out = q := Quotient.out_eq q
  have hinj : Function.Injective encode := by
    intro g h hset
    have hrep (q : Q) : g • q.out = h • q.out := by
      have hg : g • q.out ∈ encode g := ⟨q, rfl⟩
      rw [hset] at hg
      obtain ⟨r, hr⟩ := hg
      have hq : r = q := by
        simpa only [same_class, out_class] using congrArg cls hr
      exact (hq ▸ hr).symm
    apply faithful g h
    intro x
    obtain ⟨k, hk⟩ : ∃ k : H, k • (cls x).out = x :=
      (orbitRel_apply.mp (Quotient.exact (out_class (cls x)).symm))
    rw [← hk, ← mul_smul, comm g k, mul_smul, hrep, ← mul_smul, comm k h, mul_smul]
  let _ : Fintype X := Fintype.ofFinite X
  calc
    Nat.card H ≤ Nat.card (Set X) := Nat.card_le_card_of_injective encode hinj
    _ = 2 ^ Nat.card X := by simp [Nat.card_eq_fintype_card, Fintype.card_set]

theorem bound (m n : ℕ) (hmn : m < n) (G : Subgroup (Equiv.Perm (Fin n)))
    (comm : ∀ (a : Fin m ↪ Fin n) (g h : G),
      (∀ i, g.val (a i) = a i) → (∀ i, h.val (a i) = a i) → g * h = h * g) :
    Nat.card G ≤ n ^ m * 2 ^ (n - m) := by
  classical
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn.le
  let B : Set (Fin n) := Set.range e
  let H := fixingSubgroup G B
  let X := SubMulAction.ofFixingSubgroup G B
  have hstab : stabilizer G e = H := by
    ext g
    rw [mem_stabilizer_iff, mem_fixingSubgroup_iff]
    constructor
    · intro he x hx
      obtain ⟨i, rfl⟩ := hx
      exact congrArg (fun f : Fin m ↪ Fin n => f i) he
    · intro hf
      apply Function.Embedding.ext
      intro i
      exact hf (e i) ⟨i, rfl⟩
  have hfix (g : H) (x : Fin n) (hx : x ∈ B) : g.val.val x = x :=
    (mem_fixingSubgroup_iff G).mp g.prop x hx
  have hcomm (g h : H) : g * h = h * g := by
    apply Subtype.ext
    exact comm e g.val h.val (fun i => hfix g (e i) ⟨i, rfl⟩)
      (fun i => hfix h (e i) ⟨i, rfl⟩)
  have hfaith (g h : H) (heq : ∀ x : X, g • x = h • x) : g = h := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ B
    · exact (hfix g x hx).trans (hfix h x hx).symm
    · exact congrArg (fun y : X => (y : Fin n)) (heq ⟨x, hx⟩)
  have hX : Nat.card X = n - m := by
    change Nat.card (↥Bᶜ) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Fintype.card_fin]
    rw [← Fintype.card_congr e.toEquivRange, Fintype.card_fin]
  have hH : Nat.card H ≤ 2 ^ (n - m) := by
    rw [← hX]
    exact abelian_action_bound hcomm hfaith
  have horbit : Nat.card (orbit G e) ≤ n ^ m := by
    rw [show n ^ m = Nat.card (Fin m → Fin n) by simp]
    apply Nat.card_le_card_of_injective (fun z : orbit G e => ⇑z.val)
    intro a b hab
    exact Subtype.ext (Function.Embedding.ext fun i => congrFun hab i)
  have hcard : Nat.card G = Nat.card (orbit G e) * Nat.card H := by
    rw [← hstab, ← Nat.card_prod]
    exact (Nat.card_congr (orbitProdStabilizerEquivGroup G e)).symm
  rw [hcard]
  exact Nat.mul_le_mul horbit hH

end OMA.X_mo_240470

theorem OMA.solution : type_of% @OMA.S_mo_240470.main := by
  exact OMA.X_mo_240470.bound
