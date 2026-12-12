import OMAStatements.S_mo_471241
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_471241

theorem x_linComb_append {k A : Type} [CommRing A] (smul : k → A → A) :
    ∀ (l₁ l₂ : List (k × A)), linComb smul (l₁ ++ l₂) = linComb smul l₁ + linComb smul l₂
  | [], l₂ => by simp [linComb]
  | (c, v) :: rest, l₂ => by
    simp only [List.cons_append, linComb]
    rw [x_linComb_append smul rest l₂, add_assoc]

theorem x_inSpan_add {k A : Type} [CommRing A] (smul : k → A → A) (B₁ B₂ : List A) (x y : A)
    (hx : inSpan smul B₁ x) (hy : inSpan smul B₂ y) : inSpan smul (B₁ ++ B₂) (x + y) := by
  obtain ⟨c1, h1, e1⟩ := hx
  obtain ⟨c2, h2, e2⟩ := hy
  refine ⟨c1 ++ c2, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact List.mem_append_left _ (h1 p hp)
    · exact List.mem_append_right _ (h2 p hp)
  · rw [x_linComb_append, e1, e2]

/-- concatenation of `B j` for `j` from `i` to `i + m - 1`. -/
def x_cat {A : Type} (B : Nat → List A) (i : Nat) : Nat → List A
  | 0 => []
  | m + 1 => B i ++ x_cat B (i + 1) m

theorem x_cat_len {A : Type} (B : Nat → List A) : ∀ (m i acc : Nat),
    (List.range' i m).foldl (fun acc j => acc + (B j).length) acc = acc + (x_cat B i m).length
  | 0, i, acc => by simp [x_cat]
  | m + 1, i, acc => by
    rw [List.range'_succ, List.foldl_cons, x_cat_len B m (i + 1), x_cat, List.length_append]
    ring

theorem x_part3 (k A : Type) [CommRing A] (smul : k → A → A)
    (n : Nat) (V : Nat → A → Prop) (B : Nat → List A)
    (_hV : ∀ j a, V (j + 1) a → V j a) (h0 : ∀ a, V n a → a = 0)
    (hs : ∀ j a, V j a → ∃ b, inSpan smul (B j) b ∧ V (j + 1) (a - b)) :
    ∃ Btot : List A,
        (∀ a, V 0 a → inSpan smul Btot a) ∧
        Btot.length = (List.range n).foldl (fun acc j => acc + (B j).length) 0 := by
  refine ⟨x_cat B 0 n, ?_, ?_⟩
  · have key : ∀ m i, i + m = n → ∀ a, V i a → inSpan smul (x_cat B i m) a := by
      intro m
      induction m with
      | zero =>
        intro i hi a ha
        simp only [add_zero] at hi
        subst hi
        rw [h0 a ha]
        exact ⟨[], by simp, rfl⟩
      | succ m ih =>
        intro i hi a ha
        obtain ⟨b, hb, hab⟩ := hs i a ha
        have := ih (i + 1) (by omega) (a - b) hab
        have h2 := x_inSpan_add smul _ _ _ _ hb this
        rw [add_sub_cancel] at h2
        exact h2
    exact key n 0 (by simp)
  · rw [List.range_eq_range', x_cat_len]
    simp

theorem x_part4 (k : Type) [CommRing k] (h1 : (1 : k) ≠ 0) (B : List (BoundedPoly k)) :
    ∃ D : Nat, ∀ cs : List (k × (Nat → k)),
      (∀ p ∈ cs, ∃ q ∈ B, p.2 = q.coeff) → polyLinComb cs D ≠ monomial D D := by
  refine ⟨(B.map BoundedPoly.deg).sum + 1, ?_⟩
  intro cs hcs
  have hz : ∀ cs : List (k × (Nat → k)), (∀ p ∈ cs, ∃ q ∈ B, p.2 = q.coeff) →
      polyLinComb cs ((B.map BoundedPoly.deg).sum + 1) = 0 := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro h
      obtain ⟨c, f⟩ := p
      obtain ⟨q, hq, hf⟩ := h (c, f) List.mem_cons_self
      simp only at hf
      have hle : q.deg ≤ (B.map BoundedPoly.deg).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hq)
      simp only [polyLinComb]
      rw [ih (fun p hp => h p (List.mem_cons_of_mem _ hp)), hf, q.vanish _ (by omega)]
      simp
  rw [hz cs hcs]
  simp [monomial]
  exact h1.symm

theorem x_part2 (k : Type) [CommRing k] :
    (∀ z : QuadExt k, quadConj (quadConj z) = z) ∧
      (∀ z w : QuadExt k, quadConj (quadAdd z w) = quadAdd (quadConj z) (quadConj w)) ∧
      (∀ z w : QuadExt k, quadConj (quadMul z w) = quadMul (quadConj z) (quadConj w)) ∧
      (quadConj ((0 : k), (0 : k)) = (0, 0)) ∧
      ((2 : k) ≠ 0 → quadConj ((0 : k), (1 : k)) ≠ (0, 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z; simp [quadConj]
  · intro z w; simp [quadConj, quadAdd]; ring
  · intro z w; simp only [quadConj, quadMul, Prod.mk.injEq]; constructor <;> ring
  · simp [quadConj]
  · intro h2 h
    simp only [quadConj, Prod.mk.injEq] at h
    apply h2
    have := h.2
    calc (2 : k) = 1 - (-1) := by ring
      _ = 0 := by rw [this]; ring

theorem x_act_sub {G A : Type} [Group G] [CommRing A] (α : RingAction G A) (g : G) (x y : A) :
    α.act g (x - y) = α.act g x - α.act g y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, α.act_add, α.act_neg]

theorem x_infAction_mk {G A : Type} [Group G] [CommRing A] {α : RingAction G A}
    (F : InvIdealFiltration α) (n : Nat) (g : G) (a : A) :
    infAction F n g (toQuot (F.ideal n) a) = toQuot (F.ideal n) (α.act g a) := rfl

theorem x_ideal_sub {A : Type} [CommRing A] (I : RingIdeal A) {x y : A} (hx : I.mem x)
    (hy : I.mem y) : I.mem (x - y) := by
  rw [sub_eq_add_neg]; exact I.add_mem hx (I.neg_mem hy)

theorem x_ideal_mono {G A : Type} [Group G] [CommRing A] {α : RingAction G A}
    (F : InvIdealFiltration α) : ∀ (m n : Nat), m ≤ n → ∀ a, (F.ideal n).mem a → (F.ideal m).mem a := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => intro a h; exact h
  | succ n _ ih => intro a h; exact ih a (F.antitone n a h)

theorem x_act_inv {G A : Type} [Group G] [CommRing A] (α : RingAction G A) (g : G) (a : A) :
    α.act g⁻¹ (α.act g a) = a := by
  rw [← α.act_mul, inv_mul_cancel, α.act_one]

theorem x_part1 (G A : Type) [Group G] [CommRing A] (α : RingAction G A) (F : InvIdealFiltration α) :
      (∀ n q, infAction F n 1 q = q) ∧
      (∀ n g h q, infAction F n (g * h) q = infAction F n g (infAction F n h q)) ∧
      (∀ n g, infKer F (n + 1) g → infKer F n g) ∧
      (∀ n, infKer F n 1) ∧
      (∀ n g h, infKer F n g → infKer F n h → infKer F n (g * h)) ∧
      (∀ n g, infKer F n g → infKer F n g⁻¹) ∧
      (∀ n g h, infKer F n h → infKer F n (g * h * g⁻¹)) ∧
      ((∀ a : A, (∀ n, (F.ideal n).mem a) → a = 0) →
        ∀ g : G, (∀ n, infKer F n g) ↔ (∀ a : A, α.act g a = a)) ∧
      ((∀ a : A, (∀ n, (F.ideal n).mem a) → a = 0) →
        (∀ g : G, (∀ a : A, α.act g a = a) → g = 1) →
        ∀ N : Nat, (∀ m, N ≤ m → ∀ g, infKer F N g → infKer F m g) →
        ∀ g₁ g₂ : G, (∀ q : RingQuot (F.ideal N), infAction F N g₁ q = infAction F N g₂ q) →
          g₁ = g₂) := by
  have hsub0 : ∀ (I : RingIdeal A) (x : A), I.mem (x - x) := by
    intro I x; rw [sub_self]; exact I.zero_mem
  have hneg : ∀ (I : RingIdeal A) (x y : A), I.mem (x - y) → I.mem (y - x) := by
    intro I x y h; have := I.neg_mem h; rwa [neg_sub] at this
  have hex : ∀ (I : RingIdeal A) (x y : A), toQuot I x = toQuot I y → I.mem (x - y) := by
    intro I x y h
    have e := Quot.eqvGen_exact h
    clear h
    induction e with
    | rel a b r => exact r
    | refl a => exact hsub0 I a
    | symm a b _ ih => exact hneg I _ _ ih
    | trans a b c _ _ ih1 ih2 =>
      have := I.add_mem ih1 ih2
      rwa [sub_add_sub_cancel] at this
  have hc : (∀ a : A, (∀ n, (F.ideal n).mem a) → a = 0) →
      ∀ g : G, (∀ n, infKer F n g) ↔ (∀ a : A, α.act g a = a) := by
    intro hK g
    constructor
    · intro h a
      exact sub_eq_zero.1 (hK _ (fun n => h n a))
    · intro h n a
      rw [h a]; exact hsub0 _ a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hc, ?_⟩
  · intro n q
    induction q using Quot.ind with
    | mk a => exact congrArg (toQuot (F.ideal n)) (α.act_one a)
  · intro n g h q
    induction q using Quot.ind with
    | mk a => exact congrArg (toQuot (F.ideal n)) (α.act_mul g h a)
  · intro n g h a
    exact F.antitone n _ (h a)
  · intro n a
    rw [α.act_one]; exact hsub0 _ a
  · intro n g h hg hh a
    have := (F.ideal n).add_mem (hg (α.act h a)) (hh a)
    rwa [sub_add_sub_cancel, ← α.act_mul] at this
  · intro n g hg a
    have := hg (α.act g⁻¹ a)
    rw [← α.act_mul, mul_inv_cancel, α.act_one] at this
    exact hneg _ _ _ this
  · intro n g h hh a
    have := F.invariant n g _ (hh (α.act g⁻¹ a))
    have e1 : α.act g (α.act g⁻¹ a) = a := by rw [← α.act_mul, mul_inv_cancel, α.act_one]
    rw [x_act_sub, e1] at this
    rwa [α.act_mul, α.act_mul]
  · intro hK hF N hstab g₁ g₂ heq
    have hN : infKer F N (g₂⁻¹ * g₁) := by
      intro a
      have h1 := hex _ _ _ (heq (toQuot _ a))
      have h2 := F.invariant N g₂⁻¹ _ h1
      rw [x_act_sub, x_act_inv] at h2
      rwa [α.act_mul]
    have hall : ∀ n, infKer F n (g₂⁻¹ * g₁) := by
      intro n a
      rcases le_total N n with h | h
      · exact hstab n h _ hN a
      · exact x_ideal_mono F n N h _ (hN a)
    have h1 := hF _ ((hc hK _).1 hall)
    rw [inv_mul_eq_one] at h1
    exact h1.symm

end OMA.S_mo_471241

theorem OMA.solution : type_of% @OMA.S_mo_471241.main :=
  ⟨OMA.S_mo_471241.x_part1, OMA.S_mo_471241.x_part2, OMA.S_mo_471241.x_part3, ⟨fun _ _ _ _ α g a h => by
    show α.act g a = 0
    rw [show a = 0 from h]; exact α.act_zero g, OMA.S_mo_471241.x_part4⟩⟩
