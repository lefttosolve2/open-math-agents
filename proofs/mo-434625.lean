import OMAStatements.S_mo_434625
import Mathlib

/-!
# Proof of MathOverflow 434625

We prove that if two permutations `p, q : Equiv.Perm (Fin n)` have isomorphic undirected red
and blue Hasse diagrams (cover graphs of the dominance and inversion orders) via `labels`,
then `p` and `q` are related by a global half-turn and independent reflections of blocks of a
direct-sum or skew-sum decomposition.

## Proof structure
1. **Corner-extremality characterization**: A vertex `v` is extremal (minimal or maximal) in the
   `red` order iff its `red`-cover neighborhood is connected in the `(!red)`-cover graph.
2. **Comparability reconstruction by corner deletion**: Since `0`, `n - 1`, `p⁻¹(0)`, and
   `p⁻¹(n - 1)` are bi-extremal (extremal in both orders), their images under `labels` are
   bi-extremal in `q`. Deleting a bi-extremal vertex preserves both cover graphs identically,
   yielding `same p a b ↔ same q (labels a) (labels b)` by induction on `n`.
3. **Orientation rigidity on cover components**: Once comparability graphs agree, any two
   adjacent `red`-cover edges share the same relative orientation (agreement or reversal between
   `p` and `q`), so relative orientation is constant on each connected component of the red cover
   graph and on each connected component of the blue cover graph.
4. **Block reflection assembly**: Since the red and blue comparability graphs are complements,
   at least one of the two cover graphs is connected, pinning down `halfTurn`, `skew`, the
   interval partition `B` (connected components of the other cover graph), and `reflect`.
-/

namespace OMA.P_mo_434625

open OMA.S_mo_434625

/-! ### Part 1: Basic properties of the two complementary 2D posets -/

private lemma before_irrefl {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (a : Fin n) :
    ¬ before p red a a := by
  intro h
  exact lt_irrefl a h.1

private lemma before_trans {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {a b c : Fin n}
    (hab : before p red a b) (hbc : before p red b c) : before p red a c := by
  refine ⟨lt_trans hab.1 hbc.1, ?_⟩
  cases red with
  | true => exact lt_trans hab.2 hbc.2
  | false => exact lt_trans hbc.2 hab.2

private lemma before_asymm {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {a b : Fin n}
    (h : before p red a b) : ¬ before p red b a := by
  intro h'
  exact lt_asymm h.1 h'.1

private lemma before_disjoint_not {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {a b : Fin n}
    (h1 : before p red a b) (h2 : before p (!red) a b) : False := by
  cases red with
  | true => exact lt_asymm h1.2 h2.2
  | false => exact lt_asymm h1.2 h2.2

private lemma before_disjoint_symm {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {a b : Fin n}
    (h1 : before p red a b ∨ before p red b a)
    (h2 : before p (!red) a b ∨ before p (!red) b a) : False := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact before_disjoint_not p red h1 h2
  · exact lt_asymm h1.1 h2.1
  · exact lt_asymm h1.1 h2.1
  · exact before_disjoint_not p red h1 h2

private def comp {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (a b : Fin n) : Prop :=
  before p red a b ∨ before p red b a

private lemma comp_symm {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {a b : Fin n}
    (h : comp p red a b) : comp p red b a := h.symm

private lemma comp_of_visible {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {a b : Fin n}
    (h : visible p red a b) : comp p red a b := by
  rcases h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

private lemma visible_symm {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {a b : Fin n}
    (h : visible p red a b) : visible p red b a := h.symm

private lemma visible_ne {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {a b : Fin n}
    (h : visible p red a b) : a ≠ b := by
  rcases h with h | h
  · exact ne_of_lt h.1.1
  · exact ne_of_gt h.1.1

private lemma comp_or_not_of_ne {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {a b : Fin n}
    (hne : a ≠ b) : comp p red a b ∨ comp p (!red) a b := by
  have hpne : p a ≠ p b := fun h => hne (p.injective h)
  rcases lt_or_gt_of_ne hne with hab | hba
  · rcases lt_or_gt_of_ne hpne with hpab | hpba
    · cases red
      · exact Or.inr (Or.inl ⟨hab, hpab⟩)
      · exact Or.inl (Or.inl ⟨hab, hpab⟩)
    · cases red
      · exact Or.inl (Or.inl ⟨hab, hpba⟩)
      · exact Or.inr (Or.inl ⟨hab, hpba⟩)
  · rcases lt_or_gt_of_ne hpne with hpab | hpba
    · cases red
      · exact Or.inl (Or.inr ⟨hba, hpab⟩)
      · exact Or.inr (Or.inr ⟨hba, hpab⟩)
    · cases red
      · exact Or.inr (Or.inr ⟨hba, hpba⟩)
      · exact Or.inl (Or.inr ⟨hba, hpba⟩)

private lemma not_comp_not_of_comp {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {a b : Fin n}
    (h : comp p red a b) : ¬ comp p (!red) a b :=
  fun h' => before_disjoint_symm p red h h'

private lemma exists_cover_above {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) :
    ∀ (d : ℕ) {a b : Fin n}, b.val - a.val = d → before p red a b →
      ∃ w : Fin n, cover p red a w ∧ (w = b ∨ before p red w b) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hd hab
    by_cases hcov : cover p red a b
    · exact ⟨b, hcov, Or.inl rfl⟩
    · simp only [cover, hab, true_and, not_not] at hcov
      rcases hcov with ⟨t, hat, htb⟩
      have hlt : t.val - a.val < d := by
        have h1 : a.val < t.val := hat.1
        have h2 : t.val < b.val := htb.1
        omega
      rcases ih (t.val - a.val) hlt rfl hat with ⟨w, hwcov, rfl | hwt⟩
      · exact ⟨w, hwcov, Or.inr htb⟩
      · exact ⟨w, hwcov, Or.inr (before_trans p red hwt htb)⟩

private lemma exists_cover_below {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) :
    ∀ (d : ℕ) {a b : Fin n}, b.val - a.val = d → before p red a b →
      ∃ w : Fin n, cover p red w b ∧ (w = a ∨ before p red a w) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hd hab
    by_cases hcov : cover p red a b
    · exact ⟨a, hcov, Or.inl rfl⟩
    · simp only [cover, hab, true_and, not_not] at hcov
      rcases hcov with ⟨t, hat, htb⟩
      have hlt : b.val - t.val < d := by
        have h1 : a.val < t.val := hat.1
        have h2 : t.val < b.val := htb.1
        omega
      rcases ih (b.val - t.val) hlt rfl htb with ⟨w, hwcov, rfl | htw⟩
      · exact ⟨w, hwcov, Or.inr hat⟩
      · exact ⟨w, hwcov, Or.inr (before_trans p red hat htw)⟩

private lemma reflTransGen_visible_of_before {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) :
    ∀ (d : ℕ) {a b : Fin n}, b.val - a.val = d → before p red a b →
      Relation.ReflTransGen (visible p red) a b := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hd hab
    by_cases hcov : cover p red a b
    · exact Relation.ReflTransGen.single (Or.inl hcov)
    · simp only [cover, hab, true_and, not_not] at hcov
      rcases hcov with ⟨t, hat, htb⟩
      have h1 : a.val < t.val := hat.1
      have h2 : t.val < b.val := htb.1
      have hlt1 : t.val - a.val < d := by omega
      have hlt2 : b.val - t.val < d := by omega
      exact (ih _ hlt1 rfl hat).trans (ih _ hlt2 rfl htb)

private lemma reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ x y, r x y → r y x) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hxy ih => exact Relation.ReflTransGen.head (hsym _ _ hxy) ih

private lemma reflTransGen_visible_of_comp {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool)
    {a b : Fin n} (h : comp p red a b) : Relation.ReflTransGen (visible p red) a b := by
  rcases h with hab | hba
  · exact reflTransGen_visible_of_before p red _ rfl hab
  · exact reflTransGen_symm (fun _ _ h => h.symm) (reflTransGen_visible_of_before p red _ rfl hba)

/-! ### Part 2: Corner-extremality characterization via cover neighborhoods -/

private def IsExtremal {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (v : Fin n) : Prop :=
  (∀ a : Fin n, ¬ before p red a v) ∨ (∀ b : Fin n, ¬ before p red v b)

private def NbhdConnected {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (v : Fin n) : Prop :=
  ∀ x y : Fin n, visible p red v x → visible p red v y →
    Relation.ReflTransGen
      (fun u w => visible p (!red) u w ∧ visible p red v u ∧ visible p red v w) x y

/-- Consecutive elements in the cover neighborhood of a `red`-minimal vertex form a `(!red)`-cover. -/
private lemma cover_of_consec_min {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {v x y : Fin n}
    (hmin : ∀ a, ¬ before p red a v)
    (hx : visible p red v x) (hy : visible p red v y)
    (hxy : before p (!red) x y)
    (hconsec : ¬ ∃ w, visible p red v w ∧ before p (!red) x w ∧ before p (!red) w y) :
    cover p (!red) x y := by
  have hx' : cover p red v x := by
    rcases hx with h | h
    · exact h
    · exact absurd h.1 (hmin x)
  have hy' : cover p red v y := by
    rcases hy with h | h
    · exact h
    · exact absurd h.1 (hmin y)
  refine ⟨hxy, ?_⟩
  rintro ⟨z, hxz, hzy⟩
  have hvz : before p red v z := by
    cases red with
    | true =>
      exact ⟨lt_trans hx'.1.1 hxz.1, lt_trans hy'.1.2 hzy.2⟩
    | false =>
      exact ⟨lt_trans hx'.1.1 hxz.1, lt_trans hzy.2 hy'.1.2⟩
  rcases exists_cover_above p red _ rfl hvz with ⟨w, hwcov, hwz⟩
  have hvw : visible p red v w := Or.inl hwcov
  have hwx_not_red : ¬ comp p red w x := by
    rintro (h | h)
    · exact hx'.2 ⟨w, hwcov.1, h⟩
    · exact hwcov.2 ⟨x, hx'.1, h⟩
  have hwy_not_red : ¬ comp p red w y := by
    rintro (h | h)
    · exact hy'.2 ⟨w, hwcov.1, h⟩
    · exact hwcov.2 ⟨y, hy'.1, h⟩
  have hxw : before p (!red) x w := by
    cases red with
    | true =>
      have hpw : p w < p x := by
        rcases hwz with rfl | h
        · exact hxz.2
        · exact lt_trans h.2 hxz.2
      have hne : x ≠ w := fun h => by subst h; exact lt_irrefl _ hpw
      rcases comp_or_not_of_ne p true hne with h | h
      · exact absurd h.symm hwx_not_red
      · rcases h with h | h
        · exact h
        · exact absurd hpw (lt_asymm h.2)
    | false =>
      have hpw : p x < p w := by
        rcases hwz with rfl | h
        · exact hxz.2
        · exact lt_trans hxz.2 h.2
      have hne : x ≠ w := fun h => by subst h; exact lt_irrefl _ hpw
      rcases comp_or_not_of_ne p false hne with h | h
      · exact absurd h.symm hwx_not_red
      · rcases h with h | h
        · exact h
        · exact absurd hpw (lt_asymm h.2)
  have hwy : before p (!red) w y := by
    have hlt : w < y := by
      rcases hwz with rfl | h
      · exact hzy.1
      · exact lt_trans h.1 hzy.1
    have hne : w ≠ y := ne_of_lt hlt
    rcases comp_or_not_of_ne p red hne with h | h
    · exact absurd h hwy_not_red
    · rcases h with h | h
      · exact h
      · exact absurd hlt (lt_asymm h.1)
  exact hconsec ⟨w, hvw, hxw, hwy⟩

/-- Consecutive elements in the cover neighborhood of a `red`-maximal vertex form a `(!red)`-cover. -/
private lemma cover_of_consec_max {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {v x y : Fin n}
    (hmax : ∀ b, ¬ before p red v b)
    (hx : visible p red v x) (hy : visible p red v y)
    (hxy : before p (!red) x y)
    (hconsec : ¬ ∃ w, visible p red v w ∧ before p (!red) x w ∧ before p (!red) w y) :
    cover p (!red) x y := by
  have hx' : cover p red x v := by
    rcases hx with h | h
    · exact absurd h.1 (hmax x)
    · exact h
  have hy' : cover p red y v := by
    rcases hy with h | h
    · exact absurd h.1 (hmax y)
    · exact h
  refine ⟨hxy, ?_⟩
  rintro ⟨z, hxz, hzy⟩
  have hzv : before p red z v := by
    cases red with
    | true =>
      exact ⟨lt_trans hzy.1 hy'.1.1, lt_trans hxz.2 hx'.1.2⟩
    | false =>
      exact ⟨lt_trans hzy.1 hy'.1.1, lt_trans hx'.1.2 hxz.2⟩
  rcases exists_cover_below p red _ rfl hzv with ⟨w, hwcov, hzw⟩
  have hvw : visible p red v w := Or.inr hwcov
  have hwx_not_red : ¬ comp p red w x := by
    rintro (h | h)
    · exact hwcov.2 ⟨x, h, hx'.1⟩
    · exact hx'.2 ⟨w, h, hwcov.1⟩
  have hwy_not_red : ¬ comp p red w y := by
    rintro (h | h)
    · exact hwcov.2 ⟨y, h, hy'.1⟩
    · exact hy'.2 ⟨w, h, hwcov.1⟩
  have hxw : before p (!red) x w := by
    have hlt : x < w := by
      rcases hzw with rfl | h
      · exact hxz.1
      · exact lt_trans hxz.1 h.1
    have hne : x ≠ w := ne_of_lt hlt
    rcases comp_or_not_of_ne p red hne with h | h
    · exact absurd h.symm hwx_not_red
    · rcases h with h | h
      · exact h
      · exact absurd hlt (lt_asymm h.1)
  have hwy : before p (!red) w y := by
    cases red with
    | true =>
      have hpw : p y < p w := by
        rcases hzw with rfl | h
        · exact hzy.2
        · exact lt_trans hzy.2 h.2
      have hne : w ≠ y := fun h => by subst h; exact lt_irrefl _ hpw
      rcases comp_or_not_of_ne p true hne with h | h
      · exact absurd h hwy_not_red
      · rcases h with h | h
        · exact h
        · exact absurd hpw (lt_asymm h.2)
    | false =>
      have hpw : p w < p y := by
        rcases hzw with rfl | h
        · exact hzy.2
        · exact lt_trans h.2 hzy.2
      have hne : w ≠ y := fun h => by subst h; exact lt_irrefl _ hpw
      rcases comp_or_not_of_ne p false hne with h | h
      · exact absurd h hwy_not_red
      · rcases h with h | h
        · exact h
        · exact absurd hpw (lt_asymm h.2)
  exact hconsec ⟨w, hvw, hxw, hwy⟩

private lemma nbhdConnected_of_extremal {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {v : Fin n}
    (hext : IsExtremal p red v) : NbhdConnected p red v := by
  have hchain : ∀ (d : ℕ) {x y : Fin n}, y.val - x.val = d →
      visible p red v x → visible p red v y → before p (!red) x y →
      Relation.ReflTransGen
        (fun u w => visible p (!red) u w ∧ visible p red v u ∧ visible p red v w) x y := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x y hd hx hy hxy
      by_cases hmid : ∃ w, visible p red v w ∧ before p (!red) x w ∧ before p (!red) w y
      · rcases hmid with ⟨w, hw, hxw, hwy⟩
        have h1 : x.val < w.val := hxw.1
        have h2 : w.val < y.val := hwy.1
        exact (ih (w.val - x.val) (by omega) rfl hx hw hxw).trans
          (ih (y.val - w.val) (by omega) rfl hw hy hwy)
      · have hcov : cover p (!red) x y := by
          rcases hext with hmin | hmax
          · exact cover_of_consec_min p red hmin hx hy hxy hmid
          · exact cover_of_consec_max p red hmax hx hy hxy hmid
        exact Relation.ReflTransGen.single ⟨Or.inl hcov, hx, hy⟩
  intro x y hx hy
  by_cases hxy : x = y
  · subst hxy; exact Relation.ReflTransGen.refl
  · have hnotred : ¬ comp p red x y := by
      rcases hext with hmin | hmax
      · have hx' : cover p red v x := hx.resolve_right (fun h => hmin x h.1)
        have hy' : cover p red v y := hy.resolve_right (fun h => hmin y h.1)
        rintro (h | h)
        · exact hy'.2 ⟨x, hx'.1, h⟩
        · exact hx'.2 ⟨y, hy'.1, h⟩
      · have hx' : cover p red x v := hx.resolve_left (fun h => hmax x h.1)
        have hy' : cover p red y v := hy.resolve_left (fun h => hmax y h.1)
        rintro (h | h)
        · exact hx'.2 ⟨y, h, hy'.1⟩
        · exact hy'.2 ⟨x, h, hx'.1⟩
    rcases (comp_or_not_of_ne p red hxy).resolve_left hnotred with h | h
    · exact hchain _ rfl hx hy h
    · exact reflTransGen_symm (fun _ _ hstep => ⟨hstep.1.symm, hstep.2.2, hstep.2.1⟩)
        (hchain _ rfl hy hx h)

private lemma extremal_of_nbhdConnected {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) {v : Fin n}
    (hconn : NbhdConnected p red v) : IsExtremal p red v := by
  by_contra hnot
  simp only [IsExtremal, not_or, not_forall, not_not] at hnot
  rcases hnot with ⟨⟨a, hav⟩, ⟨b, hvb⟩⟩
  rcases exists_cover_below p red _ rfl hav with ⟨a₀, ha₀, _⟩
  rcases exists_cover_above p red _ rfl hvb with ⟨b₀, hb₀, _⟩
  have hpath := hconn a₀ b₀ (Or.inr ha₀) (Or.inl hb₀)
  have hpres : ∀ {u w : Fin n},
      Relation.ReflTransGen
        (fun x y => visible p (!red) x y ∧ visible p red v x ∧ visible p red v y) u w →
      before p red u v → before p red w v := by
    intro u w hp hu
    induction hp with
    | refl => exact hu
    | @tail y z _ hstep ih =>
      rcases hstep.2.2 with hcov | hcov
      · exfalso
        have hyz : before p red y z := before_trans p red ih hcov.1
        exact before_disjoint_symm p red (Or.inl hyz) (comp_of_visible p (!red) hstep.1)
      · exact hcov.1
  exact before_asymm p red hb₀.1 (hpres hpath ha₀.1)

private lemma extremal_iff_nbhdConnected {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) (v : Fin n) :
    IsExtremal p red v ↔ NbhdConnected p red v :=
  ⟨nbhdConnected_of_extremal p red, extremal_of_nbhdConnected p red⟩

private lemma extremal_transport {n : ℕ} {p q labels : Equiv.Perm (Fin n)}
    (hvis : ∀ red a b, visible p red a b ↔ visible q red (labels a) (labels b))
    (red : Bool) {v : Fin n} (hext : IsExtremal p red v) :
    IsExtremal q red (labels v) := by
  rw [extremal_iff_nbhdConnected] at hext ⊢
  intro x' y' hx' hy'
  let x := labels.symm x'
  let y := labels.symm y'
  have hx : visible p red v x := (hvis red v x).mpr (by simpa [x] using hx')
  have hy : visible p red v y := (hvis red v y).mpr (by simpa [y] using hy')
  have hpath := hext x y hx hy
  have hmap : ∀ {u w : Fin n},
      Relation.ReflTransGen
        (fun a b => visible p (!red) a b ∧ visible p red v a ∧ visible p red v b) u w →
      Relation.ReflTransGen
        (fun a b => visible q (!red) a b ∧ visible q red (labels v) a ∧ visible q red (labels v) b)
        (labels u) (labels w) := by
    intro u w hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hstep ih =>
      exact ih.tail ⟨(hvis (!red) a b).mp hstep.1, (hvis red v a).mp hstep.2.1,
        (hvis red v b).mp hstep.2.2⟩
  simpa [x, y] using hmap hpath

/-! ### Part 3: Deleting a bi-extremal vertex and reconstructing comparability -/

private noncomputable def deleteFun {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1))
    (i : Fin n) : Fin n :=
  Classical.choose (Fin.exists_succAbove_eq (x := p (v.succAbove i)) (y := p v)
    (fun h => Fin.succAbove_ne v i (p.injective h)))

private lemma succAbove_deleteFun {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1))
    (i : Fin n) : (p v).succAbove (deleteFun p v i) = p (v.succAbove i) :=
  Classical.choose_spec (Fin.exists_succAbove_eq (x := p (v.succAbove i)) (y := p v)
    (fun h => Fin.succAbove_ne v i (p.injective h)))

private lemma deleteFun_injective {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1)) :
    Function.Injective (deleteFun p v) := by
  intro i j hij
  have h1 : p (v.succAbove i) = p (v.succAbove j) := by
    rw [← succAbove_deleteFun, ← succAbove_deleteFun, hij]
  exact Fin.succAbove_right_injective (p.injective h1)

private noncomputable def deletePerm {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (deleteFun p v) (Finite.injective_iff_bijective.mp (deleteFun_injective p v))

private lemma succAbove_deletePerm {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1))
    (i : Fin n) : (p v).succAbove (deletePerm p v i) = p (v.succAbove i) :=
  succAbove_deleteFun p v i

private lemma deletePerm_lt_iff {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1))
    (a b : Fin n) : deletePerm p v a < deletePerm p v b ↔ p (v.succAbove a) < p (v.succAbove b) := by
  rw [← Fin.succAbove_lt_succAbove_iff (p := p v), succAbove_deletePerm, succAbove_deletePerm]

private lemma deletePerm_before_iff {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1))
    (red : Bool) (a b : Fin n) :
    before (deletePerm p v) red a b ↔ before p red (v.succAbove a) (v.succAbove b) := by
  cases red <;> simp only [before, Fin.succAbove_lt_succAbove_iff, deletePerm_lt_iff, ↓reduceIte]

private lemma deletePerm_cover_iff {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) {v : Fin (n + 1)}
    (red : Bool) (hext : IsExtremal p red v) (a b : Fin n) :
    cover (deletePerm p v) red a b ↔ cover p red (v.succAbove a) (v.succAbove b) := by
  simp only [cover, deletePerm_before_iff]
  constructor
  · rintro ⟨hab, hno⟩
    refine ⟨hab, ?_⟩
    rintro ⟨t, hat, htb⟩
    by_cases htv : t = v
    · subst htv
      rcases hext with hmin | hmax
      · exact hmin _ hat
      · exact hmax _ htb
    · rcases Fin.exists_succAbove_eq htv with ⟨t', rfl⟩
      exact hno ⟨t', hat, htb⟩
  · rintro ⟨hab, hno⟩
    refine ⟨hab, ?_⟩
    rintro ⟨t', hat', ht'b⟩
    exact hno ⟨v.succAbove t', hat', ht'b⟩

private lemma deletePerm_visible_iff {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) {v : Fin (n + 1)}
    (red : Bool) (hext : IsExtremal p red v) (a b : Fin n) :
    visible (deletePerm p v) red a b ↔ visible p red (v.succAbove a) (v.succAbove b) := by
  simp only [visible, deletePerm_cover_iff p red hext]

private lemma comp_iff_of_visible :
    ∀ (n : ℕ) (p q labels : Equiv.Perm (Fin n)),
      (∀ red a b, visible p red a b ↔ visible q red (labels a) (labels b)) →
      ∀ red a b, comp p red a b ↔ comp q red (labels a) (labels b) := by
  intro n
  induction n with
  | zero =>
    intro p q labels _ red a
    exact Fin.elim0 a
  | succ m ih =>
    intro p q labels hvis
    cases m with
    | zero =>
      intro red a b
      have hab : a = b := Fin.ext (by omega)
      subst hab
      simp [comp, before_irrefl]
    | succ k =>
      cases k with
      | zero =>
        -- n = 2: every comparable pair is a cover edge
        intro red a b
        have hcov_iff : ∀ (r : Equiv.Perm (Fin 2)) (c : Bool) (x y : Fin 2),
            comp r c x y ↔ visible r c x y := by
          intro r c x y
          constructor
          · rintro (h | h)
            · refine Or.inl ⟨h, ?_⟩
              rintro ⟨t, h1, h2⟩
              have hlt1 : x.val < t.val := h1.1
              have hlt2 : t.val < y.val := h2.1
              omega
            · refine Or.inr ⟨h, ?_⟩
              rintro ⟨t, h1, h2⟩
              have hlt1 : y.val < t.val := h1.1
              have hlt2 : t.val < x.val := h2.1
              omega
          · exact comp_of_visible r c
        rw [hcov_iff p red a b, hcov_iff q red (labels a) (labels b)]
        exact hvis red a b
      | succ l =>
        -- n = l + 3 ≥ 3: corner-deletion step
        let N := l + 2
        have hdel : ∀ (v : Fin (N + 1)),
            IsExtremal p true v → IsExtremal p false v →
            ∀ red a b, a ≠ v → b ≠ v → (comp p red a b ↔ comp q red (labels a) (labels b)) := by
          intro v heT heF red a b hav hbv
          have hqT : IsExtremal q true (labels v) := extremal_transport hvis true heT
          have hqF : IsExtremal q false (labels v) := extremal_transport hvis false heF
          have hvis' : ∀ c x y, visible (deletePerm p v) c x y ↔
              visible (deletePerm q (labels v)) c (deletePerm labels v x) (deletePerm labels v y) := by
            intro c x y
            have heP : IsExtremal p c v := by cases c <;> assumption
            have heQ : IsExtremal q c (labels v) := by cases c <;> assumption
            rw [deletePerm_visible_iff p c heP, deletePerm_visible_iff q c heQ,
              succAbove_deletePerm, succAbove_deletePerm]
            exact hvis c (v.succAbove x) (v.succAbove y)
          rcases Fin.exists_succAbove_eq hav with ⟨a', rfl⟩
          rcases Fin.exists_succAbove_eq hbv with ⟨b', rfl⟩
          have hih := ih (deletePerm p v) (deletePerm q (labels v)) (deletePerm labels v) hvis' red a' b'
          simpa only [comp, deletePerm_before_iff, succAbove_deletePerm] using hih
        -- The four corner vertices of p
        let v₀ : Fin (N + 1) := 0
        let v₁ : Fin (N + 1) := Fin.last N
        let y₀ : Fin (N + 1) := p.symm 0
        let y₁ : Fin (N + 1) := p.symm (Fin.last N)
        have hv₀_ext : ∀ c, IsExtremal p c v₀ := fun c => Or.inl fun x hx =>
          not_lt_of_ge (Fin.zero_le x) hx.1
        have hv₁_ext : ∀ c, IsExtremal p c v₁ := fun c => Or.inr fun x hx =>
          not_lt_of_ge (Fin.le_last x) hx.1
        have hy₀_ext : ∀ c, IsExtremal p c y₀ := by
          intro c
          cases c with
          | true =>
            exact Or.inl fun x hx => by
              have hpx : p x < p y₀ := hx.2
              simp [y₀] at hpx
          | false =>
            exact Or.inr fun x hx => by
              have hpx : p x < p y₀ := hx.2
              simp [y₀] at hpx
        have hy₁_ext : ∀ c, IsExtremal p c y₁ := by
          intro c
          cases c with
          | true =>
            exact Or.inr fun x hx => by
              have hpx : p y₁ < p x := hx.2
              simp [y₁] at hpx
              exact not_lt_of_ge (Fin.le_last (p x)) hpx
          | false =>
            exact Or.inl fun x hx => by
              have hpx : p y₁ < p x := hx.2
              simp [y₁] at hpx
              exact not_lt_of_ge (Fin.le_last (p x)) hpx
        -- Auxiliary lemma for the pair (v₀, v₁)
        have hv₀v₁ : ∀ red, comp p red v₀ v₁ ↔ comp q red (labels v₀) (labels v₁) := by
          intro red
          by_cases h0 : y₀ ≠ v₀ ∧ y₀ ≠ v₁
          · exact hdel y₀ (hy₀_ext true) (hy₀_ext false) red v₀ v₁ h0.1.symm h0.2.symm
          · by_cases h1 : y₁ ≠ v₀ ∧ y₁ ≠ v₁
            · exact hdel y₁ (hy₁_ext true) (hy₁_ext false) red v₀ v₁ h1.1.symm h1.2.symm
            · -- {y₀, y₁} = {v₀, v₁}, so p v₀ ∈ {0, Fin.last N}
              have hne01 : v₀ ≠ v₁ := by
                intro h
                have : (0 : ℕ) = N := congrArg Fin.val h
                omega
              have hy01 : y₀ ≠ y₁ := fun h => hne01 (by simpa [y₀, y₁] using congrArg p h)
              have hpv₀ : p v₀ = 0 ∨ p v₀ = Fin.last N := by
                by_cases ha : y₀ = v₀
                · left; simpa [y₀] using congrArg p ha.symm
                · have hb : y₀ = v₁ := by tauto
                  have hc : y₁ = v₀ := by
                    by_contra hc
                    have hd : y₁ = v₁ := by tauto
                    exact hy01 (hb.trans hd.symm)
                  right; simpa [y₁] using congrArg p hc.symm
              -- If p v₀ = 0, v₀ has no blue neighbors; if p v₀ = Fin.last N, v₀ has no red neighbors
              have hno_nbr : ∀ (c : Bool), (∀ x, ¬ visible p c v₀ x) →
                  ¬ comp q c (labels v₀) (labels v₁) := by
                intro c hno hcq
                rcases hcq with h | h
                · rcases exists_cover_above q c _ rfl h with ⟨w, hw, _⟩
                  have hv : visible q c (labels v₀) (labels (labels.symm w)) := by
                    rw [labels.apply_symm_apply]; exact Or.inl hw
                  exact hno (labels.symm w) ((hvis c v₀ (labels.symm w)).mpr hv)
                · rcases exists_cover_below q c _ rfl h with ⟨w, hw, _⟩
                  have hv : visible q c (labels v₀) (labels (labels.symm w)) := by
                    rw [labels.apply_symm_apply]; exact Or.inr hw
                  exact hno (labels.symm w) ((hvis c v₀ (labels.symm w)).mpr hv)
              rcases hpv₀ with hp0 | hpN
              · have htrue : comp p true v₀ v₁ := Or.inl ⟨Fin.pos_of_ne_zero hne01.symm, by
                  rw [hp0]; exact Fin.pos_of_ne_zero (fun h => hne01 (p.injective (by rw [hp0, h])))⟩
                have hnoB : ∀ x, ¬ visible p false v₀ x := by
                  intro x hx
                  rcases comp_of_visible p false hx with h | h
                  · have : p x < p v₀ := h.2
                    rw [hp0] at this; exact not_lt_of_ge (Fin.zero_le _) this
                  · exact not_lt_of_ge (Fin.zero_le _) h.1
                have hnoBq : ¬ comp q false (labels v₀) (labels v₁) := hno_nbr false hnoB
                have htrueQ : comp q true (labels v₀) (labels v₁) :=
                  (comp_or_not_of_ne q true (fun h => hne01 (labels.injective h))).resolve_right hnoBq
                cases red
                · exact ⟨fun h => absurd h (not_comp_not_of_comp p true htrue), fun h => absurd h hnoBq⟩
                · exact ⟨fun _ => htrueQ, fun _ => htrue⟩
              · have hfalse : comp p false v₀ v₁ := Or.inl ⟨Fin.pos_of_ne_zero hne01.symm, by
                  rw [hpN]
                  exact lt_of_le_of_ne (Fin.le_last _) (fun h => hne01 (p.injective (by rw [hpN, h])))⟩
                have hnoR : ∀ x, ¬ visible p true v₀ x := by
                  intro x hx
                  rcases comp_of_visible p true hx with h | h
                  · have : p v₀ < p x := h.2
                    rw [hpN] at this; exact not_lt_of_ge (Fin.le_last _) this
                  · exact not_lt_of_ge (Fin.zero_le _) h.1
                have hnoRq : ¬ comp q true (labels v₀) (labels v₁) := hno_nbr true hnoR
                have hfalseQ : comp q false (labels v₀) (labels v₁) :=
                  (comp_or_not_of_ne q false (fun h => hne01 (labels.injective h))).resolve_right hnoRq
                cases red
                · exact ⟨fun _ => hfalseQ, fun _ => hfalse⟩
                · exact ⟨fun h => absurd h (not_comp_not_of_comp p false hfalse), fun h => absurd h hnoRq⟩
        -- Combine for all pairs (a, b)
        intro red a b
        by_cases ha0 : a = v₀
        · by_cases hb0 : b = v₀
          · subst ha0; subst hb0; simp [comp, before_irrefl]
          · by_cases hb1 : b = v₁
            · subst ha0; subst hb1; exact hv₀v₁ red
            · subst ha0
              have hne01 : v₀ ≠ v₁ := by
                intro h; have : (0 : ℕ) = N := congrArg Fin.val h; omega
              exact hdel v₁ (hv₁_ext true) (hv₁_ext false) red v₀ b hne01 hb1
        · by_cases hb0 : b = v₀
          · by_cases ha1 : a = v₁
            · subst ha1; subst hb0
              exact ⟨fun h => (hv₀v₁ red).mp h.symm |>.symm, fun h => (hv₀v₁ red).mpr h.symm |>.symm⟩
            · subst hb0
              have hne01 : v₀ ≠ v₁ := by
                intro h; have : (0 : ℕ) = N := congrArg Fin.val h; omega
              exact hdel v₁ (hv₁_ext true) (hv₁_ext false) red a v₀ ha1 hne01
          · exact hdel v₀ (hv₀_ext true) (hv₀_ext false) red a b ha0 hb0

/-! ### Part 4: Orientation rigidity on connected components of the cover graphs -/

private def edgeDir {n : ℕ} (p q labels : Equiv.Perm (Fin n)) (red : Bool) (a b : Fin n) : Prop :=
  (before p red a b ∧ before q red (labels a) (labels b)) ∨
  (before p red b a ∧ before q red (labels b) (labels a))

private lemma edgeDir_symm {n : ℕ} {p q labels : Equiv.Perm (Fin n)} {red : Bool} {a b : Fin n} :
    edgeDir p q labels red a b ↔ edgeDir p q labels red b a := by
  simp only [edgeDir, or_comm]

private lemma edgeDir_iff_of_before {n : ℕ} {p q labels : Equiv.Perm (Fin n)} {red : Bool}
    {a b : Fin n} (hab : before p red a b) :
    edgeDir p q labels red a b ↔ before q red (labels a) (labels b) := by
  constructor
  · rintro (⟨_, hq⟩ | ⟨hba, _⟩)
    · exact hq
    · exact absurd hba (before_asymm p red hab)
  · intro hq
    exact Or.inl ⟨hab, hq⟩

private lemma not_edgeDir_iff_of_before {n : ℕ} {p q labels : Equiv.Perm (Fin n)} {red : Bool}
    {a b : Fin n} (hcomp : ∀ c x y, comp p c x y ↔ comp q c (labels x) (labels y))
    (hab : before p red a b) :
    ¬ edgeDir p q labels red a b ↔ before q red (labels b) (labels a) := by
  rw [edgeDir_iff_of_before hab]
  have hcq : comp q red (labels a) (labels b) := (hcomp red a b).mp (Or.inl hab)
  constructor
  · intro hnot
    exact hcq.resolve_left hnot
  · intro hba
    exact before_asymm q red hba

/-- Two cover edges sharing a vertex must have the same relative orientation. -/
private lemma edgeDir_adj {n : ℕ} {p q labels : Equiv.Perm (Fin n)}
    (hvis : ∀ red a b, visible p red a b ↔ visible q red (labels a) (labels b))
    (hcomp : ∀ red a b, comp p red a b ↔ comp q red (labels a) (labels b))
    {red : Bool} {a b c : Fin n}
    (hab : visible p red a b) (hbc : visible p red b c) :
    edgeDir p q labels red a b ↔ edgeDir p q labels red b c := by
  have habq : visible q red (labels a) (labels b) := (hvis red a b).mp hab
  have hbcq : visible q red (labels b) (labels c) := (hvis red b c).mp hbc
  -- Handle the 4 orientation cases in p
  rcases hab with h1 | h1 <;> rcases hbc with h2 | h2
  · -- Case 1: a < b < c in p (chain)
    have hpc : comp p red a c := Or.inl (before_trans p red h1.1 h2.1)
    have hqc : comp q red (labels a) (labels c) := (hcomp red a c).mp hpc
    rw [edgeDir_iff_of_before h1.1, edgeDir_iff_of_before h2.1]
    constructor
    · intro hqab
      by_contra hqbc
      have hqcb : cover q red (labels c) (labels b) :=
        hbcq.resolve_left (fun h => hqbc h.1)
      have hqab' : cover q red (labels a) (labels b) :=
        habq.resolve_right (fun h => before_asymm q red hqab h.1)
      rcases hqc with hqac | hqca
      · exact hqab'.2 ⟨labels c, hqac, hqcb.1⟩
      · exact hqcb.2 ⟨labels a, hqca, hqab'.1⟩
    · intro hqbc
      by_contra hqab
      have hqba : cover q red (labels b) (labels a) :=
        habq.resolve_left (fun h => hqab h.1)
      have hqbc' : cover q red (labels b) (labels c) :=
        hbcq.resolve_right (fun h => before_asymm q red hqbc h.1)
      rcases hqc with hqac | hqca
      · exact hqbc'.2 ⟨labels a, hqba.1, hqac⟩
      · exact hqba.2 ⟨labels c, hqbc'.1, hqca⟩
  · -- Case 2: a < b and c < b in p (V-shape)
    have hnot : ¬ comp p red a c := by
      rintro (h | h)
      · exact h1.2 ⟨c, h, h2.1⟩
      · exact h2.2 ⟨a, h, h1.1⟩
    have hnotq : ¬ comp q red (labels a) (labels c) := fun h => hnot ((hcomp red a c).mpr h)
    rw [edgeDir_iff_of_before h1.1, edgeDir_symm, edgeDir_iff_of_before h2.1]
    constructor
    · intro hqab
      by_contra hqcb
      have hqbc : before q red (labels b) (labels c) :=
        (comp_of_visible q red hbcq).resolve_right hqcb
      exact hnotq (Or.inl (before_trans q red hqab hqbc))
    · intro hqcb
      by_contra hqab
      have hqba : before q red (labels b) (labels a) :=
        (comp_of_visible q red habq).resolve_left hqab
      exact hnotq (Or.inr (before_trans q red hqcb hqba))
  · -- Case 3: b < a and b < c in p (∧-shape)
    have hnot : ¬ comp p red a c := by
      rintro (h | h)
      · exact h2.2 ⟨a, h1.1, h⟩
      · exact h1.2 ⟨c, h2.1, h⟩
    have hnotq : ¬ comp q red (labels a) (labels c) := fun h => hnot ((hcomp red a c).mpr h)
    rw [edgeDir_symm (a := a) (b := b), edgeDir_iff_of_before h1.1, edgeDir_iff_of_before h2.1]
    constructor
    · intro hqba
      by_contra hqbc
      have hqcb : before q red (labels c) (labels b) :=
        (comp_of_visible q red hbcq).resolve_left hqbc
      exact hnotq (Or.inr (before_trans q red hqcb hqba))
    · intro hqbc
      by_contra hqba
      have hqab : before q red (labels a) (labels b) :=
        (comp_of_visible q red habq).resolve_right hqba
      exact hnotq (Or.inl (before_trans q red hqab hqbc))
  · -- Case 4: c < b < a in p (reverse chain)
    have hpc : comp p red c a := Or.inl (before_trans p red h2.1 h1.1)
    have hqc : comp q red (labels c) (labels a) := (hcomp red c a).mp hpc
    rw [edgeDir_symm (a := a) (b := b), edgeDir_iff_of_before h1.1,
      edgeDir_symm (a := b) (b := c), edgeDir_iff_of_before h2.1]
    constructor
    · intro hqba
      by_contra hqcb
      have hqbc : cover q red (labels b) (labels c) :=
        hbcq.resolve_right (fun h => hqcb h.1)
      have hqba' : cover q red (labels b) (labels a) :=
        habq.resolve_left (fun h => before_asymm q red hqba h.1)
      rcases hqc with hqca | hqac
      · exact hqba'.2 ⟨labels c, hqbc.1, hqca⟩
      · exact hqbc.2 ⟨labels a, hqba'.1, hqac⟩
    · intro hqcb
      by_contra hqba
      have hqab : cover q red (labels a) (labels b) :=
        habq.resolve_right (fun h => hqba h.1)
      have hqcb' : cover q red (labels c) (labels b) :=
        hbcq.resolve_left (fun h => before_asymm q red hqcb h.1)
      rcases hqc with hqca | hqac
      · exact hqcb'.2 ⟨labels a, hqca, hqab.1⟩
      · exact hqab.2 ⟨labels c, hqac, hqcb'.1⟩

private lemma edgeDir_const_on_comp {n : ℕ} {p q labels : Equiv.Perm (Fin n)}
    (hvis : ∀ red a b, visible p red a b ↔ visible q red (labels a) (labels b))
    (hcomp : ∀ red a b, comp p red a b ↔ comp q red (labels a) (labels b))
    {red : Bool} {x y a b : Fin n}
    (hpath : Relation.ReflTransGen (visible p red) x y)
    (hxa : visible p red x a) (hyb : visible p red y b) :
    edgeDir p q labels red x a ↔ edgeDir p q labels red y b := by
  induction hpath generalizing a b with
  | refl =>
    exact edgeDir_symm.trans (edgeDir_adj hvis hcomp hxa.symm hyb)
  | @tail u w _ huw ih =>
    have h1 : edgeDir p q labels red x a ↔ edgeDir p q labels red u w := ih hxa huw
    have h2 : edgeDir p q labels red u w ↔ edgeDir p q labels red w b :=
      edgeDir_adj hvis hcomp huw hyb
    exact h1.trans h2

private lemma before_q_iff_edgeDir {n : ℕ} {p q labels : Equiv.Perm (Fin n)}
    (hvis : ∀ red a b, visible p red a b ↔ visible q red (labels a) (labels b))
    (hcomp : ∀ red a b, comp p red a b ↔ comp q red (labels a) (labels b))
    {red : Bool} :
    ∀ (d : ℕ) {a b c d₀ : Fin n}, b.val - a.val = d →
      before p red a b → visible p red c d₀ →
      Relation.ReflTransGen (visible p red) a c →
      (before q red (labels a) (labels b) ↔ edgeDir p q labels red c d₀) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b c d₀ hd hab hcd hpath
    by_cases hcov : cover p red a b
    · rw [← edgeDir_iff_of_before hab]
      exact edgeDir_const_on_comp hvis hcomp hpath (Or.inl hcov) hcd
    · simp only [cover, hab, true_and, not_not] at hcov
      rcases hcov with ⟨t, hat, htb⟩
      have h1 : a.val < t.val := hat.1
      have h2 : t.val < b.val := htb.1
      have hpt : Relation.ReflTransGen (visible p red) t c :=
        (reflTransGen_symm (fun _ _ h => h.symm)
          (reflTransGen_visible_of_before p red _ rfl hat)).trans hpath
      have ih1 := ih (t.val - a.val) (by omega) rfl hat hcd hpath
      have ih2 := ih (b.val - t.val) (by omega) rfl htb hcd hpt
      constructor
      · intro hqab
        by_contra hnot
        have hqta : before q red (labels t) (labels a) :=
          (not_edgeDir_iff_of_before hcomp hat).mp
            (by rw [edgeDir_iff_of_before hat]; exact fun h => hnot (ih1.mp h))
        have hqbt : before q red (labels b) (labels t) :=
          (not_edgeDir_iff_of_before hcomp htb).mp
            (by rw [edgeDir_iff_of_before htb]; exact fun h => hnot (ih2.mp h))
        exact before_asymm q red hqab (before_trans q red hqbt hqta)
      · intro hed
        exact before_trans q red (ih1.mpr hed) (ih2.mpr hed)

/-! ### Part 5: Complement connectivity and assembly of `relatedByReflections` -/

private lemma connected_or_complement_connected {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (∀ a b : Fin n, Relation.ReflTransGen (visible p true) a b) ∨
    (∀ a b : Fin n, Relation.ReflTransGen (visible p false) a b) := by
  by_cases hR : ∀ a b : Fin n, Relation.ReflTransGen (visible p true) a b
  · exact Or.inl hR
  · right
    push Not at hR
    rcases hR with ⟨a₀, b₀, hab₀⟩
    have hnotR : ∀ x y, ¬ Relation.ReflTransGen (visible p true) x y →
        Relation.ReflTransGen (visible p false) x y := by
      intro x y hxy
      have hne : x ≠ y := fun h => hxy (h ▸ Relation.ReflTransGen.refl)
      have hnotc : ¬ comp p true x y := fun hc => hxy (reflTransGen_visible_of_comp p true hc)
      exact reflTransGen_visible_of_comp p false ((comp_or_not_of_ne p true hne).resolve_left hnotc)
    have hba₀ : Relation.ReflTransGen (visible p false) b₀ a₀ :=
      reflTransGen_symm (fun _ _ h => h.symm) (hnotR a₀ b₀ hab₀)
    have hto_a₀ : ∀ x : Fin n, Relation.ReflTransGen (visible p false) x a₀ := by
      intro x
      by_cases hxa : Relation.ReflTransGen (visible p true) x a₀
      · have hxb : ¬ Relation.ReflTransGen (visible p true) x b₀ := fun h =>
          hab₀ ((reflTransGen_symm (fun _ _ h => h.symm) hxa).trans h)
        exact (hnotR x b₀ hxb).trans hba₀
      · exact hnotR x a₀ hxa
    intro a b
    exact (hto_a₀ a).trans (reflTransGen_symm (fun _ _ h => h.symm) (hto_a₀ b))

private def compSetoid {n : ℕ} (p : Equiv.Perm (Fin n)) (red : Bool) : Setoid (Fin n) where
  r a b := Relation.ReflTransGen (visible p red) a b
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl,
    fun h => reflTransGen_symm (fun _ _ e => e.symm) h,
    fun h1 h2 => h1.trans h2⟩

private lemma splitBlocks_compSetoid_clean {n : ℕ} (p : Equiv.Perm (Fin n)) (skew : Bool) :
    splitBlocks p skew (compSetoid p skew) := by
  constructor
  · intro a t b hab hat htb
    by_contra hnot
    have hne_at : a ≠ t := ne_of_lt hat
    have hne_tb : t ≠ b := ne_of_lt htb
    have hat_ns : before p (!skew) a t := by
      have hnotc : ¬ comp p skew a t := fun h => hnot (reflTransGen_visible_of_comp p skew h)
      rcases (comp_or_not_of_ne p skew hne_at).resolve_left hnotc with h | h
      · exact h
      · exact absurd h.1 (lt_asymm hat)
    have htb_ns : before p (!skew) t b := by
      have hnotbt : ¬ Relation.ReflTransGen (visible p skew) b t := fun h => hnot (hab.trans h)
      have hnotc : ¬ comp p skew t b := fun h =>
        hnotbt (reflTransGen_visible_of_comp p skew h.symm)
      rcases (comp_or_not_of_ne p skew hne_tb).resolve_left hnotc with h | h
      · exact h
      · exact absurd h.1 (lt_asymm htb)
    have hpres : ∀ {w : Fin n},
        Relation.ReflTransGen (visible p skew) a w → before p (!skew) w t := by
      intro w hp
      induction hp with
      | refl => exact hat_ns
      | @tail x y hax hxy ih =>
        have hnotyt : ¬ Relation.ReflTransGen (visible p skew) y t := fun h =>
          hnot ((hax.tail hxy).trans h)
        have hne : y ≠ t := fun h => hnotyt (h ▸ Relation.ReflTransGen.refl)
        have hnotc : ¬ comp p skew y t := fun h => hnotyt (reflTransGen_visible_of_comp p skew h)
        rcases (comp_or_not_of_ne p skew hne).resolve_left hnotc with h | h
        · exact h
        · exfalso
          have hxy_ns : before p (!skew) x y := before_trans p (!skew) ih h
          exact before_disjoint_symm p skew (comp_of_visible p skew hxy) (Or.inl hxy_ns)
    exact before_asymm p (!skew) htb_ns (hpres hab)
  · intro a b hnot hab
    have hne : a ≠ b := ne_of_lt hab
    have hnotc : ¬ comp p skew a b := fun h => hnot (reflTransGen_visible_of_comp p skew h)
    rcases (comp_or_not_of_ne p skew hne).resolve_left hnotc with h | h
    · cases skew <;> exact h.2
    · exact absurd h.1 (lt_asymm hab)

/-- Core assembly when the `(!skew)` cover graph is connected. -/
private lemma related_of_connected {n : ℕ} {p q labels : Equiv.Perm (Fin n)}
    (hvis : ∀ red a b, visible p red a b ↔ visible q red (labels a) (labels b))
    (hcomp : ∀ red a b, comp p red a b ↔ comp q red (labels a) (labels b))
    (skew : Bool)
    (hconn : ∀ a b : Fin n, Relation.ReflTransGen (visible p (!skew)) a b) :
    relatedByReflections p q labels := by
  classical
  -- Global orientation on the connected `(!skew)` graph
  let globalSame : Bool :=
    decide (∃ a b : Fin n, before p (!skew) a b ∧ before q (!skew) (labels a) (labels b))
  let halfTurn : Bool := !globalSame
  have hglobal : ∀ a b : Fin n, before p (!skew) a b →
      (before q (!skew) (labels a) (labels b) ↔ halfTurn = false) := by
    intro a b hab
    have hne_rev : halfTurn = false ↔ globalSame = true := by simp [halfTurn]
    rw [hne_rev]
    constructor
    · intro hq
      exact decide_eq_true ⟨a, b, hab, hq⟩
    · intro hg
      rcases of_decide_eq_true hg with ⟨x, y, hxy, hqxy⟩
      rcases exists_cover_above p (!skew) _ rfl hxy with ⟨w, hwcov, _⟩
      have hax : Relation.ReflTransGen (visible p (!skew)) a x := hconn a x
      have hed : edgeDir p q labels (!skew) x w :=
        (before_q_iff_edgeDir hvis hcomp _ rfl hxy (Or.inl hwcov) Relation.ReflTransGen.refl).mp hqxy
      exact (before_q_iff_edgeDir hvis hcomp _ rfl hab (Or.inl hwcov) hax).mpr hed
  -- Per-component reflection flag on `compSetoid p skew`
  let B : Setoid (Fin n) := compSetoid p skew
  let blockDir (a : Fin n) : Bool :=
    decide (∃ x y : Fin n, B.r a x ∧ before p skew x y ∧
      (if halfTurn then before q skew (labels x) (labels y)
       else before q skew (labels y) (labels x)))
  have hblockDir_congr : ∀ a b : Fin n, B.r a b → blockDir a = blockDir b := by
    intro a b hab
    simp only [blockDir]
    congr 1
    exact propext ⟨fun ⟨x, y, hax, hxy, hq⟩ => ⟨x, y, B.trans (B.symm hab) hax, hxy, hq⟩,
      fun ⟨x, y, hbx, hxy, hq⟩ => ⟨x, y, B.trans hab hbx, hxy, hq⟩⟩
  have hblock : ∀ a b : Fin n, before p skew a b →
      (if blockDir a then
        (if halfTurn then before q skew (labels a) (labels b)
         else before q skew (labels b) (labels a))
       else
        (if halfTurn then before q skew (labels b) (labels a)
         else before q skew (labels a) (labels b))) := by
    intro a b hab
    by_cases hbd : blockDir a = true
    · simp only [hbd, ↓reduceIte]
      rcases of_decide_eq_true hbd with ⟨x, y, hax, hxy, hqxy⟩
      rcases exists_cover_above p skew _ rfl hxy with ⟨w, hwcov, _⟩
      have hiff_xy := before_q_iff_edgeDir hvis hcomp _ rfl hxy (Or.inl hwcov)
        Relation.ReflTransGen.refl
      have hiff_ab := before_q_iff_edgeDir hvis hcomp _ rfl hab (Or.inl hwcov) hax
      cases hht : halfTurn with
      | true =>
        simp only [hht, ↓reduceIte] at hqxy ⊢
        exact hiff_ab.mpr (hiff_xy.mp hqxy)
      | false =>
        simp only [hht, Bool.false_eq_true, ↓reduceIte] at hqxy ⊢
        have hnot_xy : ¬ before q skew (labels x) (labels y) := before_asymm q skew hqxy
        have hnot_ed : ¬ edgeDir p q labels skew x w := fun h => hnot_xy (hiff_xy.mpr h)
        have hnot_ab : ¬ before q skew (labels a) (labels b) := fun h => hnot_ed (hiff_ab.mp h)
        exact ((hcomp skew a b).mp (Or.inl hab)).resolve_left hnot_ab
    · simp only [hbd, Bool.false_eq_true, ↓reduceIte]
      have hno : ¬ ∃ x y : Fin n, B.r a x ∧ before p skew x y ∧
          (if halfTurn then before q skew (labels x) (labels y)
           else before q skew (labels y) (labels x)) := by
        intro hex
        exact hbd (decide_eq_true hex)
      have hcq : comp q skew (labels a) (labels b) := (hcomp skew a b).mp (Or.inl hab)
      cases hht : halfTurn with
      | true =>
        simp only [hht, ↓reduceIte] at hno ⊢
        exact hcq.resolve_left (fun h => hno ⟨a, b, B.refl a, hab, h⟩)
      | false =>
        simp only [hht, Bool.false_eq_true, ↓reduceIte] at hno ⊢
        exact hcq.resolve_right (fun h => hno ⟨a, b, B.refl a, hab, h⟩)
  refine ⟨halfTurn, skew, B, blockDir, splitBlocks_compSetoid_clean p skew, hblockDir_congr, ?_⟩
  -- Helper: check the 4 order equivalences for an ordered pair a < b
  have hlt_case : ∀ a b : Fin n, a < b →
      (B.r a b ∧ blockDir a = true →
        (orientedLT halfTurn (labels a) (labels b) ↔ orientedLT skew (p a) (p b)) ∧
        (orientedLT halfTurn (q (labels a)) (q (labels b)) ↔ orientedLT skew a b)) ∧
      (¬ (B.r a b ∧ blockDir a = true) →
        (orientedLT halfTurn (labels a) (labels b) ↔ a < b) ∧
        (orientedLT halfTurn (q (labels a)) (q (labels b)) ↔ p a < p b)) := by
    intro a b hab
    have hne : a ≠ b := ne_of_lt hab
    have hne_l : labels a ≠ labels b := fun h => hne (labels.injective h)
    have hne_ql : q (labels a) ≠ q (labels b) := fun h => hne_l (q.injective h)
    have hne_p : p a ≠ p b := fun h => hne (p.injective h)
    rcases comp_or_not_of_ne p skew hne with hcs | hcns
    · -- a and b are skew-comparable, hence B.r a b holds and before p skew a b holds
      have hab_s : before p skew a b := hcs.resolve_right (fun h => lt_asymm hab h.1)
      have hBr : B.r a b := reflTransGen_visible_of_before p skew _ rfl hab_s
      have hblk := hblock a b hab_s
      constructor
      · rintro ⟨_, hbd⟩
        simp only [hbd, ↓reduceIte] at hblk
        cases hht : halfTurn <;> cases hsk : skew <;>
          simp only [hht, hsk, before, orientedLT, Bool.false_eq_true, ↓reduceIte] at hab_s hblk ⊢ <;>
          exact ⟨⟨by intro h; simp only [Fin.lt_def] at *; omega,
                  by intro h; simp only [Fin.lt_def] at *; omega⟩,
                 ⟨by intro h; simp only [Fin.lt_def] at *; omega,
                  by intro h; simp only [Fin.lt_def] at *; omega⟩⟩
      · intro hnot
        have hbd : blockDir a = false := by
          cases h : blockDir a
          · rfl
          · exact absurd ⟨hBr, h⟩ hnot
        simp only [hbd, Bool.false_eq_true, ↓reduceIte] at hblk
        cases hht : halfTurn <;> cases hsk : skew <;>
          simp only [hht, hsk, before, orientedLT, Bool.false_eq_true, ↓reduceIte] at hab_s hblk ⊢ <;>
          exact ⟨⟨by intro h; simp only [Fin.lt_def] at *; omega,
                  by intro h; simp only [Fin.lt_def] at *; omega⟩,
                 ⟨by intro h; simp only [Fin.lt_def] at *; omega,
                  by intro h; simp only [Fin.lt_def] at *; omega⟩⟩
    · -- a and b are (!skew)-comparable
      have hab_ns : before p (!skew) a b := hcns.resolve_right (fun h => lt_asymm hab h.1)
      have hgl := hglobal a b hab_ns
      have hq_ns : if halfTurn then before q (!skew) (labels b) (labels a)
          else before q (!skew) (labels a) (labels b) := by
        cases hht : halfTurn
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hgl.mpr hht)
        · simp only [↓reduceIte]
          have hnot : ¬ before q (!skew) (labels a) (labels b) := fun h => by
            have := hgl.mp h; rw [hht] at this; exact Bool.noConfusion this
          exact ((hcomp (!skew) a b).mp (Or.inl hab_ns)).resolve_left hnot
      constructor
      · intro _
        cases hht : halfTurn <;> cases hsk : skew <;>
          simp only [hht, hsk, before, orientedLT, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte] at hab_ns hq_ns ⊢ <;>
          exact ⟨⟨by intro h; simp only [Fin.lt_def] at *; omega,
                  by intro h; simp only [Fin.lt_def] at *; omega⟩,
                 ⟨by intro h; simp only [Fin.lt_def] at *; omega,
                  by intro h; simp only [Fin.lt_def] at *; omega⟩⟩
      · intro _
        cases hht : halfTurn <;> cases hsk : skew <;>
          simp only [hht, hsk, before, orientedLT, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte] at hab_ns hq_ns ⊢ <;>
          exact ⟨⟨by intro h; simp only [Fin.lt_def] at *; omega,
                  by intro h; simp only [Fin.lt_def] at *; omega⟩,
                 ⟨by intro h; simp only [Fin.lt_def] at *; omega,
                  by intro h; simp only [Fin.lt_def] at *; omega⟩⟩
  -- Extend from a < b to all a, b by trichotomy
  have hori_symm : ∀ (b : Bool) (x y : Fin n), x ≠ y → (orientedLT b x y ↔ ¬ orientedLT b y x) := by
    intro b x y hne
    cases b <;> simp only [orientedLT, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun h => lt_asymm h, fun h => (lt_or_gt_of_ne hne).resolve_right h⟩
    · exact ⟨fun h => lt_asymm h, fun h => (lt_or_gt_of_ne hne).resolve_left h⟩
  intro a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt_case a b hab
  · constructor <;> intro _ <;> cases halfTurn <;> cases skew <;> simp [orientedLT]
  · have h := hlt_case b a hba
    have hne : a ≠ b := ne_of_gt hba
    have hne_l : labels a ≠ labels b := fun e => hne (labels.injective e)
    have hne_ql : q (labels a) ≠ q (labels b) := fun e => hne_l (q.injective e)
    have hne_p : p a ≠ p b := fun e => hne (p.injective e)
    constructor
    · rintro ⟨hBr, hbd⟩
      have h' := h.1 ⟨B.symm hBr, by rw [← hblockDir_congr a b hBr]; exact hbd⟩
      rw [hori_symm halfTurn (labels a) (labels b) hne_l,
        hori_symm skew (p a) (p b) hne_p,
        hori_symm halfTurn (q (labels a)) (q (labels b)) hne_ql,
        hori_symm skew a b hne]
      exact ⟨not_congr h'.1, not_congr h'.2⟩
    · intro hnot
      have hnot' : ¬ (B.r b a ∧ blockDir b = true) := fun ⟨hBr, hbd⟩ =>
        hnot ⟨B.symm hBr, by rw [hblockDir_congr a b (B.symm hBr)]; exact hbd⟩
      have h' := h.2 hnot'
      rw [hori_symm halfTurn (labels a) (labels b) hne_l,
        hori_symm halfTurn (q (labels a)) (q (labels b)) hne_ql]
      exact ⟨⟨fun hl => absurd (h'.1.mpr hba) hl,
          fun ha => absurd ha (lt_asymm hba)⟩,
        ⟨fun hql => by
          have hpb : ¬ p b < p a := fun hpb => hql (h'.2.mpr hpb)
          exact (lt_or_gt_of_ne hne_p).resolve_right hpb,
         fun hpa => fun hqb => lt_asymm hpa (h'.2.mp hqb)⟩⟩

theorem solve {n : ℕ} (p q labels : Equiv.Perm (Fin n))
    (hvis : ∀ red a b, visible p red a b ↔ visible q red (labels a) (labels b)) :
    relatedByReflections p q labels := by
  have hcomp := comp_iff_of_visible n p q labels hvis
  rcases connected_or_complement_connected p with hR | hB
  · exact related_of_connected hvis hcomp false hR
  · exact related_of_connected hvis hcomp true hB

end OMA.P_mo_434625

theorem OMA.solution : type_of% @OMA.S_mo_434625.main := by
  intro n p q labels hvis
  exact OMA.P_mo_434625.solve p q labels hvis
