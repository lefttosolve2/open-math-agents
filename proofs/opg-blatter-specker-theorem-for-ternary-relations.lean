import OMAStatements.S_opg_blatter_specker_theorem_for_ternary_relations
import Mathlib

/- The iterated matching construction of Fischer and Makowsky, arXiv:2206.12135. -/

open OMA.S_opg_blatter_specker_theorem_for_ternary_relations

namespace SpeckerHierarchy

open Set

structure q1 (k : ℕ) (V : Type) where
  rank : V → V → ℕ
  bound : ∀ x y, rank x y ≤ k
  zero_iff : ∀ x y, rank x y = 0 ↔ x = y
  symmetric : ∀ x y, rank x y = rank y x
  triangle : ∀ x y z, rank x z ≤ max (rank x y) (rank y z)
  realizes : ∀ x i, i ≤ k → ∃ y, rank x y = i
  no_positive_equilateral : ∀ x y z, rank x y ≠ 0 → rank x y = rank x z →
    rank x y ≠ rank y z

namespace q1

variable {k : ℕ} {V : Type}

theorem q18 (H : q1 k V) (x : V) : H.rank x x = 0 :=
  (H.zero_iff x x).2 rfl

def q38 (H : q1 k V) (x : V) (i : ℕ) : Set V :=
  {y | H.rank x y ≤ i}

theorem q19 (H : q1 k V) (x : V) (i : ℕ) : x ∈ H.q38 x i := by
  show H.rank x x ≤ i
  simp [H.q18]

def q47 (H : q1 k V) (x : V) {i : ℕ} (hi : i ≤ k) :
    q1 i (H.q38 x i) where
  rank v w := H.rank v w
  bound v w := by
    have h := H.triangle v x w
    rw [H.symmetric v x] at h
    exact h.trans (max_le v.property w.property)
  zero_iff v w := by rw [H.zero_iff, Subtype.coe_inj]
  symmetric v w := H.symmetric _ _
  triangle v w z := H.triangle _ _ _
  realizes v j hj := by
    obtain ⟨w, hw⟩ := H.realizes v j (hj.trans hi)
    have hw' : H.rank x w ≤ i :=
      (H.triangle x v w).trans (max_le v.property (hw ▸ hj))
    exact ⟨⟨w, hw'⟩, hw⟩
  no_positive_equilateral v w z := H.no_positive_equilateral _ _ _

theorem q31 (H : q1 (k + 1) V) {x y : V}
    (hxy : H.rank x y = k + 1) : H.q38 y k = (H.q38 x k)ᶜ := by
  ext z
  change H.rank y z ≤ k ↔ ¬ H.rank x z ≤ k
  have hT := H.triangle x z y
  rw [hxy, H.symmetric z y] at hT
  have hx := H.bound x z
  have hy := H.bound y z
  constructor
  · intro hy' hx'
    have := hT.trans (max_le hx' hy')
    omega
  · intro hx'
    by_contra! hy'
    have heqx : H.rank x y = H.rank x z := by omega
    have heqy : H.rank x y = H.rank y z := by omega
    exact H.no_positive_equilateral x y z (by omega) heqx heqy

theorem q81 : ∀ {V : Type} [Fintype V] [Nonempty V],
    q1 k V → Fintype.card V = 2 ^ k := by
  induction k with
  | zero =>
    intro V _ _ H
    have : Subsingleton V :=
      ⟨fun x y => (H.zero_iff x y).1 (Nat.eq_zero_of_le_zero (H.bound x y))⟩
    let : Unique V := uniqueOfSubsingleton (Classical.choice (inferInstance : Nonempty V))
    simp
  | succ k ih =>
    intro V _ _ H
    classical
    let x : V := Classical.choice (inferInstance : Nonempty V)
    obtain ⟨y, hy⟩ := H.realizes x (k + 1) (by omega)
    let X := H.q38 x k
    let Y := H.q38 y k
    have hXY : Y = Xᶜ := H.q31 hy
    have : Nonempty X := ⟨⟨x, H.q19 x k⟩⟩
    have : Nonempty Y := ⟨⟨y, H.q19 y k⟩⟩
    have hX : Fintype.card X = 2 ^ k := ih (H.q47 x (Nat.le_succ k))
    have hY : Fintype.card Y = 2 ^ k := ih (H.q47 y (Nat.le_succ k))
    have hc : Fintype.card (Xᶜ : Set V) = 2 ^ k := by simpa only [hXY] using hY
    rw [← Fintype.card_congr (Equiv.Set.sumCompl X), Fintype.card_sum, hX, hc, pow_succ]
    omega

end q1

private theorem q43 (k : ℕ) :
    (2 ^ (k + 1) - 1).choose (2 ^ k - 1) ≡ 1 [MOD 2] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hn : 2 ^ (k + 1 + 1) - 1 = 2 * (2 ^ (k + 1) - 1) + 1 := by
      rw [pow_succ]
      have h := Nat.two_pow_pos (k + 1)
      omega
    have hm : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ]
      have h := Nat.two_pow_pos k
      omega
    have h : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have reduce (m : ℕ) : (2 * m + 1) % 2 = 1 ∧ (2 * m + 1) / 2 = m := by omega
    have h₁ := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (n := 2 * (2 ^ (k + 1) - 1) + 1) (k := 2 * (2 ^ k - 1) + 1) (p := 2)
    have h₂ : (2 * (2 ^ (k + 1) - 1) + 1).choose (2 * (2 ^ k - 1) + 1) ≡
        (2 ^ (k + 1) - 1).choose (2 ^ k - 1) [MOD 2] := by
      simpa only [(reduce _).1, (reduce _).2, Nat.choose_self, one_mul] using h₁
    exact hn ▸ hm ▸ h₂.trans ih

theorem not_periodic_pow_support (u : ℕ → ℕ)
    (hOn : ∀ n, (∃ k : ℕ, n + 2 = 2 ^ k) → u n % 2 = 1)
    (hOff : ∀ n, (¬ ∃ k : ℕ, n + 2 = 2 ^ k) → u n % 2 = 0) :
    ¬ ∃ N T : ℕ, 0 < T ∧ ∀ n ≥ N, u (n + T) ≡ u n [MOD 2] := by
  classical
  rintro ⟨N, T, hT, h⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (N + T + 2) (by decide : 1 < (2 : ℕ))
  let n := 2 ^ k - 2
  have hn : n + 2 = 2 ^ k := by dsimp [n]; omega
  have hnN : N ≤ n := by omega
  have hu₀ : u n % 2 = 1 := hOn n ⟨k, hn⟩
  have hu₁ : u (n + T) % 2 = 0 := by
    apply hOff
    rintro ⟨j, hj⟩
    have h₁ : 2 ^ k < 2 ^ j := by omega
    have hjk : k < j := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).1 h₁
    have h₂ : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hjk
    rw [pow_succ] at h₂
    omega
  have hm := h n hnN
  change u (n + T) % 2 = u n % 2 at hm
  rw [hu₀, hu₁] at hm
  contradiction

namespace q1

variable {k : ℕ} {V W : Type}

theorem q52 {H J : q1 k V} (h : ∀ x y, H.rank x y = J.rank x y) :
    H = J := by
  have hr : H.rank = J.rank := funext fun x => funext (h x)
  cases H
  cases J
  cases hr
  rfl

instance [Finite V] : Finite (q1 k V) :=
  Finite.of_injective (fun h : q1 k V => fun x y : V =>
    (⟨h.rank x y, Nat.lt_succ_of_le (h.bound x y)⟩ : Fin (k + 1)))
    (fun _H _J h => q52 fun x y => congrArg Fin.val (congrFun (congrFun h x) y))

noncomputable instance [Finite V] : Fintype (q1 k V) := Fintype.ofFinite _

def q54 (e : V ≃ W) (H : q1 k V) : q1 k W where
  rank x y := H.rank (e.symm x) (e.symm y)
  bound x y := H.bound _ _
  zero_iff x y := (H.zero_iff _ _).trans e.symm.injective.eq_iff
  symmetric x y := H.symmetric _ _
  triangle x y z := H.triangle _ _ _
  realizes x i hi := by
    obtain ⟨y, hy⟩ := H.realizes (e.symm x) i hi
    exact ⟨e y, by simpa using hy⟩
  no_positive_equilateral x y z := H.no_positive_equilateral _ _ _

def q26 (H : q1 k V) (J : q1 k W) : V ⊕ W → V ⊕ W → ℕ
  | .inl x, .inl y => H.rank x y
  | .inr x, .inr y => J.rank x y
  | .inl _, .inr _ | .inr _, .inl _ => k + 1

def q92 [Nonempty V] [Nonempty W] (H : q1 k V) (J : q1 k W) :
    q1 (k + 1) (V ⊕ W) where
  rank := q26 H J
  bound x y := by
    cases x <;> cases y <;> simp only [q26]
    · exact (H.bound _ _).trans (Nat.le_succ k)
    · exact le_rfl
    · exact le_rfl
    · exact (J.bound _ _).trans (Nat.le_succ k)
  zero_iff x y := by
    cases x <;> cases y <;> simp [q26, H.zero_iff, J.zero_iff]
  symmetric x y := by
    cases x <;> cases y <;> simp only [q26, H.symmetric, J.symmetric]
  triangle x y z := by
    cases x <;> cases y <;> cases z <;> simp only [q26]
    all_goals first | exact H.triangle _ _ _ | exact J.triangle _ _ _ |
      exact le_max_left _ _ | exact le_max_right _ _ |
      exact (H.bound _ _).trans ((Nat.le_succ _).trans (le_max_left _ _)) |
      exact (J.bound _ _).trans ((Nat.le_succ _).trans (le_max_left _ _))
  realizes x i hi := by
    cases x with
    | inl x =>
      by_cases hik : i ≤ k
      · obtain ⟨y, hy⟩ := H.realizes x i hik
        exact ⟨.inl y, hy⟩
      · exact ⟨.inr (Classical.choice inferInstance), by dsimp [q26]; omega⟩
    | inr x =>
      by_cases hik : i ≤ k
      · obtain ⟨y, hy⟩ := J.realizes x i hik
        exact ⟨.inr y, hy⟩
      · exact ⟨.inl (Classical.choice inferInstance), by dsimp [q26]; omega⟩
  no_positive_equilateral x y z := by
    have hH (a b : V) : H.rank a b ≠ k + 1 := by
      have := H.bound a b
      omega
    have hJ (a b : W) : J.rank a b ≠ k + 1 := by
      have := J.bound a b
      omega
    have hH' (a b : V) : k + 1 ≠ H.rank a b := (hH a b).symm
    have hJ' (a b : W) : k + 1 ≠ J.rank a b := (hJ a b).symm
    cases x <;> cases y <;> cases z <;> simp [q26, hH, hJ, hH', hJ']
    · exact H.no_positive_equilateral _ _ _
    · exact J.no_positive_equilateral _ _ _

theorem q86 [Fintype V] (H : q1 (k + 1) V) (x : V) :
    Nat.card (H.q38 x k) = 2 ^ k := by
  classical
  let _ : Nonempty (H.q38 x k) := ⟨⟨x, H.q19 x k⟩⟩
  rw [Nat.card_eq_fintype_card]
  exact q81 (H.q47 x (Nat.le_succ k))

theorem q45 (H : q1 (k + 1) V) {x u v : V}
    (huv : H.rank u v ≤ k) : u ∈ H.q38 x k ↔ v ∈ H.q38 x k := by
  constructor
  · intro hu
    exact (H.triangle x u v).trans (max_le hu huv)
  · intro hv
    rw [H.symmetric] at huv
    exact (H.triangle x v u).trans (max_le hv huv)

end q1
namespace q1

open Finset
open scoped BigOperators

variable {k : ℕ} {V : Type} [Fintype V] [DecidableEq V]

abbrev q3 (x : V) (k : ℕ) :=
  ↥((Finset.univ.erase x).powersetCard (2 ^ k - 1))

def q12 (x : V) (s : q3 x k) : Set V := (↑(insert x s.val) : Set V)

instance (x : V) (s : q3 x k) : DecidablePred (· ∈ q12 x s) :=
  fun y => inferInstanceAs (Decidable (y ∈ insert x s.val))

theorem q65 (x : V) (s : q3 x k) : x ∈ q12 x s := by
  simp [q12]

theorem q42 {x : V} (s : q3 x k) :
    (insert x s.val).card = 2 ^ k := by
  have hs := Finset.mem_powersetCard.mp s.property
  have hx : x ∉ s.val := fun hx => (Finset.notMem_erase x _) (hs.1 hx)
  rw [Finset.card_insert_of_notMem hx, hs.2]
  have := Nat.two_pow_pos k
  omega

noncomputable def q17 (H : q1 (k + 1) V) (x : V) : q3 x k := by
  classical
  let s := Finset.univ.filter fun y => y ∈ H.q38 x k
  have hx : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.q19 x k⟩
  have hs : s.card = 2 ^ k := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact H.q86 x
  refine ⟨s.erase x, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
  · exact Finset.erase_subset_erase _ (Finset.subset_univ s)
  · rw [Finset.card_erase_of_mem hx, hs]

theorem q25 (H : q1 (k + 1) V) (x : V) :
    q12 x (H.q17 x) = H.q38 x k := by
  classical
  ext y
  simp only [q12, q17, Finset.mem_coe, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (he | ⟨_, hy⟩)
    · rw [he]; exact H.q19 x k
    · exact hy
  · intro hy
    by_cases h : y = x
    · exact Or.inl h
    · exact Or.inr ⟨h, hy⟩

theorem q41 {H : q1 (k + 1) V} {x : V}
    {s : q3 x k} (h : H.q38 x k = q12 x s) : H.q17 x = s := by
  have hs := (H.q25 x).trans h
  apply Subtype.ext
  ext y
  have ht := Finset.mem_powersetCard.mp (H.q17 x).property
  have hu := Finset.mem_powersetCard.mp s.property
  by_cases hy : y = x
  · subst y
    exact ⟨fun h => (Finset.notMem_erase _ _) (ht.1 h) |>.elim,
      fun h => (Finset.notMem_erase _ _) (hu.1 h) |>.elim⟩
  · have := Set.ext_iff.mp hs y
    simpa [q12, hy] using this

noncomputable def q14 {x : V} (s : q3 x k)
    (hV : Fintype.card V = 2 ^ (k + 1))
    (L : q1 k (q12 x s)) (R : q1 k ((q12 x s)ᶜ : Set V)) :
    q1 (k + 1) V := by
  classical
  let _ : Nonempty (q12 x s) := ⟨⟨x, q65 x s⟩⟩
  let _ : Nonempty ((q12 x s)ᶜ : Set V) := by
    have hlt : (insert x s.val).card < (Finset.univ : Finset V).card := by
      rw [q42, Finset.card_univ, hV, pow_succ]
      have := Nat.two_pow_pos k
      omega
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨a, ha⟩⟩
  exact (q92 L R).q54 (Equiv.Set.sumCompl (q12 x s))

theorem q40 {x : V} (s : q3 x k) (hV : Fintype.card V = 2 ^ (k + 1))
    (L : q1 k (q12 x s)) (R : q1 k ((q12 x s)ᶜ : Set V))
    {a b : V} (ha : a ∈ q12 x s) (hb : b ∈ q12 x s) :
    (q14 s hV L R).rank a b = L.rank ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp [q14, q54, Equiv.Set.sumCompl_symm_apply_of_mem, ha, hb, q92, q26]

theorem q59 {x : V} (s : q3 x k) (hV : Fintype.card V = 2 ^ (k + 1))
    (L : q1 k (q12 x s)) (R : q1 k ((q12 x s)ᶜ : Set V))
    {a b : V} (ha : a ∉ q12 x s) (hb : b ∉ q12 x s) :
    (q14 s hV L R).rank a b = R.rank ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp [q14, q54, Equiv.Set.sumCompl_symm_apply_of_notMem, ha, hb, q92, q26]

theorem q39 {x : V} (s : q3 x k) (hV : Fintype.card V = 2 ^ (k + 1))
    (L : q1 k (q12 x s)) (R : q1 k ((q12 x s)ᶜ : Set V))
    {a b : V} (ha : a ∈ q12 x s) (hb : b ∉ q12 x s) :
    (q14 s hV L R).rank a b = k + 1 := by
  simp [q14, q54, Equiv.Set.sumCompl_symm_apply_of_mem,
    Equiv.Set.sumCompl_symm_apply_of_notMem, ha, hb, q92, q26]

theorem q51 {x : V} (s : q3 x k)
    (hV : Fintype.card V = 2 ^ (k + 1))
    (L : q1 k (q12 x s)) (R : q1 k ((q12 x s)ᶜ : Set V)) :
    (q14 s hV L R).q17 x = s := by
  apply q41
  ext b
  change (q14 s hV L R).rank x b ≤ k ↔ b ∈ q12 x s
  by_cases hb : b ∈ q12 x s
  · rw [q40 s hV L R (q65 x s) hb]
    simp [L.bound, hb]
  · rw [q39 s hV L R (q65 x s) hb]
    simp [hb]

noncomputable def q58 (H : q1 (k + 1) V) (x : V)
    (s : q3 x k) (hs : H.q17 x = s) : q1 k (q12 x s) :=
  (H.q47 x (Nat.le_succ k)).q54
    (Equiv.setCongr ((H.q25 x).symm.trans (congrArg (q12 x) hs)))

noncomputable def q46 (H : q1 (k + 1) V) (x : V)
    (s : q3 x k) (hs : H.q17 x = s) :
    q1 k ((q12 x s)ᶜ : Set V) := by
  let y := Classical.choose (H.realizes x (k + 1) le_rfl)
  have hy : H.rank x y = k + 1 := Classical.choose_spec (H.realizes x (k + 1) le_rfl)
  exact (H.q47 y (Nat.le_succ k)).q54 (Equiv.setCongr
    ((H.q31 hy).trans (congrArg Set.compl
      ((H.q25 x).symm.trans (congrArg (q12 x) hs)))))

noncomputable def q68 (x : V) (s : q3 x k)
    (hV : Fintype.card V = 2 ^ (k + 1)) :
    {H : q1 (k + 1) V // H.q17 x = s} ≃
      q1 k (q12 x s) × q1 k ((q12 x s)ᶜ : Set V) where
  toFun H := (H.val.q58 x s H.property, H.val.q46 x s H.property)
  invFun P := ⟨q14 s hV P.1 P.2, q51 s hV P.1 P.2⟩
  left_inv := by
    rintro ⟨H, hs⟩
    apply Subtype.ext
    apply q52
    intro a b
    change (q14 s hV (H.q58 x s hs) (H.q46 x s hs)).rank a b =
      H.rank a b
    have he : H.q38 x k = q12 x s :=
      (H.q25 x).symm.trans (congrArg (q12 x) hs)
    have hcross {u v : V} (hu : u ∈ q12 x s) (hv : v ∉ q12 x s) : H.rank u v = k + 1 := by
      have hlt : ¬ H.rank u v ≤ k := by
        intro hp
        have hsame := H.q45 (x := x) hp
        rw [he] at hsame
        exact hv (hsame.mp hu)
      have := H.bound u v
      omega
    by_cases ha : a ∈ q12 x s <;> by_cases hb : b ∈ q12 x s
    · rw [q40 s hV _ _ ha hb]
      rfl
    · rw [q39 s hV _ _ ha hb, hcross ha hb]
    · rw [symmetric _ a b, q39 s hV _ _ hb ha, symmetric H a b, hcross hb ha]
    · rw [q59 s hV _ _ ha hb]
      rfl
  right_inv := by
    rintro ⟨L, R⟩
    apply Prod.ext <;> apply q52 <;> intro a b
    · exact q40 s hV L R a.property b.property
    · exact q59 s hV L R a.property b.property

theorem q77 {x : V} (s : q3 x k) : Fintype.card (q12 x s) = 2 ^ k := by
  calc
    Fintype.card (q12 x s) = Fintype.card ↥(insert x s.val) :=
      Fintype.card_congr (show (q12 x s) ≃ ↥(insert x s.val) from Equiv.refl _)
    _ = 2 ^ k := (Fintype.card_coe _).trans (q42 s)

theorem q69 {x : V} (s : q3 x k) (hV : Fintype.card V = 2 ^ (k + 1)) :
    Fintype.card ((q12 x s)ᶜ : Set V) = 2 ^ k := by
  classical
  have hc := Fintype.card_congr (Equiv.Set.sumCompl (q12 x s))
  rw [Fintype.card_sum, q77 s, hV, pow_succ] at hc
  omega

theorem q91 : ∀ (k : ℕ) {V : Type} [Fintype V],
    Fintype.card V = 2 ^ k → Fintype.card (q1 k V) ≡ 1 [MOD 2] := by
  intro k
  induction k with
  | zero =>
    intro V _ hV
    have hcard : Fintype.card V = 1 := by simpa using hV
    have hsub : Subsingleton V := (Fintype.card_le_one_iff_subsingleton).mp hcard.le
    let H : q1 0 V := {
      rank := fun _ _ => 0
      bound := fun _ _ => le_rfl
      zero_iff := fun _ _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
      symmetric := fun _ _ => rfl
      triangle := fun _ _ _ => le_rfl
      realizes := fun x i hi => ⟨x, (Nat.eq_zero_of_le_zero hi).symm⟩
      no_positive_equilateral := fun _ _ _ h => (h rfl).elim }
    have hsingle : Subsingleton (q1 0 V) :=
      ⟨fun L R => q52 fun a b => (Nat.eq_zero_of_le_zero (L.bound a b)).trans
        (Nat.eq_zero_of_le_zero (R.bound a b)).symm⟩
    let _ : Unique (q1 0 V) := uniqueOfSubsingleton H
    simpa using (Nat.ModEq.refl (n := 2) 1)
  | succ k ih =>
    intro V _ hV
    classical
    have hpos : 0 < Fintype.card V := by rw [hV]; exact Nat.two_pow_pos _
    let x : V := Classical.choice (Fintype.card_pos_iff.mp hpos)
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun H : q1 (k + 1) V => H.q17 x)),
      Fintype.card_sigma]
    have hsum : (∑ s : q3 x k,
        Fintype.card {H : q1 (k + 1) V // H.q17 x = s}) ≡
        (∑ _ : q3 x k, 1) [MOD 2] := by
      apply Nat.ModEq.sum
      intro s _
      rw [Fintype.card_congr (q68 x s hV), Fintype.card_prod]
      exact (ih (q77 s)).mul (ih (q69 s hV))
    apply hsum.trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hV]
    exact q43 k

end q1
section Normalize

open Finset

variable {V : Type} [Fintype V]

noncomputable def q49 (d : V → V → ℕ) : Finset ℕ :=
  Finset.univ.image fun p : V × V => d p.1 p.2

theorem q88 (d : V → V → ℕ) (x y : V) : d x y ∈ q49 d :=
  Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩

noncomputable def q5 (d : V → V → ℕ) (x y : V) : Fin (q49 d).card :=
  ((q49 d).orderIsoOfFin rfl).symm ⟨d x y, q88 d x y⟩

theorem q4 (d : V → V → ℕ) (x y u v : V) :
    q5 d x y ≤ q5 d u v ↔ d x y ≤ d u v := by
  exact (OrderIso.le_iff_le _)

theorem q48 (d : V → V → ℕ) (i : Fin (q49 d).card) :
    ∃ x y, q5 d x y = i := by
  let e := (q49 d).orderIsoOfFin rfl
  obtain ⟨⟨x, y⟩, _, h⟩ := Finset.mem_image.mp (e i).property
  refine ⟨x, y, e.injective ?_⟩
  simp only [q5, e, OrderIso.apply_symm_apply]
  exact Subtype.ext h

theorem q34 (d : V → V → ℕ) (x y : V) (h : d x y = 0) :
    (q5 d x y : ℕ) = 0 := by
  let i : Fin (q49 d).card := ⟨0, (q5 d x y).isLt.pos⟩
  obtain ⟨u, v, huv⟩ := q48 d i
  have hle : q5 d x y ≤ q5 d u v :=
    (q4 _ _ _ _ _).2 (h.symm ▸ Nat.zero_le _)
  rw [huv] at hle
  exact Nat.eq_zero_of_le_zero hle

def q11 (V : Type) := V → V → V → Prop

def q9 (R : q11 V) (x y u v : V) : Prop :=
  ∀ z, R x y z → R u v z

def q53 (R : q11 V) (x y u v : V) : Prop :=
  q9 R x y u v ∧ ¬ q9 R u v x y

def q27 (R : q11 V) (x y u v : V) : Prop :=
  q9 R x y u v ∧ q9 R u v x y

structure q16 (R : q11 V) (a : V) : Prop where
  empty_loops : ∀ x z, ¬ R x x z
  symmetric : ∀ x y z, R x y z → R y x z
  full : ∀ x y, x ≠ y → R x y a
  nested : ∀ x y u v, q9 R x y u v ∨ q9 R u v x y
  triangle : ∀ x y z, q9 R x z x y ∨ q9 R x z y z
  covers : ∀ x y z, ∃ w, q27 R x y z w
  no_equilateral : ∀ x y z, x ≠ y → q27 R x y x z → ¬ q27 R x y y z
  anchored : ∀ x y z, R x y z ↔ q53 R a z x y

noncomputable def q55 (R : q11 V) (x y : V) : Finset V :=
  open Classical in Finset.univ.filter fun z => R x y z

noncomputable def q7 (R : q11 V) (x y : V) : ℕ :=
  (q55 R x y).card

theorem q23 (R : q11 V) (x y u v : V) :
    q55 R x y ⊆ q55 R u v ↔ q9 R x y u v := by
  simp only [Finset.subset_iff, q55, Finset.mem_filter, Finset.mem_univ, true_and, q9]

theorem q8 {R : q11 V} {a : V} (h : q16 R a) (x y u v : V) :
    q7 R x y ≤ q7 R u v ↔ q9 R x y u v := by
  rw [← q23]
  constructor
  · intro hs
    rcases h.nested x y u v with hxy | huv
    · exact (q23 _ _ _ _ _).2 hxy
    · have hsub := (q23 _ _ _ _ _).2 huv
      exact (Finset.eq_of_subset_of_card_le hsub hs).ge
  · exact Finset.card_le_card

theorem q30 {R : q11 V} {a : V} (h : q16 R a) (x : V) :
    q7 R x x = 0 := by
  classical
  simp [q7, q55, h.empty_loops]

theorem q61 {R : q11 V} {a x y : V} (h : q16 R a)
    (hxy : x ≠ y) : 0 < q7 R x y := by
  classical
  exact Finset.card_pos.mpr ⟨a, by simp [q55, h.full x y hxy]⟩

noncomputable def q20 {R : q11 V} {a : V} (h : q16 R a) :
    q1 ((q49 (q7 R)).card - 1) V where
  rank x y := (q5 (q7 R) x y).val
  bound x y := by have := (q5 (q7 R) x y).isLt; omega
  zero_iff x y := by
    constructor
    · intro h0
      by_contra hn
      have hsz := q61 h hn
      have hx := q34 (q7 R) x x (q30 h x)
      have hle : q5 (q7 R) x y ≤ q5 (q7 R) x x := by
        change (q5 (q7 R) x y).val ≤ (q5 (q7 R) x x).val
        omega
      have hc := (q4 _ _ _ _ _).1 hle
      rw [q30 h x] at hc
      omega
    · rintro rfl
      exact q34 (q7 R) x x (q30 h x)
  symmetric x y := by
    have hs := h.symmetric x y
    have ht := h.symmetric y x
    have hxy := (q8 h x y y x).2 hs
    have hyx := (q8 h y x x y).2 ht
    exact congrArg Fin.val (le_antisymm
      ((q4 _ _ _ _ _).2 hxy) ((q4 _ _ _ _ _).2 hyx))
  triangle x y z := by
    rcases h.triangle x y z with hl | hr
    · exact le_trans ((q4 _ _ _ _ _).2 ((q8 h _ _ _ _).2 hl))
        (le_max_left _ _)
    · exact le_trans ((q4 _ _ _ _ _).2 ((q8 h _ _ _ _).2 hr))
        (le_max_right _ _)
  realizes x i hi := by
    have hcard := (q5 (q7 R) x x).isLt
    let j : Fin (q49 (q7 R)).card := ⟨i, by omega⟩
    obtain ⟨u, v, huv⟩ := q48 (q7 R) j
    obtain ⟨y, hxy, hyx⟩ := h.covers u v x
    have heq := le_antisymm
      ((q4 _ _ _ _ _).2 ((q8 h _ _ _ _).2 hyx))
      ((q4 _ _ _ _ _).2 ((q8 h _ _ _ _).2 hxy))
    exact ⟨y, congrArg Fin.val (heq.trans huv)⟩
  no_positive_equilateral x y z hp hxy hyz := by
    have hx : x ≠ y := by
      rintro rfl
      exact hp (q34 _ x x (q30 h x))
    have equal {u v a b : V} (hh : (q5 (q7 R) u v).val =
        (q5 (q7 R) a b).val) : q27 R u v a b := by
      have eq := Fin.ext hh
      exact ⟨(q8 h _ _ _ _).1 ((q4 _ _ _ _ _).1 eq.le),
        (q8 h _ _ _ _).1 ((q4 _ _ _ _ _).1 eq.ge)⟩
    exact h.no_equilateral x y z hx (equal hxy) (equal hyz)

def q2 {k : ℕ} (H : q1 k V) (a : V) : q11 V :=
  fun x y z => H.rank a z < H.rank x y

omit [Fintype V] in
theorem q10 {k : ℕ} (H : q1 k V) (a x y u v : V) :
    q9 (q2 H a) x y u v ↔ H.rank x y ≤ H.rank u v := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨z, hz⟩ := H.realizes a (H.rank u v) (H.bound _ _)
    have h' := h z (show H.rank a z < H.rank x y by omega)
    change H.rank a z < H.rank u v at h'
    omega
  · intro h z hz
    exact lt_of_lt_of_le hz h

omit [Fintype V] in
theorem q70 {k : ℕ} (H : q1 k V) (a : V) :
    q16 (q2 H a) a where
  empty_loops x z := by simp [q2, H.q18]
  symmetric x y z := by simp only [q2, H.symmetric x y, imp_self]
  full x y h := by
    simpa [q2, H.q18] using Nat.pos_of_ne_zero (mt (H.zero_iff x y).1 h)
  nested x y u v := by simpa only [q10] using le_total (H.rank x y) (H.rank u v)
  triangle x y z := by simpa only [q10, le_max_iff] using H.triangle x y z
  covers x y z := by simpa only [q27, q10, le_antisymm_iff] using
    (H.realizes z (H.rank x y) (H.bound _ _)).imp fun _ hh => hh.symm
  no_equilateral x y z hn := by
    simp only [q27, q10, ← le_antisymm_iff]
    exact H.no_positive_equilateral x y z (mt (H.zero_iff x y).1 hn)
  anchored x y z := by
    simp only [q2, q53, q10, not_le]
    exact ⟨fun h => ⟨h.le, h⟩, And.right⟩

theorem q73 {R : q11 V} {a : V} (h : q16 R a) :
    q2 (q20 h) a = R := by
  funext x y z
  apply propext
  rw [h.anchored]
  change (q5 (q7 R) a z).val < (q5 (q7 R) x y).val ↔
    q53 R a z x y
  rw [show (q5 (q7 R) a z).val < (q5 (q7 R) x y).val ↔
      ¬ q5 (q7 R) x y ≤ q5 (q7 R) a z from (not_le).symm]
  rw [q4, q8 h, q53]
  exact ⟨fun hz => ⟨(h.nested a z x y).resolve_right hz, hz⟩, And.right⟩

end Normalize
end SpeckerHierarchy

namespace SpeckerFormula

def q6 {V : Type} [DecidableEq V] (R : V → V → V → Prop) :
    Option V → Option V → Option V → Prop
  | none, none, _ => False
  | some x, some y, none => x ≠ y
  | some _, none, none | none, some _, none => True
  | some x, some y, some z => x ≠ y ∧ R x y z
  | some x, none, some z | none, some x, some z => R x x z

theorem q57 {V : Type} [DecidableEq V] :
    Function.Injective (q6 (V := V)) := by
  intro R S h
  funext x y z
  by_cases hxy : x = y
  · subst y
    exact congrFun (congrFun (congrFun h none) (some x)) (some z)
  · simpa [q6, hxy] using congrFun (congrFun (congrFun h (some x)) (some y)) (some z)

inductive Formula
  | eq : Option ℕ → Option ℕ → Formula
  | rel : Option ℕ → Option ℕ → Option ℕ → Formula
  | neg : Formula → Formula
  | and : Formula → Formula → Formula
  | ex : ℕ → Formula → Formula

def q24 {V : Type} (s : ℕ → Option V) (t : Option ℕ) : Option V :=
  t.bind s

def q28 {V : Type} (R : Option V → Option V → Option V → Prop)
    (s : ℕ → Option V) : Formula → Prop
  | .eq x y => q24 s x = q24 s y
  | .rel x y z => R (q24 s x) (q24 s y) (q24 s z)
  | .neg φ => ¬ q28 R s φ
  | .and φ ψ => q28 R s φ ∧ q28 R s ψ
  | .ex x φ => ∃ b : Option V, q28 R (Function.update s x b) φ

def q85 (A : Finset ℕ) (t : Option ℕ) : Option ℕ :=
  t.bind fun x => if x ∈ A then none else some x

def q15 {V : Type} (A : Finset ℕ) (s : ℕ → V) (x : ℕ) : Option V :=
  if x ∈ A then none else some (s x)

theorem q37 {V : Type} (A : Finset ℕ) (s : ℕ → V) (t : Option ℕ) :
    q24 (q15 A s) t = (q85 A t).map s := by
  cases t with
  | none => rfl
  | some t => by_cases h : t ∈ A <;> simp [q24, q15, q85, h]

private def q62 : MSO := .eq 0 0
private def q63 : MSO := .neg q62

private def q67 : Option ℕ → Option ℕ → MSO
  | none, none => q62
  | some x, some y => .eq x y
  | none, some _ | some _, none => q63

private def q60 : Option ℕ → Option ℕ → Option ℕ → MSO
  | none, none, _ => q63
  | some x, some y, none => .neg (.eq x y)
  | some _, none, none | none, some _, none => q62
  | some x, some y, some z => .conj (.neg (.eq x y)) (.rel x y z)
  | some x, none, some z | none, some x, some z => .rel x x z

private def q93 (φ ψ : MSO) : MSO := .neg (.conj (.neg φ) (.neg ψ))

def q22 (A : Finset ℕ) : Formula → MSO
  | .eq x y => q67 (q85 A x) (q85 A y)
  | .rel x y z => q60 (q85 A x) (q85 A y) (q85 A z)
  | .neg φ => .neg (q22 A φ)
  | .and φ ψ => .conj (q22 A φ) (q22 A ψ)
  | .ex x φ => q93 (q22 (insert x A) φ) (.exFO x (q22 (A.erase x) φ))

private theorem q75 {n : ℕ} (R : Fin n → Fin n → Fin n → Prop)
    (s : ℕ → Fin n) (S : ℕ → Set (Fin n)) (x y : Option ℕ) :
    Sat R (q67 x y) s S ↔ x.map s = y.map s := by
  cases x <;> cases y <;> simp [q67, q62, q63, Sat]

private theorem q72 {n : ℕ} (R : Fin n → Fin n → Fin n → Prop)
    (s : ℕ → Fin n) (S : ℕ → Set (Fin n)) (x y z : Option ℕ) :
    Sat R (q60 x y z) s S ↔ q6 R (x.map s) (y.map s) (z.map s) := by
  cases x <;> cases y <;> cases z <;> simp [q60, q6, q62, q63, Sat]

private theorem q76 {V : Type} (A : Finset ℕ) (s : ℕ → V) (x : ℕ) :
    q15 (insert x A) s = Function.update (q15 A s) x none := by
  ext y
  by_cases h : y = x
  · simp [h, q15]
  · simp [h, q15]

private theorem q78 {V : Type} (A : Finset ℕ) (s : ℕ → V) (x : ℕ) (b : V) :
    q15 (A.erase x) (Function.update s x b) =
      Function.update (q15 A s) x (some b) := by
  ext y
  by_cases h : y = x
  · simp [h, q15]
  · simp [h, q15]

theorem q83 {n : ℕ} (R : Fin n → Fin n → Fin n → Prop)
    (S : ℕ → Set (Fin n)) (φ : Formula) (A : Finset ℕ) (s : ℕ → Fin n) :
    Sat R (q22 A φ) s S ↔ q28 (q6 R) (q15 A s) φ := by
  classical
  induction φ generalizing A s with
  | eq x y => simp [q22, q28, q75, q37]
  | rel x y z => simp [q22, q28, q72, q37]
  | neg φ ih => simp [q22, q28, Sat, ih]
  | and φ ψ ihφ ihψ => simp [q22, q28, Sat, ihφ, ihψ]
  | ex x φ ih =>
    simp only [q22, q93, Sat, not_and_or, not_not, q28, ih, q76, q78]
    constructor
    · rintro (h | ⟨b, hb⟩)
      · exact ⟨none, h⟩
      · exact ⟨some b, hb⟩
    · rintro ⟨b, hb⟩
      cases b with
      | none => exact Or.inl hb
      | some b => exact Or.inr ⟨b, hb⟩

end SpeckerFormula

namespace SpeckerHierarchy

theorem q36 {k : ℕ} {V : Type} (a : V) :
    Function.Injective (fun H : q1 k V => q2 H a) := by
  intro H J h
  change q2 H a = q2 J a at h
  have order_same (x y u v : V) : H.rank x y ≤ H.rank u v ↔ J.rank x y ≤ J.rank u v := by
    rw [← q10 H a, ← q10 J a, h]
  let rep (i : Fin (k + 1)) : V := Classical.choose (H.realizes a i.val (Nat.le_of_lt_succ i.isLt))
  have hrep (i : Fin (k + 1)) : H.rank a (rep i) = i.val :=
    Classical.choose_spec (H.realizes a i.val (Nat.le_of_lt_succ i.isLt))
  let labels (i : Fin (k + 1)) : Fin (k + 1) := ⟨J.rank a (rep i), Nat.lt_succ_of_le (J.bound _ _)⟩
  have hmono : StrictMono labels := by
    intro i j hij
    change J.rank a (rep i) < J.rank a (rep j)
    rw [← not_le, ← order_same, hrep, hrep]
    exact not_le_of_gt hij
  have hl : labels = id := hmono.eq_id
  apply q1.q52
  intro x y
  let i : Fin (k + 1) := ⟨H.rank x y, Nat.lt_succ_of_le (H.bound x y)⟩
  have hJ : J.rank a (rep i) = J.rank x y := by
    apply le_antisymm
    · exact (order_same _ _ _ _).mp (by rw [hrep])
    · exact (order_same _ _ _ _).mp (by rw [hrep])
  have hin : J.rank a (rep i) = H.rank x y := congrArg Fin.val (congrFun hl i)
  exact hin.symm.trans hJ

end SpeckerHierarchy

namespace SpeckerFormula

open SpeckerHierarchy

def q71 (i : ℕ) (φ : Formula) : Formula := .neg (.ex i (.neg φ))
def q74 (φ ψ : Formula) : Formula := .neg (.and φ (.neg ψ))
def orF (φ ψ : Formula) : Formula := .neg (.and (.neg φ) (.neg ψ))
def q94 (φ ψ : Formula) : Formula := .and (q74 φ ψ) (q74 ψ φ)

theorem q79 {V : Type} (R : q11 (Option V)) (s : ℕ → Option V) (i : ℕ)
    (φ : Formula) : q28 R s (q71 i φ) ↔ ∀ z, q28 R (Function.update s i z) φ := by
  classical
  simp [q71, q28]

theorem q66 {V : Type} (R : q11 (Option V)) (s : ℕ → Option V) (φ ψ : Formula) :
    q28 R s (q74 φ ψ) ↔ (q28 R s φ → q28 R s ψ) := by
  classical
  simp only [q74, q28, not_and, not_not]

theorem q90 {V : Type} (R : q11 (Option V)) (s : ℕ → Option V) (φ ψ : Formula) :
    q28 R s (orF φ ψ) ↔ (q28 R s φ ∨ q28 R s ψ) := by
  classical
  simp only [orF, q28, not_and_or, not_not]

theorem q89 {V : Type} (R : q11 (Option V)) (s : ℕ → Option V) (φ ψ : Formula) :
    q28 R s (q94 φ ψ) ↔ (q28 R s φ ↔ q28 R s ψ) := by
  change (q28 R s (q74 φ ψ) ∧ q28 R s (q74 ψ φ)) ↔ _
  rw [q66, q66]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

def q80 (x y u v : Option ℕ) : Formula :=
  q71 4 (q74 (.rel x y (some 4)) (.rel u v (some 4)))

def q87 (x y u v : Option ℕ) : Formula :=
  .and (q80 x y u v) (q80 u v x y)

def ltF (x y u v : Option ℕ) : Formula :=
  .and (q80 x y u v) (.neg (q80 u v x y))

def q82 (l : List ℕ) (φ : Formula) : Formula := l.foldr q71 φ

def q33 : Formula :=
  let x := some 0
  let y := some 1
  let z := some 2
  let w := some 3
  .and (q82 [0, 2] (.neg (.rel x x z))) <|
  .and (q82 [0, 1, 2] (q74 (.rel x y z) (.rel y x z))) <|
  .and (q82 [0, 1] (q74 (.neg (.eq x y)) (.rel x y none))) <|
  .and (q82 [0, 1, 2, 3] (orF (q80 x y z w) (q80 z w x y))) <|
  .and (q82 [0, 1, 2] (orF (q80 x z x y) (q80 x z y z))) <|
  .and (q82 [0, 1, 2] (.ex 3 (q87 x y z w))) <|
  .and (q82 [0, 1, 2] (q74 (.neg (.eq x y))
    (q74 (q87 x y x z) (.neg (q87 x y y z))))) <|
    q82 [0, 1, 2] (q94 (.rel x y z) (ltF none z x y))

theorem q64 {V : Type} (R : q11 (Option V)) (s : ℕ → Option V) :
    q28 R s q33 ↔ q16 R none := by
  classical
  simp (discharger := omega) only [q33, q82, List.foldr_cons,
    List.foldr_nil, q79, q66, q90, q89, q87, ltF, q80,
    q28, q24, Option.bind_none, Option.bind_some, Function.update_apply, if_neg]
  change
    ((∀ x z, ¬ R x x z) ∧
      (∀ x y z, R x y z → R y x z) ∧
      (∀ x y, x ≠ y → R x y none) ∧
      (∀ x y u v, q9 R x y u v ∨ q9 R u v x y) ∧
      (∀ x y z, q9 R x z x y ∨ q9 R x z y z) ∧
      (∀ x y z, ∃ w, q27 R x y z w) ∧
      (∀ x y z, x ≠ y → q27 R x y x z → ¬ q27 R x y y z) ∧
      (∀ x y z, R x y z ↔ q53 R none z x y)) ↔ q16 R none
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  · intro h
    exact ⟨h.empty_loops, h.symmetric, h.full, h.nested, h.triangle,
      h.covers, h.no_equilateral, h.anchored⟩

def sentence : MSO := q22 ∅ q33

theorem q32 {n : ℕ} (R : Fin n → Fin n → Fin n → Prop)
    (s : ℕ → Fin n) (S : ℕ → Set (Fin n)) :
    Sat R sentence s S ↔ q16 (q6 R) none :=
  (q83 R S q33 ∅ s).trans (q64 _ _)

theorem isSentence : IsSentence sentence := by
  intro n R v w V W
  rw [q32, q32]

end SpeckerFormula

namespace SpeckerFormula

open SpeckerHierarchy

def q29 {V : Type} [DecidableEq V] {k : ℕ} (H : q1 k (Option V)) :
    V → V → V → Prop :=
  fun x y z => if x = y then q2 H none none (some x) (some z)
    else q2 H none (some x) (some y) (some z)

theorem q35 {V : Type} [DecidableEq V] {k : ℕ} (H : q1 k (Option V)) :
    q6 (q29 H) = q2 H none := by
  funext x y z
  apply propext
  have hp {a b : Option V} (h : a ≠ b) : 0 < H.rank a b :=
    Nat.pos_of_ne_zero (mt (H.zero_iff a b).1 h)
  cases x <;> cases y <;> cases z
  · simp [q6, q2, H.q18]
  · simp [q6, q2, H.q18]
  · simp [q6, q2, H.q18, hp]
  · simp [q6, q29]
  · simp [q6, q2, H.q18, hp]
  · simp [q6, q29, q2, H.symmetric]
  · rename_i x y
    by_cases h : x = y
    · subst y
      simp [q6, q2, H.q18]
    · simp [q6, q2, H.q18, h]
      exact hp (fun he => h (Option.some.inj he))
  · rename_i x y z
    by_cases h : x = y
    · subst y
      simp [q6, q2, H.q18]
    · simp [q6, q29, h]

def q44 {V : Type} {i j : ℕ} (h : i = j) (H : q1 i V) : q1 j V :=
  h ▸ H

theorem q50 {V : Type} {i j : ℕ} (h : i = j) (H : q1 i V) (x y : V) :
    (q44 h H).rank x y = H.rank x y := by cases h; rfl

theorem q84 {i j : ℕ} (h : (2 : ℕ) ^ i = 2 ^ j) : i = j := by
  rcases lt_trichotomy i j with hlt | he | hgt
  · have hp := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).2 hlt
    omega
  · exact he
  · have hp := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).2 hgt
    omega

noncomputable def q13 {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (hcard : Fintype.card (Option V) = 2 ^ k)
    (R : V → V → V → Prop) (hR : q16 (q6 R) none) : q1 k (Option V) :=
  q44 (q84 ((q1.q81 (q20 hR)).symm.trans hcard))
    (q20 hR)

theorem q21 {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (hcard : Fintype.card (Option V) = 2 ^ k)
    (R : V → V → V → Prop) (hR : q16 (q6 R) none) :
    q2 (q13 hcard R hR) none = q6 R := by
  rw [← q73 hR]
  funext x y z
  simp only [q13, q2, q50]

noncomputable def q56 {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (hcard : Fintype.card (Option V) = 2 ^ k) :
    {R : V → V → V → Prop // q16 (q6 R) none} ≃ q1 k (Option V) where
  toFun R := q13 hcard R.val R.property
  invFun H := ⟨q29 H, by rw [q35]; exact q70 H none⟩
  left_inv R := by
    apply Subtype.ext
    apply q57
    change q6 (q29 (q13 hcard R.val R.property)) = q6 R.val
    rw [q35, q21]
  right_inv H := by
    apply q36 none
    change q2 (q13 hcard (q29 H) _) none =
      q2 H none
    rw [q21, q35]

theorem models_on_power (n : ℕ) (h : ∃ k : ℕ, n + 2 = 2 ^ k) :
    f sentence n % 2 = 1 := by
  obtain ⟨k, hk⟩ := h
  have hcard : Fintype.card (Option (Fin (n + 1))) = 2 ^ k := by simpa using hk
  let e := (Equiv.subtypeEquivRight
    (fun R => q32 (n := n + 1) R (fun _ => 0) (fun _ => ∅))).trans
      (q56 hcard)
  have hc : f sentence n = Fintype.card (q1 k (Option (Fin (n + 1)))) := by
    unfold f
    rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr e).trans Nat.card_eq_fintype_card
  rw [hc]
  exact q1.q91 k hcard

theorem models_off_powers (n : ℕ) (h : ¬ ∃ k : ℕ, n + 2 = 2 ^ k) :
    f sentence n % 2 = 0 := by
  have hm : {R : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Prop |
      Sat R sentence (fun _ => 0) (fun _ => ∅)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro R hR
    have hl := (q32 R _ _).1 hR
    have hc := q1.q81 (q20 hl)
    apply h
    exact ⟨_, by simpa using hc⟩
  simp [f, hm]

end SpeckerFormula

theorem OMA.disproof :
    ¬ (type_of% @OMA.S_opg_blatter_specker_theorem_for_ternary_relations.main) := by
  intro h
  exact SpeckerHierarchy.not_periodic_pow_support
    (f SpeckerFormula.sentence) SpeckerFormula.models_on_power SpeckerFormula.models_off_powers
    (h SpeckerFormula.sentence SpeckerFormula.isSentence 2 (by decide))
