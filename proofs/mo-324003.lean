import OMAStatements.S_mo_324003
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Exact growth scans and the last layer of a half-sized alphabet

For each missed product y the permutation x ↦ x⁻¹y must exchange the
alphabet with its complement. Comparing two such permutations describes
the whole last layer. Comparing two alphabets for the same permutation
compresses each of them to half as many membership bits, one bit fixed.
-/

open Finset OMA.S_mo_324003
namespace CayleyScan

variable {G : Type*} [Group G] [DecidableEq G]
variable (S : Finset G)

lemma product_mem {A B : Finset G} {z : G} :
    z ∈ expand A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = z := by
  simp only [expand, mem_biUnion, mem_image]

lemma earlier (n : ℕ) : past S (n+1) = past S n ∪ layer S n := rfl

lemma forward (n : ℕ) : past S n ⊆ past S (n+1) := by
  rw [earlier]
  exact subset_union_left

lemma fresh (n : ℕ) : Disjoint (past S n) (layer S n) := by
  cases n with
  | zero => simp [past, scan]
  | succ n =>
    change Disjoint (past S (n+1)) (expand S (layer S n) \ past S (n+1))
    exact disjoint_sdiff_self_right

-- Expanding only the latest layer gives the same ball as expanding all layers.
lemma ball (n : ℕ) : past S (n+1) = insert 1 (expand S (past S n)) := by
  induction n with
  | zero =>
    change (∅ ∪ {1} : Finset G) = insert 1 (expand S ∅)
    ext x
    simp [product_mem]
  | succ n ih =>
    have step : past S (n+2) = past S (n+1) ∪ expand S (layer S n) := by
      rw [earlier S (n+1)]
      change past S (n+1) ∪ (expand S (layer S n) \ past S (n+1)) = _
      ext x
      simp only [mem_union, mem_sdiff]
      tauto
    have split : expand S (past S (n+1)) =
        expand S (past S n) ∪ expand S (layer S n) := by
      rw [earlier]
      ext x
      simp only [product_mem, mem_union]
      constructor
      · rintro ⟨a, ha, b, hb | hb, e⟩
        · exact Or.inl ⟨a, ha, b, hb, e⟩
        · exact Or.inr ⟨a, ha, b, hb, e⟩
      · rintro (⟨a, ha, b, hb, e⟩ | ⟨a, ha, b, hb, e⟩)
        · exact ⟨a, ha, b, Or.inl hb, e⟩
        · exact ⟨a, ha, b, Or.inr hb, e⟩
    rw [step, split, ih]
    ext x
    simp only [mem_insert, mem_union, or_assoc]

lemma words (n : ℕ) (x : G) : x ∈ past S n ↔ Before S n x := by
  induction n generalizing x with
  | zero =>
    change x ∈ (∅ : Finset G) ↔ _
    simp [Before]
  | succ n ih =>
    rw [ball, mem_insert, product_mem]
    constructor
    · rintro (rfl | ⟨a, ha, b, hb, rfl⟩)
      · exact ⟨[], by simp, by simp, by simp⟩
      obtain ⟨w, hw, rfl, hn⟩ := (ih b).mp hb
      exact ⟨a :: w, by simp [ha]; exact hw, List.prod_cons, Nat.succ_lt_succ hn⟩
    · rintro ⟨w, hw, rfl, hn⟩
      cases w with
      | nil => exact Or.inl rfl
      | cons a w =>
        exact Or.inr ⟨a, hw a (by simp), w.prod, (ih _).mpr
          ⟨w, fun b hb => hw b (List.mem_cons_of_mem a hb), rfl,
           Nat.lt_of_succ_lt_succ hn⟩, List.prod_cons.symm⟩

lemma first (n : ℕ) (x : G) : x ∈ layer S n ↔ Shortest S n x := by
  rw [Shortest, ← words, ← words, earlier, mem_union]
  exact ⟨fun h => ⟨Or.inr h, fun e => disjoint_left.mp (fresh S n) e h⟩,
    fun h => h.1.resolve_left h.2⟩

lemma total (n : ℕ) : ∑ i ∈ range n, (layer S i).card = (past S n).card := by
  induction n with
  | zero => simp [past, scan]
  | succ n ih => rw [sum_range_succ, ih, earlier, card_union_of_disjoint (fresh S n)]

variable {A B : Finset G} {y z : G}

lemma radius_one (h1 : (1 : G) ∈ A) : past A 2 = A := by
  rw [ball A 1]
  have base : past A 1 = {1} := by simp [past, scan]
  rw [base]
  ext x
  simp [product_mem]
  exact fun e => e ▸ h1

lemma radius_two (h1 : (1 : G) ∈ A) : past A 3 = expand A A := by
  rw [ball A 2, radius_one h1]
  exact insert_eq_of_mem (product_mem.mpr ⟨1, h1, 1, h1, one_mul 1⟩)

lemma translated_card (A : Finset G) (y : G) :
    (A.image fun x => x⁻¹ * y).card = A.card := by
  apply card_image_of_injective
  exact fun _ _ e => inv_injective (mul_right_cancel e)

variable [Fintype G]

lemma counts (n : ℕ) : growth S n = (layer S n).card := by
  unfold growth
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, first]

lemma progress (hg : Generates S) (n : ℕ) (h : past S n ≠ univ) :
    (past S n).card < (past S (n+1)).card := by
  apply card_lt_card
  refine ssubset_def.mpr ⟨forward S n, fun back => h ?_⟩
  have stable : ∀ m, past S m ⊆ past S n := by
    intro m
    induction m with
    | zero => exact empty_subset _
    | succ m ih =>
      intro x hx
      apply back
      rw [ball, mem_insert, product_mem] at hx ⊢
      rcases hx with hx | ⟨a, ha, b, hb, e⟩
      · exact Or.inl hx
      · exact Or.inr ⟨a, ha, b, ih hb, e⟩
  apply eq_univ_of_forall
  intro x
  obtain ⟨m, hm⟩ := hg x
  exact stable m ((words S m x).mpr hm)

lemma cutoff (n : ℕ) (hn : Fintype.card G ≤ n) :
    past S n = univ ↔ Generates S := by
  constructor
  · intro e x
    exact ⟨n, (words S n x).mp (by rw [e]; exact mem_univ _)⟩
  intro hg
  have bound : ∀ j, past S j ≠ univ → j < (past S (j+1)).card := by
    intro j
    induction j with
    | zero => exact fun h => Nat.zero_le _ |>.trans_lt (progress S hg 0 h)
    | succ j ih =>
      intro h
      have h' : past S j ≠ univ := fun e =>
        h (eq_univ_of_forall fun x => forward S j (by rw [e]; exact mem_univ x))
      exact lt_of_le_of_lt (ih h') (progress S hg _ h)
  by_contra bad
  exact (not_lt.mpr ((card_le_univ _).trans hn)) (bound n bad)

lemma budget (hg : Generates S) :
    (∀ n ≥ Fintype.card G, growth S n = 0) ∧
    (∑ i ∈ range (Fintype.card G), S.card * (layer S i).card) =
      S.card * Fintype.card G := by
  constructor
  · intro n hn
    rw [counts, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    exact disjoint_left.mp (fresh S n) (by rw [(cutoff S n hn).mpr hg]; exact mem_univ x) hx
  · rw [← mul_sum, total, (cutoff S _ le_rfl).mpr hg, card_univ]

lemma census (F : Finset (Finset G)) (v : ℕ → ℕ) :
    histogram F v = frequency F v := by
  classical
  unfold histogram frequency
  apply congrArg Finset.card
  apply filter_congr
  intro A _
  simp only [cutoff A _ le_rfl, counts]

lemma half_data (ha : A ∈ halves G) :
    1 ∈ A ∧ A.card + A.card = Fintype.card G ∧ Generates A := by
  obtain ⟨_, h1, hsize, hgen⟩ := mem_filter.mp ha
  exact ⟨h1, hsize, (cutoff A _ le_rfl).mp hgen⟩

-- If y is absent, x ↦ x⁻¹y embeds the first factor into the
-- complement of the second. At equality this covers the complement.
lemma blocking (h : y ∉ expand A B) : A.image (fun x => x⁻¹ * y) ⊆ Bᶜ := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
  exact mem_compl.mpr fun e => h (product_mem.mpr ⟨a, ha, _, e, mul_inv_cancel_left _ _⟩)

lemma three_steps (ha : A ∈ halves G) : past A 4 = univ := by
  obtain ⟨h1, hsize, hgen⟩ := half_data ha
  have proper : past A 2 ≠ univ := by
    rw [radius_one h1]
    intro eq
    have hp := card_pos.mpr (show A.Nonempty from ⟨1, h1⟩)
    have hc : A.card = Fintype.card G := by rw [eq, card_univ]
    omega
  have more := progress A hgen 2 proper
  rw [radius_one h1] at more
  change A.card < (past A 3).card at more
  apply eq_univ_of_forall
  intro x
  rw [ball A 3, mem_insert]
  right
  by_contra hx
  have bound := card_le_card (blocking hx)
  rw [translated_card, card_compl] at bound
  have cap := card_le_univ (past A 3)
  omega

lemma missing (ha : A ∈ halves G) (x : G) :
    x ∈ layer A 3 ↔ x ∉ expand A A := by
  have eq := earlier A 3
  rw [three_steps ha] at eq
  rw [← radius_two (half_data ha).1]
  constructor
  · exact fun hx he => disjoint_left.mp (fresh A 3) he hx
  · intro h
    exact (mem_union.mp (eq ▸ mem_univ x : x ∈ past A 3 ∪ layer A 3)).resolve_left h

lemma exchange (ha : A ∈ halves G) (hy : y ∈ layer A 3) (x : G) :
    x ∈ A ↔ x⁻¹ * y ∉ A := by
  have hsize := (half_data ha).2.1
  have eq := eq_of_subset_of_card_le (blocking ((missing ha y).mp hy))
    (by rw [translated_card, card_compl]; omega)
  rw [← mem_compl, ← eq]
  constructor
  · exact fun h => mem_image.mpr ⟨x, h, rfl⟩
  · intro h
    obtain ⟨a, ha', e⟩ := mem_image.mp h
    have : a = x := inv_injective (mul_right_cancel e)
    exact this ▸ ha'

lemma last_coset (ha : A ∈ halves G) (hy : y ∈ layer A 3) :
    layer A 3 = (periods A).image (· * y) := by
  ext z
  constructor
  · intro hz
    refine mem_image.mpr ⟨z * y⁻¹, mem_filter.mpr ⟨mem_univ _, ?_⟩, inv_mul_cancel_right _ _⟩
    intro a ha'
    rw [exchange ha hz]
    simpa [mul_assoc] using (exchange ha hy a).mp ha'
  · intro hz
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hz
    have perm : A.image (h * ·) = A := by
      apply eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨a, ha', rfl⟩ := mem_image.mp hb
        exact (mem_filter.mp hh).2 a ha'
      · rw [card_image_of_injective A (fun _ _ e => mul_left_cancel e)]
    rw [missing ha]
    intro he
    obtain ⟨a, ha', b, hb, e⟩ := product_mem.mp he
    obtain ⟨c, hc, rfl⟩ := mem_image.mp (show a ∈ A.image (h * ·) from perm.symm ▸ ha')
    rw [mul_assoc] at e
    exact (missing ha y).mp hy (product_mem.mpr ⟨c, hc, b, hb, mul_left_cancel e⟩)

-- For a fixed y choose one witness A. Every other witness B is
-- determined by its trace on A without the identity. Outside A,
-- membership in B is the opposite of membership of x⁻¹y inside A.
def fibre (y : G) : Finset (Finset G) :=
  (halves G).filter fun A => y ∈ layer A 3

lemma read_bit (ha : A ∈ fibre y) (hb : B ∈ fibre y) (x : G) :
    x ∈ B ↔ x = 1 ∨ x ∈ B ∩ A.erase 1 ∨
      (x ∉ A ∧ x⁻¹ * y ≠ 1 ∧ x⁻¹ * y ∉ B ∩ A.erase 1) := by
  obtain ⟨ha, hya⟩ := mem_filter.mp ha
  obtain ⟨hb, hyb⟩ := mem_filter.mp hb
  have h1 := (half_data hb).1
  by_cases e : x = 1
  · simp [e, h1]
  by_cases h : x ∈ A
  · simp [h, e]
  have hi : x⁻¹ * y ∈ A := by
    by_contra t
    exact h ((exchange ha hya x).mpr t)
  rw [exchange hb hyb x]
  by_cases f : x⁻¹ * y = 1
  · simp [f, h1, h, e]
  · simp [h, e, f, hi]

lemma fibre_le (y : G) :
    (fibre y).card ≤ 2 ^ (Fintype.card G / 2 - 1) := by
  by_cases h : (fibre y).Nonempty
  · obtain ⟨A, ha⟩ := h
    obtain ⟨h1, hsize, _⟩ := half_data (mem_filter.mp ha).1
    have card : (A.erase 1).card = Fintype.card G / 2 - 1 := by
      rw [card_erase_of_mem h1]
      omega
    rw [← card, ← card_powerset]
    refine card_le_card_of_injOn (fun B => B ∩ A.erase 1) ?_ ?_
    · exact fun _ _ => mem_powerset.mpr inter_subset_right
    · intro B hb C hc e
      change B ∩ A.erase 1 = C ∩ A.erase 1 at e
      ext x
      rw [read_bit ha hb x, read_bit ha hc x, e]
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

lemma tail_mass (G : Type*) [Group G] [DecidableEq G] [Fintype G] :
    (∑ A ∈ halves G, growth A 3) ≤
      (Fintype.card G - 1) * 2 ^ (Fintype.card G / 2 - 1) := by
  have row (A : Finset G) (ha : A ∈ halves G) :
      growth A 3 = ∑ y ∈ (univ : Finset G).erase 1,
        if y ∈ layer A 3 then 1 else 0 := by
    have h1 := (half_data ha).1
    have ht : (1 : G) ∉ layer A 3 := by
      rw [missing ha]
      exact not_not.mpr (product_mem.mpr ⟨1, h1, 1, h1, one_mul 1⟩)
    have he : ((univ : Finset G).erase 1).filter (fun y => y ∈ layer A 3) = layer A 3 := by
      ext x
      simp only [mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨And.right, fun hx => ⟨fun h => ht (h ▸ hx), hx⟩⟩
    rw [counts, ← card_filter, he]
  rw [sum_congr rfl row, sum_comm]
  calc
    _ ≤ ∑ _y ∈ (univ : Finset G).erase 1, 2 ^ (Fintype.card G / 2 - 1) := by
      apply sum_le_sum
      intro y _
      rw [← card_filter]
      exact fibre_le y
    _ = _ := by
      rw [sum_const_nat (fun _ _ => rfl), card_erase_of_mem (mem_univ _), card_univ]

end CayleyScan

open CayleyScan

theorem OMA.solution : type_of% @OMA.S_mo_324003.main := by
  intro G _ _ _
  exact ⟨first, fun S => budget S, census, fun _ ha =>
    ⟨three_steps ha, fun _ hy => last_coset ha hy⟩, tail_mass G⟩
