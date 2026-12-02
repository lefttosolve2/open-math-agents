import OMAStatements.S_mo_361395

namespace MO361395Proof

open Finset OMA.S_mo_361395

variable {k : ℕ} (a : Fin k → ℕ) (c d : ℕ)

/-- All solutions of `∑ aᵢ xᵢ = c` (finite since every `aᵢ ≥ 1`). -/
def T : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => range (c + 1)).filter (fun x => ∑ i, a i * x i = c)

lemma mem_T (ha : ∀ i, 1 ≤ a i) (x : Fin k → ℕ) : x ∈ T a c ↔ ∑ i, a i * x i = c := by
  unfold T
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => mem_range.2 ?_, h⟩
    have h1 : a i * x i ≤ ∑ j, a j * x j := by
      rw [← add_sum_erase _ _ (mem_univ i)]; exact Nat.le_add_right _ _
    have h2 : x i ≤ a i * x i := Nat.le_mul_of_pos_left _ (ha i)
    omega

def shift (A : Finset (Fin k)) (x : Fin k → ℕ) : Fin k → ℕ :=
  fun i => if i ∈ A then x i - (d + 1) else x i

def unshift (A : Finset (Fin k)) (y : Fin k → ℕ) : Fin k → ℕ :=
  fun i => if i ∈ A then y i + (d + 1) else y i

lemma sum_shift (A : Finset (Fin k)) (x : Fin k → ℕ) (hx : ∀ i ∈ A, d < x i) :
    ((∑ i, a i * shift d A x i : ℕ) : ℤ) =
      ((∑ i, a i * x i : ℕ) : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ) := by
  push_cast
  rw [mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ A),
    ← sum_filter_add_sum_filter_not univ (· ∈ A) (f := fun i => (a i : ℤ) * (x i : ℤ))]
  have hA : univ.filter (· ∈ A) = A := by ext; simp
  rw [hA]
  have e1 : ∑ i ∈ A, (a i : ℤ) * ((shift d A x i : ℕ) : ℤ) =
      ∑ i ∈ A, ((a i : ℤ) * (x i : ℤ) - (d + 1) * (a i : ℤ)) := by
    refine sum_congr rfl fun i hi => ?_
    simp only [shift, if_pos hi]
    rw [Nat.cast_sub (by have := hx i hi; omega)]; push_cast; grind
  have e2 : ∑ i ∈ univ.filter (fun i => i ∉ A), (a i : ℤ) * ((shift d A x i : ℕ) : ℤ) =
      ∑ i ∈ univ.filter (fun i => i ∉ A), (a i : ℤ) * (x i : ℤ) := by
    refine sum_congr rfl fun i hi => ?_
    simp only [shift, if_neg (mem_filter.1 hi).2]
  rw [e1, e2, sum_sub_distrib]; grind

lemma sum_unshift (A : Finset (Fin k)) (y : Fin k → ℕ) :
    ((∑ i, a i * unshift d A y i : ℕ) : ℤ) =
      ((∑ i, a i * y i : ℕ) : ℤ) + (d + 1) * ∑ i ∈ A, (a i : ℤ) := by
  push_cast
  rw [mul_sum, ← sum_filter_add_sum_filter_not univ (· ∈ A),
    ← sum_filter_add_sum_filter_not univ (· ∈ A) (f := fun i => (a i : ℤ) * (y i : ℤ))]
  have hA : univ.filter (· ∈ A) = A := by ext; simp
  rw [hA]
  have e1 : ∑ i ∈ A, (a i : ℤ) * ((unshift d A y i : ℕ) : ℤ) =
      ∑ i ∈ A, ((a i : ℤ) * (y i : ℤ) + (d + 1) * (a i : ℤ)) := by
    refine sum_congr rfl fun i hi => ?_
    simp only [unshift, if_pos hi]; push_cast; grind
  have e2 : ∑ i ∈ univ.filter (fun i => i ∉ A), (a i : ℤ) * ((unshift d A y i : ℕ) : ℤ) =
      ∑ i ∈ univ.filter (fun i => i ∉ A), (a i : ℤ) * (y i : ℤ) := by
    refine sum_congr rfl fun i hi => ?_
    simp only [unshift, if_neg (mem_filter.1 hi).2]
  rw [e1, e2, sum_add_distrib]; grind

lemma card_shifted (ha : ∀ i, 1 ≤ a i) (A : Finset (Fin k)) :
    ((T a c).filter (fun x => ∀ i ∈ A, d < x i)).card =
      f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) := by
  unfold f
  set TA := (T a c).filter (fun x => ∀ i ∈ A, d < x i)
  have hset : {y : Fin k → ℕ | ((∑ i, a i * y i : ℕ) : ℤ) = (c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)} =
      ↑(TA.image (shift d A)) := by
    ext y
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe, TA, mem_filter, mem_T a c ha]
    constructor
    · intro hy
      refine ⟨unshift d A y, ⟨?_, fun i hi => by simp only [unshift, if_pos hi]; omega⟩, ?_⟩
      · have := sum_unshift a d A y
        rw [hy] at this
        exact_mod_cast (show ((∑ i, a i * unshift d A y i : ℕ) : ℤ) = c by rw [this]; grind)
      · funext i; by_cases hi : i ∈ A <;> simp [shift, unshift, hi]
    · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
      rw [sum_shift a d A x hxA, hx]
  rw [hset, Set.ncard_coe_finset, card_image_of_injOn]
  intro x hx x' hx' h
  simp only [mem_coe, TA, mem_filter] at hx hx'
  funext i
  have := congrFun h i
  by_cases hi : i ∈ A
  · simp only [shift, if_pos hi] at this
    have h1 := hx.2 i hi; have h2 := hx'.2 i hi; omega
  · simpa [shift, hi] using this

lemma alt_sum (B : Finset (Fin k)) :
    ∑ t ∈ B.powerset, ((-1 : ℤ) ^ t.card) = if B = ∅ then 1 else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [disjoint_left]
      intro t ht ht'
      obtain ⟨u, -, rfl⟩ := mem_image.1 ht'
      exact ha (mem_powerset.1 ht (mem_insert_self a u))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset (Fin k))) := by
      intro t ht t' ht' h
      have h1 : a ∉ t := fun h => ha (mem_powerset.1 ht h)
      have h2 : a ∉ t' := fun h => ha (mem_powerset.1 ht' h)
      have := congrArg (fun u => Finset.erase u a) h
      simpa [erase_insert h1, erase_insert h2] using this
    rw [powerset_insert, sum_union hdisj, sum_image hinj, if_neg (Finset.insert_ne_empty a s)]
    have h2 : ∑ t ∈ s.powerset, (-1 : ℤ) ^ (insert a t).card =
        - ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun t ht => ?_
      rw [card_insert_of_notMem (fun h => ha (mem_powerset.1 ht h)), pow_succ]
      grind
    rw [h2]; grind

theorem solve : ∀ (k d c : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i) →
      (({x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c}.ncard : ℕ) : ℤ) =
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1) ^ A.card * (f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) : ℤ) := by
  intro k d c a ha
  have hset : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c} =
      ↑((T a c).filter (fun x => ∀ i, x i ≤ d)) := by
    ext x; simp only [Set.mem_ofPred_eq, coe_filter, mem_T a c ha]; tauto
  rw [hset, Set.ncard_coe_finset]
  simp_rw [← card_shifted a c d ha]
  -- indicator of "no bad coordinate" as an alternating sum over subsets of the bad set
  have key : ∀ x : Fin k → ℕ, (if ∀ i, x i ≤ d then (1 : ℤ) else 0) =
      ∑ A ∈ (univ : Finset (Fin k)).powerset,
        (if ∀ i ∈ A, d < x i then (-1 : ℤ) ^ A.card else 0) := by
    intro x
    set B := univ.filter (fun i => d < x i)
    have hB : (∀ i, x i ≤ d) ↔ B = ∅ := by
      rw [filter_eq_empty_iff]; simp only [mem_univ, true_implies, not_lt]
    rw [← sum_filter]
    have hpw : (univ : Finset (Fin k)).powerset.filter (fun A => ∀ i ∈ A, d < x i) = B.powerset := by
      ext A; simp only [mem_filter, mem_powerset, true_and, B, subset_iff, mem_univ]
      exact ⟨fun h => h.2, fun h => ⟨fun _ _ => trivial, h⟩⟩
    rw [hpw, alt_sum]
    by_cases h : ∀ i, x i ≤ d
    · rw [if_pos h, if_pos (hB.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hB.2 h'))]
  rw [card_filter]
  push_cast
  rw [sum_congr rfl fun x _ => key x, sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [card_filter]; push_cast
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

end MO361395Proof

theorem OMA.solution : type_of% @OMA.S_mo_361395.main := MO361395Proof.solve
