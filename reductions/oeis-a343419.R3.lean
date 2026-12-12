import OMAStatements.S_oeis_a343419

-- Credit: @DoyeonKim3604
-- Source: https://lefttosolve.com/p/oeis-a343419 (via LTS Wiki, #1641924, #2396973, #2396976, #2397225)

/-
  Stratify by the first missing positive and negative differences m,b.
  Both orientations are counted. H1 covers the rigid edge m+b=n+1
  (and the empty region below it). It admits a proof by cutting
  the cycles of translation by m modulo m+b.
  H2 compares the entire interior after summation. The stronger
  pointwise inequality fails for (n,m,b) = (171,57,117): 214 > 213+0.
  This does not refute the original doubling conjecture.
  H3 is the outer transfer of #2396973 and #2396976.
  To add them, use one copy of size n-1 at identical minima and
  another with both minima decreased by one. Their complements
  have different thresholds, as reflected in H3.
-/

namespace OMA.R_oeis_a343419_R3
open OMA.S_oeis_a343419
open scoped Classical

def H1 : Prop :=
  let T (j : ℕ) := (Finset.univ : Finset (Equiv.Perm (Fin j))).image (diffSet j)
  let P (D : Finset ℤ) (x : ℕ × ℕ) :=
    x.1 ≠ x.2 ∧ (x.1 : ℤ) ∉ D ∧ -(x.2 : ℤ) ∉ D ∧
    (∀ d : ℕ, 0 < d → d < x.1 → (d : ℤ) ∈ D) ∧
    (∀ d : ℕ, 0 < d → d < x.2 → -(d : ℤ) ∈ D)
  let F (j : ℕ) (x : ℕ × ℕ) := ((T j).filter fun D => P D x).card
  ∀ n m b : ℕ, 1 ≤ m → m ≤ n-2 → 1 ≤ b → b ≤ n-2 → m+b ≤ n+1 →
    F n (m,b) ≤ F (n-1) (m,b)

def H2 : Prop :=
  let T (j : ℕ) := (Finset.univ : Finset (Equiv.Perm (Fin j))).image (diffSet j)
  let P (D : Finset ℤ) (x : ℕ × ℕ) :=
    x.1 ≠ x.2 ∧ (x.1 : ℤ) ∉ D ∧ -(x.2 : ℤ) ∉ D ∧
    (∀ d : ℕ, 0 < d → d < x.1 → (d : ℤ) ∈ D) ∧
    (∀ d : ℕ, 0 < d → d < x.2 → -(d : ℤ) ∈ D)
  let F (j : ℕ) (x : ℕ × ℕ) := ((T j).filter fun D => P D x).card
  ∀ n : ℕ, 1 ≤ n →
    let L := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2
    (∑ x ∈ L, F n x) ≤ ∑ x ∈ L, (F (n-1) x + F (n-1) (x.1-1,x.2-1))

def H3 : Prop :=
  let T (j : ℕ) := (Finset.univ : Finset (Equiv.Perm (Fin j))).image (diffSet j)
  let P (D : Finset ℤ) (x : ℕ × ℕ) :=
    x.1 ≠ x.2 ∧ (x.1 : ℤ) ∉ D ∧ -(x.2 : ℤ) ∉ D ∧
    (∀ d : ℕ, 0 < d → d < x.1 → (d : ℤ) ∈ D) ∧
    (∀ d : ℕ, 0 < d → d < x.2 → -(d : ℤ) ∈ D)
  let G (k : ℕ) := Finset.Icc 1 k ×ˢ Finset.Icc 1 k
  let W (j k : ℕ) := ((T j).filter fun D => ¬ ∃ x ∈ G k, P D x).card
  ∀ n : ℕ, 1 ≤ n → W n (n-2) ≤ W (n-1) (n-2) + W (n-1) (n-3)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a343419.main := by
  intro h1 h2 h3 n hn
  let T (j : ℕ) := (Finset.univ : Finset (Equiv.Perm (Fin j))).image (diffSet j)
  let P (D : Finset ℤ) (x : ℕ × ℕ) :=
    x.1 ≠ x.2 ∧ (x.1 : ℤ) ∉ D ∧ -(x.2 : ℤ) ∉ D ∧
    (∀ d : ℕ, 0 < d → d < x.1 → (d : ℤ) ∈ D) ∧
    (∀ d : ℕ, 0 < d → d < x.2 → -(d : ℤ) ∈ D)
  let F (j : ℕ) (x : ℕ × ℕ) := ((T j).filter fun D => P D x).card
  let G (k : ℕ) := Finset.Icc 1 k ×ˢ Finset.Icc 1 k
  let W (j k : ℕ) := ((T j).filter fun D => ¬ ∃ x ∈ G k, P D x).card
  have decomp (j k : ℕ) :
      (∑ x ∈ G k, F j x) + W j k = a343419 j := by
    let has (D : Finset ℤ) := ∃ x ∈ G k, P D x
    have tag (D : Finset ℤ) :
        (∑ x ∈ G k, if P D x then 1 else 0) = if has D then 1 else (0 : ℕ) := by
      by_cases hh : has D
      · rw [if_pos hh]
        obtain ⟨x,hx,a⟩ := hh
        rw [Finset.sum_eq_single_of_mem x hx, if_pos a]
        intro y hy hne
        apply if_neg
        intro b
        obtain ⟨hx1,hx2⟩ := Finset.mem_product.mp hx
        obtain ⟨hy1,hy2⟩ := Finset.mem_product.mp hy
        apply hne
        apply Prod.ext
        · exact le_antisymm
            (le_of_not_gt (fun lt => a.2.1 (b.2.2.2.1 x.1 (Finset.mem_Icc.mp hx1).1 lt)))
            (le_of_not_gt (fun lt => b.2.1 (a.2.2.2.1 y.1 (Finset.mem_Icc.mp hy1).1 lt)))
        · exact le_antisymm
            (le_of_not_gt (fun lt => a.2.2.1 (b.2.2.2.2 x.2 (Finset.mem_Icc.mp hx2).1 lt)))
            (le_of_not_gt (fun lt => b.2.2.1 (a.2.2.2.2 y.2 (Finset.mem_Icc.mp hy2).1 lt)))
      · rw [if_neg hh]
        exact Finset.sum_eq_zero fun x hx => if_neg (fun p => hh ⟨x,hx,p⟩)
    have eq (x) : F j x = ∑ D ∈ T j, if P D x then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) (fun D => P D x) (T j)).symm
    simp_rw [eq]
    rw [Finset.sum_comm]
    simp_rw [tag]
    rw [Finset.sum_boole, Nat.cast_id]
    exact Finset.card_filter_add_card_filter_not has
  let big (x : ℕ × ℕ) := n+1 < x.1+x.2
  let shift (x : ℕ × ℕ) := (x.1-1,x.2-1)
  let L := (G (n-2)).filter big
  have lim (x) (hx : x ∈ L) :
      2 ≤ x.1 ∧ x.1 ≤ n-2 ∧ 2 ≤ x.2 ∧ x.2 ≤ n-2 := by
    simp only [L,G,big,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hx
    omega
  have inj : Set.InjOn shift ↑L := by
    intro x hx y hy e
    have := lim x hx
    have := lim y hy
    simp only [shift, Prod.mk.injEq] at e
    apply Prod.ext <;> omega
  have sub : L.image shift ⊆ G (n-3) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    have := lim p hp
    simp only [G,shift,Finset.mem_product,Finset.mem_Icc]
    omega
  have dest : (∑ x ∈ G (n-2), if big x then F (n-1) (shift x) else 0) ≤
      ∑ x ∈ G (n-3), F (n-1) x := by
    rw [← Finset.sum_filter, ← Finset.sum_image inj]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => Nat.zero_le _
  have comp : (∑ x ∈ G (n-2), F n x) ≤
      ∑ x ∈ G (n-2), (F (n-1) x + if big x then F (n-1) (shift x) else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not (G (n-2)) big (F n),
        ← Finset.sum_filter_add_sum_filter_not (G (n-2)) big
          (fun x => F (n-1) x + if big x then F (n-1) (shift x) else 0)]
    apply Nat.add_le_add
    · apply (show (∑ x ∈ L, F n x) ≤ ∑ x ∈ L, (F (n-1) x + F (n-1) (shift x))
                from h2 n hn).trans
      apply Finset.sum_le_sum
      intro x hx
      rw [if_pos (Finset.mem_filter.mp hx).2]
    · apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      rw [if_neg he,Nat.add_zero]
      simp only [G,Finset.mem_product,Finset.mem_Icc] at hx
      exact h1 n x.1 x.2 hx.1.1 hx.1.2 hx.2.1 hx.2.2 (not_lt.mp he)
  rw [Finset.sum_add_distrib] at comp
  have out : W n (n-2) ≤ W (n-1) (n-2) + W (n-1) (n-3) := h3 n hn
  have := decomp n (n-2)
  have := decomp (n-1) (n-2)
  have := decomp (n-1) (n-3)
  omega

end OMA.R_oeis_a343419_R3
