import OMAStatements.S_mo_421671
open Finset Function

namespace OMA.P_mo_421671

open OMA.S_mo_421671

lemma move_apply {n : ℕ} (f : Fin n → ℚ) (i j : Fin n) (hij : i ≠ j) (x : Fin n) :
    update (update f i ((f i + f j) / 2)) j ((f i + f j) / 2) x =
      f x + (if x = i then (f j - f i) / 2 else 0) + (if x = j then (f i - f j) / 2 else 0) := by
  by_cases hxj : x = j
  · subst hxj
    simp [update, hij.symm]
    ring
  · by_cases hxi : x = i
    · subst hxi
      simp [update, hxj]
      ring
    · simp [update, hxi, hxj]

/-- Merge two disjoint equal-size constant blocks into one constant block. -/
lemma merge {n : ℕ} : ∀ (m : ℕ) (A B : Finset (Fin n)), A.card = m → B.card = m →
    Disjoint A B → ∀ (f : Fin n → ℚ) (c₁ c₂ : ℚ), (∀ x ∈ A, f x = c₁) → (∀ x ∈ B, f x = c₂) →
    ∃ g, Relation.ReflTransGen Move f g ∧ (∀ x ∈ A ∪ B, g x = (c₁ + c₂) / 2) ∧
      ∀ x, x ∉ A ∪ B → g x = f x := by
  intro m
  induction m with
  | zero =>
    intro A B hA hB _ f c₁ c₂ _ _
    rw [card_eq_zero] at hA hB
    subst hA; subst hB
    exact ⟨f, Relation.ReflTransGen.refl, by simp, fun _ _ => rfl⟩
  | succ m ih =>
    intro A B hA hB hAB f c₁ c₂ hfA hfB
    obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨b, hb⟩ : B.Nonempty := card_pos.mp (by omega)
    have hab : a ≠ b := by
      rintro rfl
      exact disjoint_left.mp hAB ha hb
    set v := (f a + f b) / 2 with hv
    set f' := update (update f a v) b v with hf'
    have hmove : Move f f' := ⟨a, b, hab, rfl⟩
    have hf'a : f' a = v := by simp [hf', update, hab]
    have hf'b : f' b = v := by simp [hf']
    have hf'o : ∀ x, x ≠ a → x ≠ b → f' x = f x := by
      intro x hxa hxb; simp [hf', update, hxa, hxb]
    have hvc : v = (c₁ + c₂) / 2 := by rw [hv, hfA a ha, hfB b hb]
    obtain ⟨g, hg, hgin, hgout⟩ := ih (A.erase a) (B.erase b)
      (by rw [card_erase_of_mem ha]; omega)
      (by rw [card_erase_of_mem hb]; omega)
      (disjoint_of_subset_left (erase_subset _ _)
        (disjoint_of_subset_right (erase_subset _ _) hAB))
      f' c₁ c₂
      (by
        intro x hx
        have hxA := mem_of_mem_erase hx
        have hxa := ne_of_mem_erase hx
        have hxb : x ≠ b := by
          rintro rfl; exact disjoint_left.mp hAB hxA hb
        rw [hf'o x hxa hxb, hfA x hxA])
      (by
        intro x hx
        have hxB := mem_of_mem_erase hx
        have hxb := ne_of_mem_erase hx
        have hxa : x ≠ a := by
          rintro rfl; exact disjoint_left.mp hAB ha hxB
        rw [hf'o x hxa hxb, hfB x hxB])
    have haB : a ∉ B := fun h => disjoint_left.mp hAB ha h
    have hbA : b ∉ A := fun h => disjoint_left.mp hAB h hb
    refine ⟨g, Relation.ReflTransGen.head hmove hg, ?_, ?_⟩
    · intro x hx
      by_cases hxa : x = a
      · have : x ∉ A.erase a ∪ B.erase b := by
          rw [hxa]; simp [mem_union, mem_erase, haB]
        rw [hgout x this, hxa, hf'a, hvc]
      · by_cases hxb : x = b
        · have : x ∉ A.erase a ∪ B.erase b := by
            rw [hxb]; simp [mem_union, mem_erase, hbA]
          rw [hgout x this, hxb, hf'b, hvc]
        · apply hgin
          rcases mem_union.mp hx with h | h
          · exact mem_union_left _ (mem_erase.mpr ⟨hxa, h⟩)
          · exact mem_union_right _ (mem_erase.mpr ⟨hxb, h⟩)
    · intro x hx
      have hxa : x ≠ a := by
        rintro rfl; exact hx (mem_union_left _ ha)
      have hxb : x ≠ b := by
        rintro rfl; exact hx (mem_union_right _ hb)
      have : x ∉ A.erase a ∪ B.erase b := by
        intro h
        rcases mem_union.mp h with h | h
        · exact hx (mem_union_left _ (mem_of_mem_erase h))
        · exact hx (mem_union_right _ (mem_of_mem_erase h))
      rw [hgout x this, hf'o x hxa hxb]

/-- Any block of size `2^k` can be made constant without touching the other entries. -/
lemma block {n : ℕ} : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = 2 ^ k → ∀ f : Fin n → ℚ,
    ∃ g c, Relation.ReflTransGen Move f g ∧ (∀ x ∈ S, g x = c) ∧ ∀ x, x ∉ S → g x = f x := by
  intro k
  induction k with
  | zero =>
    intro S hS f
    obtain ⟨s, rfl⟩ := card_eq_one.mp (by simpa using hS)
    refine ⟨f, f s, Relation.ReflTransGen.refl, ?_, fun _ _ => rfl⟩
    intro x hx
    rw [mem_singleton.mp hx]
  | succ k ih =>
    intro S hS f
    obtain ⟨A, hAS, hA⟩ := exists_subset_card_eq (s := S) (n := 2 ^ k)
      (by rw [hS, pow_succ]; omega)
    set B := S \ A with hBdef
    have hB : B.card = 2 ^ k := by
      rw [hBdef, card_sdiff_of_subset hAS, hS, hA, pow_succ]; omega
    have hAB : Disjoint A B := disjoint_sdiff
    obtain ⟨g₁, c₁, h₁, h₁in, h₁out⟩ := ih A hA f
    obtain ⟨g₂, c₂, h₂, h₂in, h₂out⟩ := ih B hB g₁
    have h₂A : ∀ x ∈ A, g₂ x = c₁ := by
      intro x hx
      rw [h₂out x (fun h => disjoint_left.mp hAB hx h), h₁in x hx]
    obtain ⟨g, hg, hgin, hgout⟩ := merge (2 ^ k) A B hA hB hAB g₂ c₁ c₂ h₂A h₂in
    have hU : A ∪ B = S := union_sdiff_of_subset hAS
    refine ⟨g, (c₁ + c₂) / 2, h₁.trans (h₂.trans hg), ?_, ?_⟩
    · intro x hx; exact hgin x (hU ▸ hx)
    · intro x hx
      have hxA : x ∉ A := fun h => hx (hAS h)
      have hxB : x ∉ B := fun h => hx (mem_sdiff.mp h).1
      rw [hgout x (hU ▸ hx), h₂out x hxB, h₁out x hxA]

/-- Entries that are integers divided by a power of two. -/
def Dyadic (q : ℚ) : Prop := ∃ e : ℕ, ∃ z : ℤ, (2 : ℚ) ^ e * q = z

lemma dyadic_avg {p q : ℚ} (hp : Dyadic p) (hq : Dyadic q) : Dyadic ((p + q) / 2) := by
  obtain ⟨e₁, z₁, h₁⟩ := hp
  obtain ⟨e₂, z₂, h₂⟩ := hq
  refine ⟨e₁ + e₂ + 1, 2 ^ e₂ * z₁ + 2 ^ e₁ * z₂, ?_⟩
  push_cast
  rw [← h₁, ← h₂]
  ring

lemma invariant {n : ℕ} (f g : Fin n → ℚ) (h : Relation.ReflTransGen Move f g)
    (hf : ∀ i, Dyadic (f i)) : (∀ i, Dyadic (g i)) ∧ ∑ i, g i = ∑ i, f i := by
  induction h with
  | refl => exact ⟨hf, rfl⟩
  | @tail b c _ hmove ih =>
    obtain ⟨ihd, ihs⟩ := ih
    obtain ⟨i, j, hij, rfl⟩ := hmove
    refine ⟨?_, ?_⟩
    · intro x
      by_cases hxj : x = j
      · rw [hxj]; simpa [update] using dyadic_avg (ihd i) (ihd j)
      · by_cases hxi : x = i
        · rw [hxi]; simpa [update, hij] using dyadic_avg (ihd i) (ihd j)
        · simpa [update, hxi, hxj] using ihd x
    · rw [← ihs]
      simp_rw [move_apply b i j hij]
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ i,
        sum_ite_eq' univ j]
      simp only [mem_univ, if_true]
      ring

theorem solution_main : ∀ n : ℕ, 0 < n → ((∀ f : Fin n → ℚ, Solvable f) ↔ ∃ k : ℕ, n = 2 ^ k) := by
  intro n hn
  constructor
  · intro hall
    set f : Fin n → ℚ := fun i => if i = ⟨0, hn⟩ then 1 else 0 with hfdef
    obtain ⟨g, hg, hconst⟩ := hall f
    have hfd : ∀ i, Dyadic (f i) := by
      intro i
      refine ⟨0, if i = ⟨0, hn⟩ then 1 else 0, ?_⟩
      by_cases h : i = ⟨0, hn⟩ <;> simp [hfdef, h]
    obtain ⟨hgd, hgs⟩ := invariant f g hg hfd
    have hfs : ∑ i, f i = 1 := by simp [hfdef]
    have hsum : (n : ℚ) * g ⟨0, hn⟩ = 1 := by
      rw [← hfs, ← hgs]
      have : ∑ i, g i = ∑ _i : Fin n, g ⟨0, hn⟩ := by
        apply sum_congr rfl; intro i _; exact hconst i _
      rw [this]; simp
    obtain ⟨e, z, hz⟩ := hgd ⟨0, hn⟩
    have hint : ((n : ℤ) * z : ℚ) = ((2 ^ e : ℕ) : ℤ) := by
      push_cast
      rw [← hz]
      calc (n : ℚ) * (2 ^ e * g ⟨0, hn⟩) = 2 ^ e * ((n : ℚ) * g ⟨0, hn⟩) := by ring
        _ = 2 ^ e := by rw [hsum, mul_one]
    have hint' : (n : ℤ) * z = ((2 ^ e : ℕ) : ℤ) := by exact_mod_cast hint
    have hdvd : (n : ℤ) ∣ ((2 ^ e : ℕ) : ℤ) := ⟨z, hint'.symm⟩
    have hdvd' : n ∣ 2 ^ e := Int.natCast_dvd_natCast.mp hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd'
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩ f
    obtain ⟨g, c, hg, hgc, _⟩ := block k (univ : Finset (Fin n))
      (by rw [card_univ, Fintype.card_fin, hk]) f
    exact ⟨g, hg, fun i j => by rw [hgc i (mem_univ _), hgc j (mem_univ _)]⟩

end OMA.P_mo_421671

theorem OMA.solution : type_of% @OMA.S_mo_421671.main := OMA.P_mo_421671.solution_main
