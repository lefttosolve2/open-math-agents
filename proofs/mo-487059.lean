import OMAStatements.S_mo_487059

namespace OMA.X_mo_487059

open Finset

/-- Underlying set of `ℤ₄ ⋊ ℤ₄`, the second factor acting on the first by inversion. -/
def H := ZMod 4 × ZMod 4

instance : DecidableEq H := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))
instance : Fintype H := inferInstanceAs (Fintype (ZMod 4 × ZMod 4))

def sg (b c : ZMod 4) : ZMod 4 := if b.val % 2 = 0 then c else -c

def hmul (x y : H) : H := ((x.1 + sg x.2 y.1 : ZMod 4), (x.2 + y.2 : ZMod 4))
def hone : H := ((0 : ZMod 4), (0 : ZMod 4))
def hinv (x : H) : H := ((-(sg x.2 x.1) : ZMod 4), (-x.2 : ZMod 4))

lemma hassoc : ∀ x y z : H, hmul (hmul x y) z = hmul x (hmul y z) := by decide
lemma hone_mul : ∀ x : H, hmul hone x = x := by decide
lemma hmul_one : ∀ x : H, hmul x hone = x := by decide
lemma hinv_mul : ∀ x : H, hmul (hinv x) x = hone := by decide

instance : Group H where
  mul := hmul
  one := hone
  inv := hinv
  mul_assoc := hassoc
  one_mul := hone_mul
  mul_one := hmul_one
  inv_mul_cancel := hinv_mul

/-- `ℤ₂ × Q₈`. -/
abbrev G := Multiplicative (ZMod 2) × QuaternionGroup 2

section general

variable {M : Type} [Group M] [Fintype M] [DecidableEq M]

omit [Fintype M] in
lemma orderOf_eq_of_pow4 (g : M) (h4 : g ^ 4 = 1) :
    orderOf g = if g = 1 then 1 else if g ^ 2 = 1 then 2 else 4 := by
  have hd : orderOf g ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one h4
  split_ifs with h1 h2
  · simp [h1]
  · have h2d : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one h2
    rcases (Nat.dvd_prime Nat.prime_two).mp h2d with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) h1
    · exact h
  · obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    interval_cases i
    · exact absurd (orderOf_eq_one_iff.mp (by simpa using he)) h1
    · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [he]; norm_num)) h2
    · simpa using he

def ordF (g : M) : ℕ := if g = 1 then 1 else if g ^ 2 = 1 then 2 else 4

lemma card_order (h4 : ∀ g : M, g ^ 4 = 1) (n : ℕ) :
    Nat.card {g : M // orderOf g = n} = (univ.filter (fun g : M => ordF g = n)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro g _
  rw [orderOf_eq_of_pow4 g (h4 g), ordF]

/-- Size of the conjugacy class of `g`, computed by brute force. -/
def csz (g : M) : ℕ := (univ.filter (fun h : M => ∃ c : M, c * h * c⁻¹ = g)).card

lemma ncard_carrier_mk (g : M) : (ConjClasses.mk g).carrier.ncard = csz g := by
  classical
  have : (ConjClasses.mk g).carrier = ↑(univ.filter (fun h : M => ∃ c : M, c * h * c⁻¹ = g)) := by
    ext h
    simp only [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
      Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [this, Set.ncard_coe_finset, csz]

lemma card_classes_mul (k : ℕ) :
    Nat.card {c : ConjClasses M // c.carrier.ncard = k} * k =
      (univ.filter (fun g : M => csz g = k)).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfib : ∀ c : ConjClasses M,
      (univ.filter (fun g : M => ConjClasses.mk g = c)).card = c.carrier.ncard := by
    intro c
    have : c.carrier = ↑(univ.filter (fun g : M => ConjClasses.mk g = c)) := by
      ext h
      simp [ConjClasses.mem_carrier_iff_mk_eq]
    rw [this, Set.ncard_coe_finset]
  have hmaps : ∀ g ∈ univ.filter (fun g : M => csz g = k),
      ConjClasses.mk g ∈ univ.filter (fun c : ConjClasses M => c.carrier.ncard = k) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [ncard_carrier_mk, hg]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  symm
  calc (Finset.filter (fun g : M => ConjClasses.mk g = c)
          (univ.filter (fun g : M => csz g = k))).card
      = (univ.filter (fun g : M => ConjClasses.mk g = c)).card := by
        congr 1
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          rw [← ncard_carrier_mk, h, hc]
    _ = c.carrier.ncard := hfib c
    _ = k := hc

lemma card_classes_zero : Nat.card {c : ConjClasses M // c.carrier.ncard = 0} = 0 := by
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨c, hc⟩
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  rw [ncard_carrier_mk, csz, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
  exact hc (Finset.mem_univ g) ⟨1, by simp⟩

lemma card_sq_of_equiv {N : Type} [Group N] [Fintype N] [DecidableEq N] (e : M ≃* N) :
    (univ.image (fun x : M => x * x)).card = (univ.image (fun y : N => y * y)).card := by
  have : univ.image (fun y : N => y * y) = (univ.image (fun x : M => x * x)).image e := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨e.symm b * e.symm b, ⟨e.symm b, rfl⟩, ?_⟩
      simp
    · rintro ⟨a, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp⟩
  rw [this, Finset.card_image_of_injective _ e.injective]

end general

lemma G_pow4 : ∀ g : G, g ^ 4 = 1 := by decide
lemma H_pow4 : ∀ g : H, g ^ 4 = 1 := by decide

lemma ordF_range_G : ∀ g : G, ordF g = 1 ∨ ordF g = 2 ∨ ordF g = 4 := by decide
lemma ordF_range_H : ∀ g : H, ordF g = 1 ∨ ordF g = 2 ∨ ordF g = 4 := by decide

lemma csz_range_G : ∀ g : G, csz g = 1 ∨ csz g = 2 := by decide
lemma csz_range_H : ∀ g : H, csz g = 1 ∨ csz g = 2 := by decide

lemma ord_count (n : ℕ) :
    (univ.filter (fun g : G => ordF g = n)).card = (univ.filter (fun g : H => ordF g = n)).card := by
  by_cases h1 : n = 1
  · subst h1; decide
  by_cases h2 : n = 2
  · subst h2; decide
  by_cases h4 : n = 4
  · subst h4; decide
  have hG : univ.filter (fun g : G => ordF g = n) = ∅ :=
    Finset.filter_false_of_mem (fun g _ hg => by rcases ordF_range_G g with h | h | h <;> omega)
  have hH : univ.filter (fun g : H => ordF g = n) = ∅ :=
    Finset.filter_false_of_mem (fun g _ hg => by rcases ordF_range_H g with h | h | h <;> omega)
  rw [hG, hH, Finset.card_empty, Finset.card_empty]

lemma csz_count (k : ℕ) :
    (univ.filter (fun g : G => csz g = k)).card = (univ.filter (fun g : H => csz g = k)).card := by
  by_cases h1 : k = 1
  · subst h1; decide
  by_cases h2 : k = 2
  · subst h2; decide
  have hG : univ.filter (fun g : G => csz g = k) = ∅ :=
    Finset.filter_false_of_mem (fun g _ hg => by rcases csz_range_G g with h | h <;> omega)
  have hH : univ.filter (fun g : H => csz g = k) = ∅ :=
    Finset.filter_false_of_mem (fun g _ hg => by rcases csz_range_H g with h | h <;> omega)
  rw [hG, hH, Finset.card_empty, Finset.card_empty]

lemma sqG : (univ.image (fun x : G => x * x)).card = 2 := by decide
lemma sqH : (univ.image (fun x : H => x * x)).card = 3 := by decide

lemma G_noncomm : ¬ ∀ a b : G, a * b = b * a := by decide
lemma H_noncomm : ¬ ∀ a b : H, a * b = b * a := by decide

lemma cardG : Nat.card G = 16 := by rw [Nat.card_eq_fintype_card]; decide
lemma cardH : Nat.card H = 16 := by rw [Nat.card_eq_fintype_card]; decide

end OMA.X_mo_487059

open OMA.X_mo_487059 in
theorem OMA.solution : type_of% @OMA.S_mo_487059.main := by
  refine ⟨G, H, inferInstance, inferInstance, cardG, cardH, ?_, G_noncomm, H_noncomm, ?_, ?_⟩
  · rintro ⟨e⟩
    have := card_sq_of_equiv e
    rw [sqG, sqH] at this
    exact absurd this (by norm_num)
  · intro n
    rw [card_order G_pow4, card_order H_pow4]
    exact ord_count n
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [card_classes_zero, card_classes_zero]
    · apply Nat.eq_of_mul_eq_mul_right hk
      rw [card_classes_mul, card_classes_mul]
      exact csz_count k
