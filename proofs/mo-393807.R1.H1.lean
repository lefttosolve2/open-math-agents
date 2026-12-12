import OMAReductions.R_mo_393807_R1

/-!
# Simultaneous disjoint subsums at near-linear cost

For every positive integer b, one table of k real vectors with
k^b ≤ C_b n^(b+1) supports any n requests for standard basis vectors,
including repetitions, by disjoint subsums. Taking a constant list for
each row gives the same bound for the original matrix problem, even
with binary inputs (matrix_bound).

The finite estimate sharp_scale yields k ≤ n exp(O(√(log n · log log n))).
Place the labels on one integer sphere. Test successive digit blocks
modulo a prime just above the grid side length. A low-degree polynomial
kills spurious multiples of the prime, with a binary expansion of its
coefficients to allow recovery by unit weights. Averaging a difference
of two indicators cancels every other label. Extra address coordinates
give enough disjoint options for a greedy choice.

The recovery viewpoint also appears in desk note 1590092 on mo-393807.
For related digit arguments for incidences see arXiv:2612.02415.
-/

open OMA.S_mo_393807 Finset

namespace SparseRows

/-- A single real table works for every list of n requests, including
repeated requests. All sums use unit coefficients and no shared terms. -/
def Universal (n k : ℕ) : Prop :=
  ∃ c : Fin k → Fin n → ℝ, ∀ a : Fin n → Fin n,
    ∃ S : Fin n → Finset (Fin k), (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
      ∀ i l, ∑ t ∈ S i, c t l = if a i = l then 1 else 0

/-- Suppose a request has |J| disjoint options of size |B|. Previous
requests can spoil at most one option for each occupied table entry. -/
theorem choose_packets {I J B T : Type} [Fintype I] [Fintype J] [Fintype B]
    [Nonempty B] [Nonempty J] (f : I → J → B → T)
    (hf : ∀ i, Function.Injective (fun p : J × B ↦ f i p.1 p.2))
    (space : Fintype.card I * Fintype.card B ≤ Fintype.card J) (s : Finset I) :
    ∃ a : I → J, ∀ i ∈ s, ∀ l ∈ s, i ≠ l → ∀ b c, f i (a i) b ≠ f l (a l) c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary J, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := ih
    have unused : ∃ j, ∀ l ∈ s, ∀ b c, f i j b ≠ f l (a l) c := by
      by_contra! h
      choose l hl b c he using h
      let z (j : J) : ↥s × B := (⟨l j, hl j⟩, c j)
      have hz : Function.Injective z := by
        intro j k e
        have el : l j = l k := congrArg (fun t : ↥s × B ↦ t.1.val) e
        have ec : c j = c k := congrArg Prod.snd e
        have eq : f i j (b j) = f i k (b k) := by rw [he j, he k, el, ec]
        exact congrArg Prod.fst (hf i (a₁ := (j,b j)) (a₂ := (k,b k)) eq)
      have bound := Fintype.card_le_of_injective z hz
      rw [Fintype.card_prod, Fintype.card_coe] at bound
      have lt : s.card < Fintype.card I := by
        have := card_le_univ (insert i s)
        rw [card_insert_of_notMem hi] at this
        exact this
      exact (not_lt_of_ge (space.trans bound))
        (Nat.mul_lt_mul_of_pos_right lt (Fintype.card_pos (α := B)))
    obtain ⟨j, hj⟩ := unused
    refine ⟨Function.update a i j, ?_⟩
    intro t ht' u hu' h b c
    rcases mem_insert.mp ht' with rfl | ht
    · have h' := (mem_insert.mp hu').resolve_left (Ne.symm h)
      simpa only [Function.update_self, Function.update_of_ne (Ne.symm h)] using hj u h' b c
    have hti : t ≠ i := fun e ↦ hi (e ▸ ht)
    rcases mem_insert.mp hu' with rfl | hu
    · simpa only [Function.update_self, Function.update_of_ne hti] using (hj t ht c b).symm
    have hui : u ≠ i := fun e ↦ hi (e ▸ hu)
    simpa only [Function.update_of_ne hti, Function.update_of_ne hui] using ha t ht u hu h b c

/-- A nonconstant affine observable takes each of the values zero and one
equally often. Translation by a vector mapping to one gives a bijection. -/
theorem cancel {r p : ℕ} [Fact p.Prime] (z : ZMod p)
    (v : Fin r → ZMod p) (hv : ∃ a, v a ≠ 0) :
    (∑ b : Fin r → ZMod p, ((if z + v ⬝ᵥ b = 0 then (1 : ℝ) else 0) -
        (if z + v ⬝ᵥ b = 1 then 1 else 0))) = 0 := by
  obtain ⟨a, ha⟩ := hv
  rw [sum_sub_distrib, sub_eq_zero]
  apply Fintype.sum_equiv (Equiv.addRight (Pi.single a (v a)⁻¹))
  intro b
  simp only [Equiv.coe_addRight, dotProduct_add, dotProduct_single, mul_inv_cancel₀ ha,
    ← add_assoc, add_eq_right]

/-- Reserve disjoint packets in the first coordinate, then attach the
requested mask in the second coordinate of the table. -/
theorem universal_of_masked_packets {n N : ℕ} {T J B : Type}
    [Fintype T] [Fintype J] [Fintype B] [Nonempty B] [Nonempty J]
    (c : T → Fin n → ℝ) (pick : Fin n → J → B → T)
    (z : Fin N → Fin n → ℝ) (S : Fin n → Finset (Fin N))
    (space : n * Fintype.card B ≤ Fintype.card J)
    (inj : ∀ i, Function.Injective (fun p : J × B ↦ pick i p.1 p.2))
    (readout : ∀ i j l, (∑ b, c (pick i j b) l) * (∑ t ∈ S i, z t l) =
      if i = l then 1 else 0) :
    Universal n (Fintype.card T * N) := by
  classical
  let E := Fintype.equivFin (T × Fin N)
  have card : Fintype.card (T × Fin N) = Fintype.card T * N := by simp
  rw [← card]
  refine ⟨fun k l ↦ c (E.symm k).1 l * z (E.symm k).2 l, ?_⟩
  intro a
  obtain ⟨u, hu⟩ := choose_packets (fun i ↦ pick (a i)) (fun i ↦ inj (a i))
    (by simpa using space) univ
  refine ⟨fun i ↦ (univ ×ˢ S (a i)).image
    (fun q : B × Fin N ↦ E (pick (a i) (u i) q.1, q.2)), ?_, ?_⟩
  · intro i l h
    apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨⟨b,t⟩, _, hb⟩ := mem_image.mp hk
    obtain ⟨⟨e,s⟩, _, he⟩ := mem_image.mp hk'
    exact hu i (mem_univ _) l (mem_univ _) h b e
      (congrArg Prod.fst (E.injective (hb.trans he.symm)))
  · intro i l
    rw [sum_image]
    · rw [Finset.sum_product]
      simpa only [Equiv.symm_apply_apply, Finset.sum_mul_sum] using readout (a i) (u i) l
    · rintro ⟨b,t⟩ _ ⟨e,s⟩ _ eq
      have he : (pick (a i) (u i) b, t) = (pick (a i) (u i) e, s) := E.injective eq
      have hb : b = e := congrArg Prod.snd
        (inj (a i) (a₁ := (u i,b)) (a₂ := (u i,e)) (congrArg Prod.fst he))
      have ht : t = s := congrArg Prod.snd he
      exact Prod.ext hb ht

/-- A mask may eliminate some off-diagonal entries. Modular tests
only need to distinguish the entries that survive. -/
theorem universal_of_masked_tests {n d r p N : ℕ} [Fact p.Prime]
    (x : Fin n → Fin d → ZMod p) (u : Fin n → Fin r → Fin d → ZMod p)
    (slots : n ≤ p ^ d) (z : Fin N → Fin n → ℝ) (S : Fin n → Finset (Fin N))
    (diag : ∀ i, ∑ t ∈ S i, z t i = 1)
    (sep : ∀ i l, i ≠ l → (∑ t ∈ S i, z t l) = 0 ∨ ∃ a, u i a ⬝ᵥ (x l - x i) ≠ 0) :
    Universal n (p ^ (d + 2*r + 1) * N) := by
  classical
  let T := (Fin d → ZMod p) × (Fin r → ZMod p) × (Fin r → ZMod p) × ZMod p
  let J := (Fin d → ZMod p) × (Fin r → ZMod p)
  let A (i : Fin n) (j : J) (b : Fin r → ZMod p) := j.1 + ∑ a, b a • u i a
  let pick (i : Fin n) (j : J) (b : Fin r → ZMod p) : T :=
    (A i j b, j.2, b, A i j b ⬝ᵥ x i)
  let D : ℝ := Fintype.card (Fin r → ZMod p)
  let f (v : ZMod p) : ℝ := (if v = 0 then 1 else 0) - (if v = 1 then 1 else 0)
  let c (t : T) (l : Fin n) := f (t.1 ⬝ᵥ x l - t.2.2.2) / D
  have card : Fintype.card T = p ^ (d + 2*r + 1) := by
    simp [T, ZMod.card, two_mul, pow_succ, pow_add, mul_assoc]
  rw [← card]
  apply universal_of_masked_packets c pick z S
  · simpa [J, ZMod.card] using Nat.mul_le_mul_right (p ^ r) slots
  · rintro i ⟨⟨j,w⟩,b⟩ ⟨⟨j',w'⟩,b'⟩ h
    have hb : b = b' := congrArg (fun t : T ↦ t.2.2.1) h
    have hw : w = w' := congrArg (fun t : T ↦ t.2.1) h
    subst b'
    subst w'
    have hj : j = j' := add_right_cancel
      (show A i (j,w) b = A i (j',w) b from congrArg Prod.fst h)
    simp [hj]
  · intro i j l
    have hD : D ≠ 0 := by unfold D; positivity
    change (∑ b, f (A i j b ⬝ᵥ x l - A i j b ⬝ᵥ x i) / D) * (∑ t ∈ S i, z t l) = _
    rw [← sum_div]
    by_cases h : i = l
    · subst l
      rw [if_pos rfl, diag i, mul_one, div_eq_iff hD]
      simp [f, D]
    rw [if_neg h]
    rcases sep i l h with hz | hs
    · rw [hz, mul_zero]
    let v (a : Fin r) := u i a ⬝ᵥ (x l - x i)
    have obs (b : Fin r → ZMod p) :
        A i j b ⬝ᵥ x l - A i j b ⬝ᵥ x i = j.1 ⬝ᵥ (x l - x i) + v ⬝ᵥ b := by
      rw [← dotProduct_sub, dotProduct_comm v b]
      simp only [A, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]
      rfl
    simp_rw [obs]
    have hc : ∑ b, f (j.1 ⬝ᵥ (x l - x i) + v ⬝ᵥ b) = 0 := cancel _ v hs
    rw [hc, zero_div, zero_mul]

/-- Expand a product of integral linear forms, collecting terms with the same
multiset of coordinates. Setting one coordinate of each input to one also
covers products of affine forms. -/
theorem expand_bounded {d n : ℕ} {A : Type} [Fintype A] (M : ℕ)
    (f : Fin n → A → Fin (d + 1) → ℤ) (y : Fin n → Fin (d + 1) → ℤ)
    (hf : ∀ i a l, (f i a l).natAbs ≤ M) :
    ∃ (N : ℕ) (c g : Fin n → Fin N → ℤ), N ≤ 2 ^ (d + Fintype.card A) ∧
      (∀ i t, (c i t).natAbs ≤ ((d + 1) * M) ^ Fintype.card A) ∧
      ∀ i j, (∏ a, ∑ l, f i a l * y j l) = ∑ t, c i t * g j t := by
  classical
  let S := Sym (Fin (d + 1)) (Fintype.card A)
  let tag : (A → Fin (d + 1)) → S :=
    fun p => Sym.mk ((univ : Finset A).val.map p) (by simp)
  let fiber : S → Finset (A → Fin (d + 1)) :=
    fun s => univ.filter (fun p => tag p = s)
  let term (i : Fin n) (p : A → Fin (d + 1)) : ℤ := ∏ a, f i a (p a)
  let coeff (i : Fin n) (s : S) : ℤ := ∑ p ∈ fiber s, term i p
  let mono (j : Fin n) (s : S) : ℤ := (s.val.map (y j)).prod
  have hmono (j : Fin n) (p : A → Fin (d + 1)) :
      mono j (tag p) = ∏ a, y j (p a) := by
    change (((univ : Finset A).val.map p).map (y j)).prod = _
    simp only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod]
  have hterm (i : Fin n) (p : A → Fin (d + 1)) :
      (term i p).natAbs ≤ M ^ Fintype.card A := by
    change Int.natAbsHom (∏ a, f i a (p a)) ≤ _
    rw [map_prod]
    calc
      _ ≤ ∏ _a : A, M := Finset.prod_le_prod' (fun a _ => hf i a (p a))
      _ = M ^ Fintype.card A := by rw [Finset.prod_const, Finset.card_univ]
  have hcoeff (i : Fin n) (s : S) :
      (coeff i s).natAbs ≤ ((d + 1) * M) ^ Fintype.card A := by
    have hcard : (fiber s).card ≤ (d + 1) ^ Fintype.card A := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ (fiber s)
    calc
      (coeff i s).natAbs ≤ ∑ p ∈ fiber s, (term i p).natAbs :=
        Int.natAbs_sum_le (fiber s) (term i)
      _ ≤ ∑ _p ∈ fiber s, M ^ Fintype.card A :=
        Finset.sum_le_sum (fun p _ => hterm i p)
      _ = (fiber s).card * M ^ Fintype.card A := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((d + 1) * M) ^ Fintype.card A := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ hcard
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, fun i t => coeff i (e t), fun j t => mono j (e t),
    ?_, fun i t => hcoeff i (e t), ?_⟩
  · change Fintype.card (Sym (Fin (d + 1)) (Fintype.card A)) ≤ _
    rw [Sym.card_sym_eq_choose, Fintype.card_fin,
      show d + 1 + Fintype.card A - 1 = d + Fintype.card A by omega]
    exact Nat.choose_le_two_pow _ _
  · intro i j
    calc
      (∏ a, ∑ l, f i a l * y j l) =
          ∑ p : A → Fin (d + 1), ∏ a, f i a (p a) * y j (p a) :=
        Fintype.prod_sum (κ := fun _ : A => Fin (d + 1)) (fun a l => f i a l * y j l)
      _ = ∑ p : A → Fin (d + 1), term i p * mono j (tag p) := by
        refine Finset.sum_congr rfl ?_
        intro p _
        rw [Finset.prod_mul_distrib, hmono]
      _ = ∑ s : S, ∑ p ∈ fiber s, term i p * mono j (tag p) :=
        (Finset.sum_fiberwise univ tag (fun p => term i p * mono j (tag p))).symm
      _ = ∑ s : S, coeff i s * mono j s := by
        refine Finset.sum_congr rfl ?_
        intro s _
        change _ = (∑ p ∈ fiber s, term i p) * mono j s
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hps : tag p = s := (Finset.mem_filter.mp hp).2
        rw [hps]
      _ = ∑ t, coeff i (e t) * mono j (e t) :=
        (e.sum_comp (fun s => coeff i s * mono j s)).symm

theorem binary_mask_digits (B x : ℕ) (hx : x < 2 ^ B) :
    ∃ b : Fin B → Bool, x = ∑ u, if b u = true then 2 ^ u.val else 0 := by
  induction B generalizing x with
  | zero =>
    rw [pow_zero] at hx
    have hx0 : x = 0 := by omega
    exact ⟨fun _ => false, by simp [hx0]⟩
  | succ B ih =>
    rw [pow_succ] at hx
    obtain ⟨b, hb⟩ := ih (x / 2) (by omega)
    refine ⟨Fin.cons (α := fun _ : Fin (B + 1) => Bool) (decide (x % 2 = 1)) b, ?_⟩
    have hs : (∑ u : Fin B, if b u = true then 2 ^ (u.val + 1) else 0) =
        x / 2 * 2 := by
      rw [hb, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro u _
      cases b u <;> simp [pow_succ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      pow_zero, decide_eq_true_eq, hs]
    split <;> omega

theorem binary_masks {n N B : ℕ} (c g : Fin n → Fin N → ℤ)
    (hc : ∀ i t, (c i t).natAbs < 2^B) :
    ∃ (z : Fin (N * B * 2) → Fin n → ℝ) (S : Fin n → Finset (Fin (N * B * 2))),
      ∀ i j, (↑(∑ t, c i t * g j t) : ℝ) = ∑ t ∈ S i, z t j := by
  classical
  choose b hb using fun (i : Fin n) (t : Fin N) =>
    binary_mask_digits B (c i t).natAbs (hc i t)
  let e : ((Fin N × Fin B) × Fin 2) ≃ Fin (N * B * 2) :=
    Fintype.equivFinOfCardEq (by simp)
  let f : ((Fin N × Fin B) × Fin 2) → Fin n → ℝ := fun a j =>
    (2 : ℝ) ^ a.1.2.val *
      (if a.2 = 0 then (g j a.1.1 : ℝ) else -(g j a.1.1 : ℝ))
  let p : Fin n → ((Fin N × Fin B) × Fin 2) → Prop := fun i a =>
    b i a.1.1 a.1.2 = true ∧ a.2 = (if 0 ≤ c i a.1.1 then 0 else 1)
  refine ⟨fun t => f (e.symm t), fun i => (univ.filter (p i)).map e.toEmbedding, ?_⟩
  intro i j
  rw [Finset.sum_map, Finset.sum_filter]
  simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type,
    Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl ?_
  intro t _
  have hbits : ((c i t).natAbs : ℝ) =
      ∑ u : Fin B, if b i t u = true then (2 : ℝ) ^ u.val else 0 := by
    simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero]
      using congrArg (fun a : ℕ => (a : ℝ)) (hb i t)
  have hs : (c i t : ℝ) * (g j t : ℝ) = ((c i t).natAbs : ℝ) *
      (if 0 ≤ c i t then (g j t : ℝ) else -(g j t : ℝ)) := by
    rw [Nat.cast_natAbs]
    split
    · rename_i h
      rw [abs_of_nonneg h]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h), Int.cast_neg, neg_mul_neg]
  rw [hs, hbits, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro u _
  by_cases h : 0 ≤ c i t <;> by_cases hu : b i t u = true <;>
    simp [f, h, hu]

/-- Equal squared norms turn a linear estimate on the discarded digits
into a much stronger bound on the distance between the two labels. -/
theorem prefix_bound {d : ℕ} (x y v : Fin d → ℤ) (m R : ℤ)
    (hm : 0 ≤ m) (hR : 0 ≤ R)
    (hr : ∀ j, |R * x j - m * v j| ≤ m)
    (hs : ∑ j, x j ^ 2 = ∑ j, y j ^ 2)
    (hz : ∑ j, v j * (y j - x j) = 0) :
    R * (∑ j, |y j - x j|) ≤ 2 * d * m := by
  let f (j : Fin d) := y j - x j
  let L := ∑ j, |f j|
  let Q := ∑ j, f j ^ 2
  have hL : 0 ≤ L := sum_nonneg (fun _ _ => abs_nonneg _)
  have cs : L ^ 2 ≤ (d : ℤ) * Q := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d ↦ (1 : ℤ)) (fun j ↦ |f j|)
    simpa [L, Q, sq_abs] using h
  have key : R * Q = ∑ j, (R * x j - m * v j) * (-2 * f j) := by
    calc
      R * Q = R * Q + R * ((∑ j, x j ^ 2) - ∑ j, y j ^ 2) +
          2 * m * (∑ j, v j * (y j - x j)) := by rw [hs, hz]; ring
      _ = _ := by
        unfold Q
        rw [← sum_sub_distrib]
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        dsimp [f]
        ring
  have bound : R * Q ≤ 2 * m * L := by
    rw [key]
    unfold L
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    calc
      _ ≤ |(R * x j - m * v j) * (-2 * f j)| := le_abs_self _
      _ = |R * x j - m * v j| * (2 * |f j|) := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ m * (2 * |f j|) := mul_le_mul_of_nonneg_right (hr j) (by positivity)
      _ = _ := by ring
  change R * L ≤ _
  rcases hL.eq_or_lt with h | h
  · rw [← h, mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ h
  calc
    R * L * L = R * L ^ 2 := by ring
    _ ≤ R * (d * Q) := mul_le_mul_of_nonneg_left cs hR
    _ = d * (R * Q) := by ring
    _ ≤ d * (2 * m * L) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

/-- Pigeonholing the norm costs only a factor d m², whatever the dimension. -/
theorem level {n d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hk : d * m ^ 2 * n ≤ m ^ d) :
    ∃ x : Fin n → Fin d → ℤ, Function.Injective x ∧
      (∀ i j, 0 ≤ x i j ∧ x i j < m) ∧
      ∀ i l, ∑ j, (x i j)^2 = ∑ j, (x l j)^2 := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero (d * m ^ 2) := ⟨by positivity⟩
  let f : (Fin d → Fin m) → Fin (d * m ^ 2) :=
    fun y ↦ ⟨∑ j, (y j).val ^ 2, by
      have : ∑ j, (y j).val ^ 2 < ∑ _ : Fin d, m ^ 2 := by
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro j _
        exact Nat.pow_lt_pow_left (y j).isLt (by norm_num)
      simpa using this⟩
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f (n := n) (by simpa using hk)
  let U := univ.filter fun y ↦ f y = a
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := ↥U)
    (by rw [Fintype.card_fin, Fintype.card_coe]; exact ha)
  let x (i : Fin n) (j : Fin d) : ℤ := ((e i).val j).val
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i l h
    apply e.injective
    apply Subtype.ext
    funext j
    apply Fin.ext
    exact_mod_cast (show (((e i).val j).val : ℤ) = ((e l).val j).val from congrFun h j)
  · intro i j
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr ((e i).val j).isLt⟩
  · intro i l
    have h (t : Fin n) : f (e t).val = a := (mem_filter.mp (e t).property).2
    have eq := congrArg Fin.val ((h i).trans (h l).symm)
    dsimp [f] at eq
    dsimp [x]
    exact_mod_cast eq

/-- Increasing the resolution by a factor B adds one base B digit. -/
theorem digit_bound (x m R B : ℤ) (hm : 0 < m) (hB : 0 ≤ B) :
    |(B * R * x) / m - B * ((R * x) / m)| ≤ B := by
  let y := R * x
  have he : B * R * x = B * y := by dsimp [y]; ring
  rw [he]
  change |B * y / m - B * (y / m)| ≤ _
  have h1 := Int.ediv_mul_le y hm.ne'
  have h2 := Int.lt_ediv_add_one_mul_self y hm
  have h3 := Int.ediv_mul_le (B * y) hm.ne'
  have h4 := Int.lt_ediv_add_one_mul_self (B * y) hm
  have a : B * (y / m) ≤ B * y / m := by
    have h : B * (y / m) < B * y / m + 1 := by
      apply lt_of_mul_lt_mul_right _ hm.le
      linarith only [h4, mul_le_mul_of_nonneg_left h1 hB]
    omega
  rw [abs_of_nonneg (sub_nonneg.mpr a)]
  apply le_of_mul_le_mul_right _ hm
  linarith only [h3, mul_le_mul_of_nonneg_left h2.le hB]

/-- A nonzero signed multiple to be excluded by a linear factor. -/
def carry {A : ℕ} (a : Fin A × Bool) : ℤ :=
  if a.2 then (a.1.val : ℤ) + 1 else -((a.1.val : ℤ) + 1)

lemma carry_bounds {A : ℕ} (a : Fin A × Bool) :
    carry a ≠ 0 ∧ |carry a| ≤ (A : ℤ) := by
  have := a.1.isLt
  unfold carry
  split <;> rw [abs_le] <;> omega

lemma no_carry {p A : ℕ} {z : ℤ} (hp : 0 < (p : ℤ)) (h : (z : ZMod p) = 0)
    (lt : |z| < (p : ℤ) * (A + 1))
    (ne : ∀ a : Fin A × Bool, (p : ℤ) * carry a ≠ z) : z = 0 := by
  obtain ⟨v, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
  rw [abs_mul, abs_of_pos hp] at lt
  have h1 := lt_of_mul_lt_mul_left lt hp.le
  rcases lt_trichotomy v 0 with hv | hv | hv
  · rw [abs_of_neg hv] at h1
    exfalso
    apply ne (⟨v.natAbs-1, by omega⟩, false)
    congr 1
    simp only [carry, Bool.false_eq_true, ↓reduceIte]
    omega
  · rw [hv, mul_zero]
  rw [abs_of_pos hv] at h1
  exfalso
  apply ne (⟨v.natAbs-1, by omega⟩, true)
  congr 1
  simp only [carry, ↓reduceIte]
  omega

/-- At resolution R a digit of size B tests at most A nonzero multiples
of p on each side of zero. This uses the distance bound from the prefix. -/
lemma corrected_test {d p A : ℕ} (u v : Fin d → ℤ) (m R B : ℤ)
    (hm : 0 < m) (hp : m < (p : ℤ)) (hR : 0 < R)
    (small : 2 * d * B ≤ R * (A + 1))
    (dist : R * (∑ j, |v j|) ≤ 2 * d * m)
    (hu : ∀ j, |u j| ≤ B) (hB : 0 ≤ B)
    (test : ((∑ j, u j * v j : ℤ) : ZMod p) = 0)
    (ne : ∀ a : Fin A × Bool, (p : ℤ) * carry a ≠ ∑ j, u j * v j) :
    ∑ j, u j * v j = 0 := by
  apply no_carry (hm.trans hp) test _ ne
  have bound : |∑ j, u j * v j| ≤ B * ∑ j, |v j| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _)
  apply lt_of_mul_lt_mul_left _ hR.le
  calc
    _ ≤ R * (B * ∑ j, |v j|) := mul_le_mul_of_nonneg_left bound hR.le
    _ = B * (R * ∑ j, |v j|) := mul_left_comm _ _ _
    _ ≤ B * (2 * d * m) := mul_le_mul_of_nonneg_left dist hB
    _ = (2 * d * B) * m := by ring
    _ ≤ R * (A + 1) * m := mul_le_mul_of_nonneg_right small hm.le
    _ < R * (A + 1) * p := by gcongr
    _ = _ := by ring

/-- The prefix norm estimate is used anew at every scale. If two labels
pass all modular tests and none of the forbidden carries occurs, then
each successive prefix has exactly zero dot product with the difference. -/
theorem corrected_separation {d r p : ℕ} (m : ℤ) (R B : ℕ → ℤ) (A : ℕ → ℕ)
    (hm : 0 < m) (hp : m < (p : ℤ))
    (start : R 0 = 1) (step : ∀ k, R (k+1) = B k * R k)
    (pos : ∀ k, 0 < R k) (hB : ∀ k, 0 ≤ B k)
    (small : ∀ k, 2 * d * B k ≤ R k * (A k + 1))
    (big : 2 * d * m < R r) (x y : Fin d → ℤ)
    (hx : ∀ j, 0 ≤ x j ∧ x j < m)
    (hs : ∑ j, x j ^ 2 = ∑ j, y j ^ 2)
    (u : Fin r → Fin d → ℤ)
    (hu : ∀ a j, u a j =
      R (a.val+1) * x j / m - B a.val * (R a.val * x j / m))
    (tests : ∀ a : Fin r, (fun j ↦ (u a j : ZMod p)) ⬝ᵥ
      ((fun j ↦ (y j : ZMod p)) - (fun j ↦ (x j : ZMod p))) = 0)
    (ne : ∀ (a : Fin r) (b : Fin (A a.val) × Bool),
      (p : ℤ) * carry b ≠ ∑ j, u a j * (y j - x j)) :
    x = y := by
  let v (k : ℕ) (j : Fin d) := R k * x j / m
  have hdist (k : ℕ) (hz : ∑ j, v k j * (y j - x j) = 0) :
      R k * (∑ j, |y j - x j|) ≤ 2 * d * m := by
    apply prefix_bound x y (v k) m (R k) hm.le (pos k).le _ hs hz
    intro j
    have e := Int.emod_add_mul_ediv (R k * x j) m
    dsimp [v]
    rw [show R k * x j - m * (R k * x j / m) = R k * x j % m by linarith only [e],
      abs_of_nonneg (Int.emod_nonneg _ hm.ne')]
    exact (Int.emod_lt_of_pos _ hm).le
  have exact_test (k : ℕ) (hk : k ≤ r) :
      ∑ j, v k j * (y j - x j) = 0 := by
    induction k with
    | zero =>
      apply sum_eq_zero
      intro j _
      dsimp [v]
      rw [start, one_mul, Int.ediv_eq_zero_of_lt (hx j).1 (hx j).2, zero_mul]
    | succ k ih =>
      have hz := ih (by omega)
      let a : Fin r := ⟨k,hk⟩
      have eq (j : Fin d) : u a j = v (k+1) j - B k * v k j := hu a j
      have bound (j : Fin d) : |u a j| ≤ B k := by
        rw [eq]
        dsimp [v]
        rw [step]
        exact digit_bound (x j) m (R k) (B k) hm (hB k)
      have ht : ((∑ j, u a j * (y j - x j) : ℤ) : ZMod p) = 0 := by
        push_cast
        exact tests a
      have h := corrected_test (u a) (fun j ↦ y j - x j) m (R k) (B k)
        hm hp (pos k) (small k) (hdist k hz) bound (hB k) ht (ne a)
      simp only [eq, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero] at h
      exact h
  have h := hdist r (exact_test r le_rfl)
  have z : ∑ j, |y j - x j| = 0 := by
    have l : (0 : ℤ) ≤ ∑ j, |y j - x j| := sum_nonneg (fun _ _ => abs_nonneg _)
    by_contra bad
    have l1 : (1 : ℤ) ≤ ∑ j, |y j - x j| := by omega
    have := mul_le_mul_of_nonneg_left l1 (pos r).le
    omega
  funext j
  have e := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (y i - x i))).mp z j (mem_univ j)
  exact (sub_eq_zero.mp (abs_eq_zero.mp e)).symm

/-- To discard every possible nonzero carry c, use one linear factor
c - u · (Y - x). Their product has constant nonzero diagonal. After
expansion we only need one vector per monomial, sign and bit. -/
theorem correction {n d M B : ℕ} {E : Type} [Fintype E]
    (x : Fin n → Fin d → ℤ) (u : Fin n → E → Fin d → ℤ) (c : E → ℤ)
    (hne : ∀ a, c a ≠ 0)
    (bound : ∀ i a, |c a + ∑ l, u i a l * x i l| ≤ (M : ℤ))
    (coeff : ∀ i a l, |u i a l| ≤ (M : ℤ))
    (bits : ((d + 1) * M) ^ Fintype.card E < 2 ^ B) :
    ∃ (N : ℕ) (z : Fin N → Fin n → ℝ) (S : Fin n → Finset (Fin N)),
      N ≤ 2 ^ (d + Fintype.card E) * B * 2 ∧
      (∀ i, ∑ t ∈ S i, z t i = 1) ∧
      ∀ i j, (∑ t ∈ S i, z t j) ≠ 0 →
        ∀ a, c a ≠ ∑ l, u i a l * (x j l - x i l) := by
  classical
  let f (i : Fin n) (a : E) : Fin (d + 1) → ℤ :=
    Fin.cons (c a + ∑ l, u i a l * x i l) (fun l ↦ -u i a l)
  let y (i : Fin n) : Fin (d + 1) → ℤ := Fin.cons 1 (x i)
  have hf (i a l) : (f i a l).natAbs ≤ M := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    cases l using Fin.cases with
    | zero => simpa only [f, Fin.cons_zero] using bound i a
    | succ l => simpa only [f, Fin.cons_succ, abs_neg] using coeff i a l
  have factor (i j a) : ∑ l, f i a l * y j l =
      c a - ∑ l, u i a l * (x j l - x i l) := by
    rw [Fin.sum_univ_succ]
    simp only [f, y, Fin.cons_zero, Fin.cons_succ, mul_one, neg_mul, sum_neg_distrib,
      mul_sub, sum_sub_distrib]
    ring
  obtain ⟨N, v, g, hn, hv, ex⟩ := expand_bounded M f y hf
  obtain ⟨z, S, hz⟩ := binary_masks (B := B) v g fun i t ↦ (hv i t).trans_lt bits
  let D : ℤ := ∏ a, c a
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr (fun a _ ↦ hne a)
  have id (i j) : ∑ t ∈ S i, z t j / (D : ℝ) =
      ((∏ a, (c a - ∑ l, u i a l * (x j l - x i l)) : ℤ) : ℝ) / D := by
    rw [← sum_div, ← hz, ← ex]
    simp_rw [factor]
  refine ⟨N * B * 2, fun t j ↦ z t j / (D : ℝ), S, by gcongr, ?_, ?_⟩
  · intro i
    rw [id]
    simp only [sub_self, mul_zero, sum_const_zero, sub_zero]
    exact div_self (by exact_mod_cast hd : (D : ℝ) ≠ 0)
  · intro i j h a ha
    apply h
    rw [id]
    have zero : (∏ e, (c e - ∑ l, u i e l * (x j l - x i l))) = 0 :=
      prod_eq_zero (mem_univ a) (sub_eq_zero.mpr ha)
    rw [zero, Int.cast_zero, zero_div]

/-- Start with t single bits, then double the chunk size at each step.
The sum of the numbers of possible carries is bounded by a geometric series. -/
lemma schedule {d t r : ℕ} (ht : 4 * d ≤ 2 ^ t) (hr : t ≤ r) :
    ∃ (R B : ℕ → ℤ) (A : ℕ → ℕ),
      R 0 = 1 ∧ (∀ k, R (k+1) = B k * R k) ∧
      (∀ k, 0 < R k) ∧ (∀ k, 0 ≤ B k) ∧
      (∀ k, 2 * d * B k ≤ R k * (A k + 1)) ∧
      R r = 2 ^ t * 2 ^ (2 ^ (r - t) - 1 : ℕ) ∧
      (∀ k, 0 < A k → B k = 2) ∧
      (∑ a : Fin r, A a.val) ≤ 2 * 2 ^ t := by
  let w (k : ℕ) : ℕ := 2 ^ (2 ^ (k - t) - 1 : ℕ)
  let R (k : ℕ) := 2 ^ min k t * w k
  let B (k : ℕ) := 2 * w k
  let A (k : ℕ) := 2 ^ t / 2 ^ k
  have early (k : ℕ) (hk : k ≤ t) : w k = 1 := by simp [w, Nat.sub_eq_zero_of_le hk]
  have next (k : ℕ) : R (k+1) = B k * R k := by
    by_cases hk : k < t
    · simp only [R, B, min_eq_left (show k+1 ≤ t from hk), min_eq_left hk.le,
        early _ hk, early _ hk.le, one_mul, pow_succ, mul_comm]
    have e : w (k+1) = 2 * w k * w k := by
      have : 0 < 2 ^ (k - t) := by positivity
      unfold w
      have z : 2 ^ (k + 1 - t) - 1 = 1 + (2 ^ (k - t) - 1) + (2 ^ (k - t) - 1) := by
        rw [show k + 1 - t = k - t + 1 by omega, pow_succ]
        omega
      rw [z, pow_add, pow_add, pow_one]
    simp only [R, B, min_eq_right (by omega : t ≤ k+1), min_eq_right (by omega : t ≤ k), e]
    ring
  refine ⟨fun k ↦ R k, fun k ↦ B k, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [R, early 0 (Nat.zero_le t)]
  · intro k
    change (R (k+1) : ℤ) = (B k : ℤ) * (R k : ℤ)
    exact_mod_cast next k
  · intro k
    unfold R w
    positivity
  · intro k
    exact Int.natCast_nonneg _
  · intro k
    have claim : 2 * d * B k ≤ R k * (A k + 1) := by
      by_cases hk : k ≤ t
      · simp only [R, B, min_eq_left hk, early k hk, mul_one]
        rw [show 2 * d * 2 = 4 * d by ring]
        exact ht.trans (Nat.lt_mul_div_succ (2 ^ t) (by positivity : 0 < 2 ^ k)).le
      rw [show R k = 2 ^ t * w k by simp [R, min_eq_right (le_of_not_ge hk)]]
      calc
        _ = 4 * d * w k := by unfold B; ring
        _ ≤ 2 ^ t * w k := Nat.mul_le_mul_right _ ht
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    change 2 * (d : ℤ) * (B k : ℤ) ≤ (R k : ℤ) * ((A k : ℤ) + 1)
    exact_mod_cast claim
  · simp [R, w, min_eq_right hr]
  · intro k hk
    have h : 2 ^ k ≤ 2 ^ t := by
      by_contra! bad
      exact (Nat.ne_of_gt hk) (Nat.div_eq_of_lt bad)
    have hkt := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    simp [B, early k hkt]
  · have half (k) : 2 * A (k+1) ≤ A k := by
      unfold A
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le _ _
    have total (l : ℕ) : (∑ k ∈ range l, A k) + 2 * A l ≤ 2 * 2^t := by
      induction l with
      | zero => simp [A]
      | succ l ih =>
        rw [sum_range_succ]
        have := half l
        omega
    rw [← Finset.sum_range]
    exact (Nat.le_add_right _ _).trans (total r)

/-- Coefficient bound for a degree-one correction factor. -/
lemma affine_bound {d m p T : ℕ} (hp : m < p) (ht : d ≤ T)
    (x u : Fin d → ℤ) (c : ℤ)
    (hx : ∀ j, 0 ≤ x j ∧ x j < m) (hu : ∀ j, |u j| ≤ 2)
    (hc : |c| ≤ (p : ℤ) * (2 * T)) :
    |c + ∑ l, u l * x l| ≤ ((4 * T * p : ℕ) : ℤ) := by
  have per (l : Fin d) : |u l * x l| ≤ 2 * (p : ℤ) := by
    rw [abs_mul, abs_of_nonneg (hx l).1]
    exact mul_le_mul (hu l) ((hx l).2.le.trans (by exact_mod_cast hp.le))
      (hx l).1 (by decide)
  have total : |∑ l, u l * x l| ≤ (d : ℤ) * (2 * p) := by
    refine (abs_sum_le_sum_abs (fun l ↦ u l * x l) univ).trans ?_
    have e : ∑ _l : Fin d, 2 * (p : ℤ) = (d : ℤ) * (2 * p) := by simp
    rw [← e]
    exact sum_le_sum fun l _ ↦ per l
  have numeric : (p : ℤ) * (2 * T) + (d : ℤ) * (2 * p) ≤ ((4 * T * p : ℕ) : ℤ) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right (show (d : ℤ) ≤ T by exact_mod_cast ht)
      (Int.natCast_nonneg p)]
  exact (abs_add_le c (∑ l, u l * x l)).trans ((add_le_add hc total).trans numeric)

/-- Turn the list of carries into a common set of masks. The count of
linear factors includes both signs at each digit. -/
lemma masks_for_digits {n d m p r T L : ℕ}
    (hm : 0 < m) (hp : m < p) (hd : 0 < d) (ht : 4 * d ≤ T)
    (bits : ((d + 1) * (4 * T * p)) ^ (4 * T) < 2 ^ L)
    (x : Fin n → Fin d → ℤ) (hx : ∀ i j, 0 ≤ x i j ∧ x i j < m)
    (A : ℕ → ℕ) (total : (∑ a : Fin r, A a.val) ≤ 2 * T)
    (u : Fin n → Fin r → Fin d → ℤ)
    (hbit : ∀ i (a : Fin r) j, 0 < A a.val → |u i a j| ≤ 2) :
    ∃ (N : ℕ) (z : Fin N → Fin n → ℝ) (S : Fin n → Finset (Fin N)),
      N ≤ 2 ^ (d + 4 * T) * L * 2 ∧ (∀ i, ∑ t ∈ S i, z t i = 1) ∧
      ∀ i l, (∑ t ∈ S i, z t l) ≠ 0 →
        ∀ (a : Fin r) (b : Fin (A a.val) × Bool),
          (p : ℤ) * carry b ≠ ∑ j, u i a j * (x l j - x i j) := by
  classical
  have ht0 : 0 < T := by omega
  let E := Σ a : Fin r, Fin (A a.val) × Bool
  let c (e : E) := (p : ℤ) * carry e.2
  let M := 4 * T * p
  have hcard : Fintype.card E ≤ 4 * T := by
    simp only [E, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, ← sum_mul]
    omega
  have ibits : ((d + 1) * M) ^ Fintype.card E < 2 ^ L :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by unfold M; have : 0 < p := hm.trans hp; positivity)
      hcard) bits
  have cn (e : E) : c e ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (hm.trans hp).ne') (carry_bounds e.2).1
  have digit (i : Fin n) (e : E) (j : Fin d) : |u i e.1 j| ≤ 2 :=
    hbit i e.1 j (Nat.zero_lt_of_lt e.2.1.isLt)
  have mt : (2 : ℤ) ≤ M := by
    exact_mod_cast (show 2 ≤ M from by
      unfold M
      have : 1 ≤ T * p := Nat.mul_pos (by positivity) (hm.trans hp)
      rw [mul_assoc]
      omega)
  have bound (i : Fin n) (e : E) :
      |c e + ∑ l, u i e.1 l * x i l| ≤ (M : ℤ) := by
    have p0 : (0 : ℤ) ≤ p := Int.natCast_nonneg _
    have hA : A e.1.val ≤ 2 * T :=
      (single_le_sum (f := fun a : Fin r ↦ A a.val) (fun _ _ ↦ Nat.zero_le _) (mem_univ e.1)).trans total
    have hb : |c e| ≤ (p : ℤ) * (2 * T) := by
      unfold c
      rw [abs_mul, abs_of_nonneg p0]
      exact mul_le_mul_of_nonneg_left ((carry_bounds e.2).2.trans (by exact_mod_cast hA)) p0
    exact affine_bound hp (by omega : d ≤ T) (x i) (u i e.1) (c e) (hx i) (digit i e) hb
  obtain ⟨N, z, S, hn, diag, vanish⟩ := correction (E := E) (M := M) (B := L) x (fun i (e : E) ↦ u i e.1) c cn bound
    (fun i e l ↦ (digit i e l).trans mt) ibits
  refine ⟨N, z, S, hn.trans ?_, diag, fun i l h a b ↦ vanish i l h ⟨a, b⟩⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left hcard d)))

/-- A finite parameter bound. For every signed carry on a digit, the
correction uses one affine factor. There are at most 4·2^t such factors. -/
theorem corrected_bound {n d m p r t L : ℕ} [Fact p.Prime]
    (hd : 0 < d) (hm : 0 < m) (hp : m < p)
    (size : d * m ^ 2 * n ≤ m ^ d) (ht : 4 * d ≤ 2 ^ t) (hr : t ≤ r)
    (big : 2 * d * m < 2 ^ t * 2 ^ (2 ^ (r - t) - 1 : ℕ))
    (bits : ((d + 1) * (4 * 2 ^ t * p)) ^ (4 * 2 ^ t) < 2 ^ L) :
    ∃ k : ℕ, k ≤ p ^ (d + 2*r + 1) * (2 ^ (d + 4 * 2 ^ t) * L * 2) ∧
      Universal n k := by
  classical
  obtain ⟨x, inj, hx, hs⟩ := level hd hm size
  obtain ⟨R, B, A, start, step, pos, hB, small, last, bit, total⟩ := schedule ht hr
  let u (i : Fin n) (a : Fin r) (j : Fin d) :=
    R (a.val+1) * x i j / m - B a.val * (R a.val * x i j / m)
  have digit (i : Fin n) (a : Fin r) (j : Fin d) (ha : 0 < A a.val) : |u i a j| ≤ 2 := by
    unfold u
    rw [step, bit a.val ha]
    exact digit_bound _ _ _ _ (by exact_mod_cast hm) (by decide)
  obtain ⟨N, z, S, hn, diag, vanish⟩ :=
    masks_for_digits hm hp hd ht bits x hx A total u digit
  have slots : n ≤ p ^ d :=
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < d * m ^ 2)).trans size).trans
      (Nat.pow_le_pow_left hp.le d)
  refine ⟨p ^ (d + 2*r + 1) * N, Nat.mul_le_mul_left _ hn, ?_⟩
  apply universal_of_masked_tests (fun i j ↦ (x i j : ZMod p)) (fun i a j ↦ (u i a j : ZMod p))
    slots z S diag
  intro i l h
  by_contra! bad
  apply h
  apply inj
  have stop : 2 * d * (m : ℤ) < R r := by rw [last]; exact_mod_cast big
  exact corrected_separation (r := r) (p := p) m R B A (by exact_mod_cast hm) (by exact_mod_cast hp)
    start step pos hB small stop (x i) (x l) (hx i) (hs i l) (u i) (fun _ _ ↦ rfl)
    bad.2 (vanish i l bad.1)

/-- Use s bits per coordinate and h + 4 coordinates. Taking s of order
√(log n / log log n) and h = ⌈(log₂ n)/s⌉ gives the overhead
exp(O(√(log n · log log n))). All finite estimates here are in integers. -/
theorem sharp_scale {n s h : ℕ} (hs : 2 ≤ s) (sh : s ≤ h)
    (room : h + 4 ≤ 2 ^ (s * 2)) (hn : n ≤ 2 ^ (s*h)) :
    ∃ k : ℕ, k ≤ 2 ^ (s*h + 128*h + 8*s*Nat.clog 2 (h+4)) ∧ Universal n k := by
  let d := h+4
  let m : ℕ := 2 ^ s
  let u := Nat.clog 2 d
  let t := u+2
  let r := t+u+1
  let L := (2*u+s+6)*(4*2^t)+1
  have hd : 0 < d := by unfold d; omega
  have hm : 0 < m := by unfold m; positivity
  have du : d ≤ 2 ^ u := Nat.le_pow_clog (by decide : 1 < 2) d
  have usmall : 2 ^ u ≤ 2*d := by
    by_cases hu : u = 0
    · rw [hu, pow_zero]; omega
    have hu' : 2 ^ (u-1) < d := Nat.pow_lt_of_lt_clog (show u-1 < u by omega)
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ u), pow_succ]
    omega
  have ht : 4 * d ≤ 2 ^ t := by
    unfold t
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_right 4 du
  have ht' : 4 * 2 ^ t ≤ 32 * d := by
    unfold t
    rw [pow_add]
    omega
  have size : d * m ^ 2 * n ≤ m ^ d := by
    have dm : d ≤ m ^ 2 := by unfold m; rw [← pow_mul]; exact room
    calc
      _ ≤ m ^ 2 * m ^ 2 * 2 ^ (s*h) := Nat.mul_le_mul (Nat.mul_le_mul_right _ dm) hn
      _ = m ^ d := by
        unfold m d
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
        congr 1
        ring
  have big : 2 * d * m < 2 ^ t * 2 ^ (2 ^ (r - t) - 1 : ℕ) := by
    have lt : 2*d < 2^t := by omega
    refine (Nat.mul_lt_mul_of_pos_right lt hm).trans_le (Nat.mul_le_mul_left _ ?_)
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [show r - t = u+1 by unfold r; omega, pow_succ]
    unfold d at du
    omega
  obtain ⟨p, pp, mp, low⟩ := Nat.exists_prime_lt_and_le_two_mul m hm.ne'
  let : Fact p.Prime := ⟨pp⟩
  have low' : p ≤ 2 ^ (s+1) := by rw [pow_succ, mul_comm]; exact low
  have d1 : d+1 ≤ 2 ^ (u+1) := by rw [pow_succ]; omega
  have size' : (d + 1) * (4 * 2 ^ t * p) ≤ 2 ^ (2*u+s+6) := by
    calc
      _ ≤ 2 ^ (u+1) * (4 * 2 ^ t * 2 ^ (s+1)) :=
        Nat.mul_le_mul d1 (Nat.mul_le_mul_left _ low')
      _ = _ := by
        rw [show 4 = 2 ^ 2 by decide, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        unfold t
        omega
  have bits : ((d+1)*(4*2^t*p)) ^ (4*2^t) < 2 ^ L := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_left size' _) ?_
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by unfold L; omega)
  have hl : L ≤ 2 ^ (3*u+s+10) := by
    calc
      L ≤ (2*u+s+6+1)*(4*2^t) := by
        unfold L
        rw [add_mul (2*u+s+6) 1, one_mul]
        have : 0 < 2^t := by positivity
        omega
      _ ≤ 2 ^ (2*u+s+6)*(4*2^t) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = _ := by
        rw [show 4 = 2 ^ 2 by decide, ← pow_add, ← pow_add]
        congr 1
        unfold t
        omega
  obtain ⟨k, hk, hu⟩ := corrected_bound hd hm mp size ht (by unfold r; omega) big bits
  refine ⟨k, hk.trans ?_, hu⟩
  calc
    _ ≤ (2 ^ (s+1)) ^ (d+2*r+1) * (2 ^ (d + 32*d) * 2 ^ (3*u+s+10) * 2) := by
      gcongr
      norm_num
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_succ, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change _ ≤ s*h + 128*h + 8*s*u
      unfold r t d
      nlinarith only [hs, sh, Nat.mul_le_mul_right u hs, Nat.zero_le u]

/-- A multiple of log s is at most s plus an explicit constant.
This absorbs the overhead in the requested exponent. -/
theorem exponent_bound (s b : ℕ) (hb : 1 ≤ b) :
    let D := 264*b + 16*b*(16*b+6) + 2
    b * ((s+2)*(s+2) + 128*(s+2) + 8*(s+2)*Nat.clog 2 (s+6)) ≤
      D^2 + 2*D + (b+1)*s^2 := by
  intro D
  let a := 16*b
  have ha : 0 < a := by unfold a; omega
  have hu : Nat.clog 2 (s+6) ≤ a + 6 + s / a := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    have hx := Nat.lt_mul_div_succ s ha
    calc
      _ ≤ (a+6)*(s/a+1) := by nlinarith only [hx, Nat.zero_le (s / a)]
      _ ≤ 2 ^ (a+6) * 2 ^ (s/a) :=
        Nat.mul_le_mul (Nat.lt_two_pow_self (n := a+6)).le Nat.lt_two_pow_self
  have h1 : a * Nat.clog 2 (s+6) ≤ a * (a+6) + s := by
    exact (Nat.mul_le_mul_left a hu).trans (by rw [mul_add a (a+6)]; gcongr; exact Nat.mul_div_le _ _)
  have h2 : D*s ≤ s^2 + D^2 := by
    rw [sq, sq]
    rcases le_total D s with h | h
    · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_right _ _)
    · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_left _ _)
  have h3 := Nat.mul_le_mul_left (s+2) h1
  unfold a at h3
  unfold D at *
  nlinarith only [h2, h3, Nat.zero_le b, Nat.zero_le ((264*b + 16*b*(16*b+6) + 2)^2)]

/-- For every positive integer b a single table satisfies k^b = O_b(n^(b+1)). -/
theorem all_batches (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, k ^ b ≤ C * n ^ (b+1) ∧ Universal n k := by
  let D := 264*b + 16*b*(16*b+6) + 2
  refine ⟨2 ^ (D^2 + 2*D), ?_⟩
  intro n hn
  have ex : ∃ t : ℕ, n ≤ 2 ^ ((t+1)^2) := by
    exact ⟨n, (Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by decide) (by nlinarith))⟩
  let s := Nat.find ex
  have lo : 2 ^ (s^2) ≤ n := by
    by_cases h : s = 0
    · simp [h]; omega
    have h₁ := Nat.find_min ex (m := s-1) (show s-1 < s from by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at h₁
    exact le_of_not_ge h₁
  have hi : n ≤ 2 ^ ((s+2)*(s+2)) := by
    rw [← sq]
    exact (show n ≤ 2 ^ ((s+1)^2) from Nat.find_spec ex).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) 2))
  have room : s+2+4 ≤ 2 ^ ((s+2)*2) := by
    calc
      _ ≤ 2 * 2 ^ (s+2) := by have := Nat.lt_two_pow_self (n := s+2); omega
      _ = 2 ^ (s+2+1) := by rw [pow_succ 2 (s+2), mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨k, hk, hM⟩ := sharp_scale (by omega) le_rfl room hi
  refine ⟨k, (Nat.pow_le_pow_left hk b).trans ?_, hM⟩
  rw [← pow_mul, mul_comm _ b]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (exponent_bound s b hb)).trans ?_
  rw [pow_add, mul_comm (b+1) (s^2), pow_mul 2 (s^2)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)

/-- Repeating the same label throughout a row gives a construction using
only zeros and ones, with a direct certificate for the span membership. -/
theorem matrices_of_universal {n k : ℕ} (h : Universal n k) :
    ∃ M : Fin k → Matrix (Fin n) (Fin n) ℝ, (∀ t, IsInput (M t)) ∧
      (∀ t i j, M t i j = 0 ∨ M t i j = 1) ∧
      ∀ i : Fin n, outputMat i ∈ Submodule.span ℝ (Set.range M) := by
  obtain ⟨c, hc⟩ := h
  choose S dis readout using fun i ↦ hc (fun _ ↦ i)
  let M (t : Fin k) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if t ∈ S i j then 1 else 0
  have bit (t i j) : M t i j = 0 ∨ M t i j = 1 := by
    simp only [M, Matrix.of_apply]
    split <;> simp
  refine ⟨M, ?_, bit, ?_⟩
  · intro t
    refine ⟨fun i j ↦ Or.inr (bit t i j), ?_⟩
    intro i j j' hj hj'
    by_contra hne
    have mem (u) (hu : M t i u ≠ 0) : t ∈ S i u := by
      by_contra h
      exact hu (by simp [M, h])
    exact disjoint_left.mp (dis i j j' hne) (mem j hj) (mem j' hj')
  · intro l
    have he : outputMat l = ∑ t, c t l • M t := by
      ext i j
      have hf : (univ.filter fun t ↦ t ∈ S i j) = S i j := by ext; simp
      simp only [Matrix.sum_apply, Matrix.smul_apply, outputMat, M, Matrix.of_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, ← sum_filter, hf, readout]
    rw [he]
    exact Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- The sharper finite bound in the original matrix formulation. -/
theorem binary_scale {n s h : ℕ} (hs : 2 ≤ s) (sh : s ≤ h)
    (room : h + 4 ≤ 2 ^ (s * 2)) (hn : n ≤ 2 ^ (s*h)) :
    ∃ k : ℕ, k ≤ 2 ^ (s*h + 128*h + 8*s*Nat.clog 2 (h+4)) ∧
      ∃ M : Fin k → Matrix (Fin n) (Fin n) ℝ,
        (∀ t, IsInput (M t)) ∧ (∀ t i j, M t i j = 0 ∨ M t i j = 1) ∧
        ∀ i : Fin n, outputMat i ∈ Submodule.span ℝ (Set.range M) := by
  obtain ⟨k, hk, hM⟩ := sharp_scale hs sh room hn
  exact ⟨k, hk, matrices_of_universal hM⟩

theorem matrix_bound (b : ℕ) (hb : 1 ≤ b) :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ k : ℕ, k ^ b ≤ C * n ^ (b + 1) ∧
        ∃ M : Fin k → Matrix (Fin n) (Fin n) ℝ,
          (∀ t, IsInput (M t)) ∧ (∀ t i j, M t i j = 0 ∨ M t i j = 1) ∧
          ∀ i : Fin n, outputMat i ∈ Submodule.span ℝ (Set.range M) := by
  obtain ⟨C, h⟩ := all_batches b hb
  refine ⟨C, ?_⟩
  intro n hn
  obtain ⟨k, hk, u⟩ := h n hn
  exact ⟨k, hk, matrices_of_universal u⟩

end SparseRows

theorem OMA.solution : OMA.R_mo_393807_R1.H1 :=
  SparseRows.all_batches
