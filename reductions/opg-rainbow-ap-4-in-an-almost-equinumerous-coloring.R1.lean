import OMAStatements.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring

/-!
# Affine normalization of almost equinumerous rainbow progressions

For a prime greater than 3, exactly one color has an exceptional class size. It is
larger than the other classes for primes congruent to 1 modulo 4 and smaller for
primes congruent to 3 modulo 4. Relabel it as color 0. The affine symmetry of the
prime field places a point of color 0 at 0 and a point of color 1 at 1. In each
normalized coloring it suffices to find a pair of distinct middle points with four
colors on the pair and its two reflected endpoints.
-/

namespace OMA.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R1

open OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring

/-- The number of elements of the given color. -/
private noncomputable def fiberSize {p : ℕ} (col : ZMod p → Fin 4) (i : Fin 4) : ℕ :=
  Set.ncard {z | col z = i}

/-- The extra point above the common lower bound, after relabeling the exceptional color as 0. -/
private def extra (r : ℕ) (i : Fin 4) : ℕ :=
  if i = 0 then (if r = 1 then 1 else 0) else (if r = 1 then 0 else 1)

/-- The four colors determined by an ordered pair of middle points. -/
private def centeredColors {p : ℕ} (col : ZMod p → Fin 4) (x y : ZMod p) : Fin 4 → Fin 4 :=
  ![col (2 * x - y), col x, col y, col (2 * y - x)]

private theorem sum_fiberSize {p : ℕ} [NeZero p] (col : ZMod p → Fin 4) :
    (∑ i, fiberSize col i) = p := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := col) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, ZMod.card] at h
  calc
    (∑ i, fiberSize col i) = ∑ i, (Finset.univ.filter fun z => col z = i).card := by
      apply Finset.sum_congr rfl
      intro i _
      unfold fiberSize
      rw [Set.ncard_eq_toFinset_card]
      congr 1
      ext z
      simp
    _ = p := h.symm

private theorem normalize_bits (b : Fin 4 → Bool) (r : ℕ) (hr : r = 1 ∨ r = 3)
    (hs : (∑ i, if b i then (1 : ℕ) else 0) = r) :
    ∃ k : Fin 4, ∀ i, (if b (Equiv.swap 0 k i) then (1 : ℕ) else 0) = extra r i := by
  rcases hr with rfl | rfl
  · exact (by decide : ∀ b : Fin 4 → Bool, (∑ i, if b i then (1 : ℕ) else 0) = 1 →
      ∃ k : Fin 4, ∀ i, (if b (Equiv.swap 0 k i) then (1 : ℕ) else 0) = extra 1 i) b hs
  · exact (by decide : ∀ b : Fin 4 → Bool, (∑ i, if b i then (1 : ℕ) else 0) = 3 →
      ∃ k : Fin 4, ∀ i, (if b (Equiv.swap 0 k i) then (1 : ℕ) else 0) = extra 3 i) b hs

private theorem normalized_sizes {p : ℕ} [NeZero p] {col : ZMod p → Fin 4}
    (hcol : AlmostEquinumerous col) (hp : p % 4 = 1 ∨ p % 4 = 3) :
    ∃ k : Fin 4, ∀ i, fiberSize col (Equiv.swap 0 k i) = p / 4 + extra (p % 4) i := by
  let b (i : Fin 4) := decide (fiberSize col i = p / 4 + 1)
  have hsize (i : Fin 4) : fiberSize col i = p / 4 + (if b i then 1 else 0) := by
    have hi : fiberSize col i = p / 4 ∨ fiberSize col i = (p + 3) / 4 := hcol i
    have hceil : (p + 3) / 4 = p / 4 + 1 := by omega
    rcases hi with h | h
    · simp [b, h]
    · rw [hceil] at h
      simp [b, h]
  have hs := sum_fiberSize col
  simp_rw [hsize] at hs
  rw [Finset.sum_add_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  obtain ⟨k, hk⟩ := normalize_bits b (p % 4) hp (by omega)
  exact ⟨k, fun i => (hsize _).trans (congrArg (p / 4 + ·) (hk i))⟩

private theorem transport_fiber {p : ℕ} (col : ZMod p → Fin 4)
    (e : Equiv.Perm (ZMod p)) (k : Fin 4) (i : Fin 4) :
    fiberSize (fun z => Equiv.swap 0 k (col (e z))) i = fiberSize col (Equiv.swap 0 k i) := by
  have hset : {z | Equiv.swap 0 k (col (e z)) = i} = e ⁻¹' {z | col z = Equiv.swap 0 k i} := by
    ext z
    change Equiv.swap 0 k (col (e z)) = i ↔ col (e z) = Equiv.swap 0 k i
    constructor
    · intro h
      simpa using congrArg (Equiv.swap 0 k) h
    · intro h
      simpa using congrArg (Equiv.swap 0 k) h
  unfold fiberSize
  rw [hset]
  exact congrArg ENat.toNat (Set.encard_preimage_of_bijective e.bijective _)

private theorem witness_of_normalized {p N r : ℕ} [Fact p.Prime]
    (h : ∀ p : ℕ, N ≤ p → p.Prime → p % 4 = r →
      ∀ col : ZMod p → Fin 4, col 0 = 0 → col 1 = 1 →
        (∀ i, fiberSize col i = p / 4 + extra r i) →
        ∃ x y : ZMod p, x ≠ y ∧ Function.Injective (centeredColors col x y))
    (hN : N ≤ p) (hp : 4 ≤ p) (hr : p % 4 = r) (hres : p % 4 = 1 ∨ p % 4 = 3)
    (col : ZMod p → Fin 4) (hcol : AlmostEquinumerous col) :
    ∃ a d : ZMod p, d ≠ 0 ∧ Function.Injective (fun i : Fin 4 => col (a + i.val * d)) := by
  obtain ⟨k, hk⟩ := normalized_sizes hcol hres
  let swap := Equiv.swap (0 : Fin 4) k
  have hnonempty (i : Fin 4) : {z : ZMod p | col z = swap i}.Nonempty := by
    apply (Set.ncard_pos (s := {z : ZMod p | col z = swap i})).mp
    change 0 < fiberSize col (swap i)
    rw [hk i]
    omega
  obtain ⟨a, ha⟩ := hnonempty 0
  obtain ⟨b, hb⟩ := hnonempty 1
  have hab : b - a ≠ 0 := by
    intro hd
    have he := sub_eq_zero.mp hd
    have h01 : swap 1 = swap 0 := hb.symm.trans (he ▸ ha)
    exact (by decide : (1 : Fin 4) ≠ 0) (swap.injective h01)
  let e : Equiv.Perm (ZMod p) := (Equiv.mulRight₀ (b - a) hab).trans (Equiv.addLeft a)
  have he (z : ZMod p) : e z = a + z * (b - a) := by simp [e]
  let normalized (z : ZMod p) := swap (col (e z))
  have hzero : normalized 0 = 0 := by
    change swap (col (e 0)) = 0
    rw [he, zero_mul, add_zero, show col a = swap 0 from ha]
    exact Equiv.swap_apply_self _ _ _
  have hone : normalized 1 = 1 := by
    have heb : e 1 = b := by rw [he, one_mul]; ring
    change swap (col (e 1)) = 1
    rw [heb, show col b = swap 1 from hb]
    exact Equiv.swap_apply_self _ _ _
  have hclasses (i : Fin 4) : fiberSize normalized i = p / 4 + extra r i := by
    rw [show fiberSize normalized i = fiberSize col (swap i) from transport_fiber col e k i,
      hk i, hr]
  obtain ⟨x, y, hxy, hcolors⟩ := h p hN Fact.out hr normalized hzero hone hclasses
  refine ⟨e (2 * x - y), (y - x) * (b - a), mul_ne_zero (sub_ne_zero.mpr hxy.symm) hab, ?_⟩
  have hmiddle (i : Fin 4) : (![2 * x - y, x, y, 2 * y - x] : Fin 4 → ZMod p) i =
      2 * x - y + i.val * (y - x) := by
    fin_cases i <;> simp <;> ring
  have hcenter (i : Fin 4) : centeredColors normalized x y i =
      normalized ((![2 * x - y, x, y, 2 * y - x] : Fin 4 → ZMod p) i) := by
    fin_cases i <;> rfl
  have hword (i : Fin 4) :
      centeredColors normalized x y i =
        swap (col (e (2 * x - y) + i.val * ((y - x) * (b - a)))) := by
    rw [hcenter, hmiddle]
    apply congrArg (fun z => swap (col z))
    simp only [he]
    ring
  intro i j hij
  apply hcolors
  rw [hword, hword]
  exact congrArg swap hij

/-- The exceptional color has the larger class when the prime is 1 modulo 4. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → p % 4 = 1 →
    ∀ col : ZMod p → Fin 4, col 0 = 0 → col 1 = 1 →
      (∀ i, Set.ncard {z | col z = i} = p / 4 + (if i = 0 then 1 else 0)) →
      ∃ x y : ZMod p, x ≠ y ∧
        Function.Injective (![col (2 * x - y), col x, col y, col (2 * y - x)] : Fin 4 → Fin 4)

/-- The exceptional color has the smaller class when the prime is 3 modulo 4. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → p % 4 = 3 →
    ∀ col : ZMod p → Fin 4, col 0 = 0 → col 1 = 1 →
      (∀ i, Set.ncard {z | col z = i} = p / 4 + (if i = 0 then 0 else 1)) →
      ∃ x y : ZMod p, x ≠ y ∧
        Function.Injective (![col (2 * x - y), col x, col y, col (2 * y - x)] : Fin 4 → Fin 4)

theorem main : H1 → H2 → type_of% @OMA.S_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring.main := by
  rintro ⟨N₁, h₁⟩ ⟨N₃, h₃⟩
  refine ⟨max (max N₁ N₃) 4, fun p hp hprime col hcol => ?_⟩
  let _ : Fact p.Prime := ⟨hprime⟩
  have hp4 : 4 ≤ p := (le_max_right _ _).trans hp
  have hpodd := hprime.eq_two_or_odd.resolve_left (by omega)
  have hres : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hmax : max N₁ N₃ ≤ p := (le_max_left _ _).trans hp
  rcases hres with hres | hres
  · exact witness_of_normalized h₁ ((le_max_left _ _).trans hmax) hp4 hres (Or.inl hres) col hcol
  · exact witness_of_normalized h₃ ((le_max_right _ _).trans hmax) hp4 hres (Or.inr hres) col hcol

end OMA.R_opg_rainbow_ap_4_in_an_almost_equinumerous_coloring_R1
