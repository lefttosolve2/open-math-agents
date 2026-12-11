import OMAStatements.S_oeis_a292224

-- Reduction oeis-a292224.R1 of the two diameter-six prime triplet conjectures.
-- Credit: @para1lel

namespace OMA.R_oeis_a292224_R1

private theorem mod_add_ne_zero {p a q : ℕ} (hp : (p + a).Prime)
    (hq : 2 ≤ q) (hlt : q < p + a) (hdvd : q ∣ 30) : (p % 30 + a) % q ≠ 0 := by
  have hmod : (p % 30 + a) % q = (p + a) % q := by
    rw [Nat.add_mod (p % 30) a q, Nat.mod_mod_of_dvd p hdvd, ← Nat.add_mod]
  intro hz
  have heq := (Nat.dvd_prime_two_le hp hq).mp (Nat.dvd_of_mod_eq_zero (hmod ▸ hz))
  omega

private theorem residues026 (p : ℕ) (h : 5 < p) (hp : p.Prime)
    (ha : (p + 2).Prime) (hb : (p + 6).Prime) : p % 30 = 11 ∨ p % 30 = 17 := by
  have hp' : (p + 0).Prime := hp
  have h2 := mod_add_ne_zero hp' (q := 2) (by decide) (by omega) (by decide)
  have h30 := mod_add_ne_zero hp' (q := 3) (by decide) (by omega) (by decide)
  have h32 := mod_add_ne_zero ha (q := 3) (by decide) (by omega) (by decide)
  have h50 := mod_add_ne_zero hp' (q := 5) (by decide) (by omega) (by decide)
  have h52 := mod_add_ne_zero ha (q := 5) (by decide) (by omega) (by decide)
  have h56 := mod_add_ne_zero hb (q := 5) (by decide) (by omega) (by decide)
  have hbound : p % 30 < 30 := Nat.mod_lt _ (by decide)
  interval_cases hr : p % 30 <;> norm_num at *

private theorem residues046 (p : ℕ) (h : 5 < p) (hp : p.Prime)
    (ha : (p + 4).Prime) (hb : (p + 6).Prime) : p % 30 = 7 ∨ p % 30 = 13 := by
  have hp' : (p + 0).Prime := hp
  have h2 := mod_add_ne_zero hp' (q := 2) (by decide) (by omega) (by decide)
  have h30 := mod_add_ne_zero hp' (q := 3) (by decide) (by omega) (by decide)
  have h34 := mod_add_ne_zero ha (q := 3) (by decide) (by omega) (by decide)
  have h50 := mod_add_ne_zero hp' (q := 5) (by decide) (by omega) (by decide)
  have h54 := mod_add_ne_zero ha (q := 5) (by decide) (by omega) (by decide)
  have h56 := mod_add_ne_zero hb (q := 5) (by decide) (by omega) (by decide)
  have hbound : p % 30 < 30 := Nat.mod_lt _ (by decide)
  interval_cases hr : p % 30 <;> norm_num at *

/-- Removing the small starts leaves two affine images of sets of block indices. -/
private theorem triplet_infinite_iff (a r s : ℕ)
    (hres : ∀ p : ℕ, 5 < p → p.Prime → (p + a).Prime → (p + 6).Prime →
      p % 30 = r ∨ p % 30 = s) :
    {p : ℕ | p.Prime ∧ (p + a).Prime ∧ (p + 6).Prime}.Infinite ↔
      {k : ℕ | ((30 * k + r).Prime ∧ (30 * k + r + a).Prime ∧
        (30 * k + r + 6).Prime) ∨ ((30 * k + s).Prime ∧ (30 * k + s + a).Prime ∧
        (30 * k + s + 6).Prime)}.Infinite := by
  let t : Set ℕ := {p | p.Prime ∧ (p + a).Prime ∧ (p + 6).Prime}
  let u : Set ℕ := {k | 30 * k + r ∈ t}
  let v : Set ℕ := {k | 30 * k + s ∈ t}
  change t.Infinite ↔ (u ∪ v).Infinite
  have hcover : t ⊆ Set.Iic 5 ∪ (fun k : ℕ => 30 * k + r) '' u ∪
      (fun k : ℕ => 30 * k + s) '' v := by
    intro p hp
    by_cases hsmall : p ≤ 5
    · exact Or.inl (Or.inl hsmall)
    rcases hres p (by omega) hp.1 hp.2.1 hp.2.2 with hr | hs
    · have heq : 30 * (p / 30) + r = p := by omega
      exact Or.inl (Or.inr ⟨p / 30, by simpa only [u, Set.mem_ofPred_eq, heq] using hp, heq⟩)
    · have heq : 30 * (p / 30) + s = p := by omega
      exact Or.inr ⟨p / 30, by simpa only [v, Set.mem_ofPred_eq, heq] using hp, heq⟩
  have affine_injective (b : ℕ) : Function.Injective (fun k : ℕ => 30 * k + b) := by
    intro x y h
    change 30 * x + b = 30 * y + b at h
    omega
  have hr := affine_injective r
  have hs := affine_injective s
  rw [Set.infinite_union]
  constructor
  · intro ht
    simpa only [Set.infinite_union, Set.infinite_image_iff hr.injOn,
      Set.infinite_image_iff hs.injOn, (Set.finite_Iic 5).not_infinite, false_or] using
      ht.mono hcover
  · rintro (hu | hv)
    · exact ((Set.infinite_image_iff hr.injOn).2 hu).mono (by rintro _ ⟨k, hk, rfl⟩; exact hk)
    · exact ((Set.infinite_image_iff hs.injOn).2 hv).mono (by rintro _ ⟨k, hk, rfl⟩; exact hk)

/-- The `(0, 2, 6)` pattern has infinitely many block indices in residues 11 or 17. -/
def H1 : Prop := {k : ℕ | ((30 * k + 11).Prime ∧ (30 * k + 13).Prime ∧
  (30 * k + 17).Prime) ∨ ((30 * k + 17).Prime ∧ (30 * k + 19).Prime ∧
  (30 * k + 23).Prime)}.Infinite

/-- The `(0, 4, 6)` pattern has infinitely many block indices in residues 7 or 13. -/
def H2 : Prop := {k : ℕ | ((30 * k + 7).Prime ∧ (30 * k + 11).Prime ∧
  (30 * k + 13).Prime) ∨ ((30 * k + 13).Prime ∧ (30 * k + 17).Prime ∧
  (30 * k + 19).Prime)}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292224.main := by
  intro h1 h2
  exact ⟨(triplet_infinite_iff 2 11 17 residues026).2 h1,
    (triplet_infinite_iff 4 7 13 residues046).2 h2⟩

end OMA.R_oeis_a292224_R1
