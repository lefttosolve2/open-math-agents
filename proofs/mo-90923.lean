import OMAStatements.S_mo_90923
import Mathlib

namespace OMA.S_mo_90923

private def cycGen (m : ℕ) : Set (Multiplicative (ZMod m)) :=
  {p | p = Multiplicative.ofAdd (1 : ZMod m) ∨ p = Multiplicative.ofAdd (-1 : ZMod m)}

private lemma walk_split {G : Type*} [Group G] (S : Set G) (m : ℕ) :
    ∀ {n : ℕ} {x y : G × Multiplicative (ZMod m)},
      Walk (axes S m) n x y →
      ∃ a b : ℕ, a + b = n ∧ Walk S a x.1 y.1 ∧ Walk (cycGen m) b x.2 y.2
  | _, _, _, .nil x => ⟨0, 0, rfl, .nil x.1, .nil x.2⟩
  | _, _, _, .step p hs => by
      obtain ⟨a, b, hab, h1, h2⟩ := walk_split S m p
      rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · refine ⟨a + 1, b, by omega, h1.step hs1, ?_⟩
        simpa [hs2] using h2
      · refine ⟨a, b + 1, by omega, ?_, h2.step hs2⟩
        simpa [hs1] using h1

private lemma walk_lift_left {G : Type*} [Group G] (S : Set G) (m : ℕ)
    (z : Multiplicative (ZMod m)) :
    ∀ {a : ℕ} {x1 y1 : G}, Walk S a x1 y1 → Walk (axes S m) a (x1, z) (y1, z)
  | _, _, _, .nil x1 => .nil (x1, z)
  | _, _, _, .step p hs => by
      have ih := walk_lift_left S m z p
      have hmem : ((_, (1 : Multiplicative (ZMod m))) : G × Multiplicative (ZMod m)) ∈ axes S m :=
        Or.inl ⟨hs, rfl⟩
      simpa using ih.step hmem

private lemma walk_append_right {G : Type*} [Group G] (S : Set G) (m : ℕ)
    {a : ℕ} {x : G × Multiplicative (ZMod m)} {y1 : G}
    (h1 : Walk (axes S m) a x (y1, x.2)) :
    ∀ {b : ℕ} {y2 : Multiplicative (ZMod m)},
      Walk (cycGen m) b x.2 y2 → Walk (axes S m) (a + b) x (y1, y2)
  | _, _, .nil _ => by simpa using h1
  | _, _, .step p hs => by
      have ih := walk_append_right S m h1 p
      have hmem : (((1 : G), _) : G × Multiplicative (ZMod m)) ∈ axes S m :=
        Or.inr ⟨rfl, hs⟩
      simpa [Nat.add_assoc] using ih.step hmem

private lemma walk_combine {G : Type*} [Group G] (S : Set G) (m : ℕ)
    {a b : ℕ} {x y : G × Multiplicative (ZMod m)}
    (h1 : Walk S a x.1 y.1) (h2 : Walk (cycGen m) b x.2 y.2) :
    Walk (axes S m) (a + b) x y := by
  have hl : Walk (axes S m) a x (y.1, x.2) := walk_lift_left S m x.2 h1
  simpa using walk_append_right S m hl h2

private lemma walk_cyc_pos (m : ℕ) (u : Multiplicative (ZMod m)) :
    ∀ k : ℕ, Walk (cycGen m) k u (u * Multiplicative.ofAdd (k : ZMod m))
  | 0 => by simpa using Walk.nil (S := cycGen m) u
  | k + 1 => by
      have ih := walk_cyc_pos m u k
      have hmem : Multiplicative.ofAdd (1 : ZMod m) ∈ cycGen m := Or.inl rfl
      have hst := ih.step hmem
      have heq : u * Multiplicative.ofAdd (k : ZMod m) * Multiplicative.ofAdd (1 : ZMod m) =
          u * Multiplicative.ofAdd ((k + 1 : ℕ) : ZMod m) := by
        rw [mul_assoc, ← ofAdd_add, Nat.cast_add, Nat.cast_one]
      rwa [heq] at hst

private lemma walk_cyc_neg (m : ℕ) (u : Multiplicative (ZMod m)) :
    ∀ k : ℕ, Walk (cycGen m) k u (u * Multiplicative.ofAdd (-(k : ZMod m)))
  | 0 => by simpa using Walk.nil (S := cycGen m) u
  | k + 1 => by
      have ih := walk_cyc_neg m u k
      have hmem : Multiplicative.ofAdd (-1 : ZMod m) ∈ cycGen m := Or.inr rfl
      have hst := ih.step hmem
      have heq : u * Multiplicative.ofAdd (-(k : ZMod m)) * Multiplicative.ofAdd (-1 : ZMod m) =
          u * Multiplicative.ofAdd (-((k + 1 : ℕ) : ZMod m)) := by
        rw [mul_assoc, ← ofAdd_add, Nat.cast_add, Nat.cast_one]
        congr 2
        ring
      rwa [heq] at hst

private lemma walk_cyc_decomp (m : ℕ) :
    ∀ {b : ℕ} {u v : Multiplicative (ZMod m)},
      Walk (cycGen m) b u v →
      ∃ p q : ℕ, p + q = b ∧ v = u * Multiplicative.ofAdd ((p : ZMod m) - (q : ZMod m))
  | _, _, _, .nil u => ⟨0, 0, rfl, by simp⟩
  | _, _, _, .step w hs => by
      obtain ⟨p, q, hpq, hv⟩ := walk_cyc_decomp m w
      rcases hs with rfl | rfl
      · refine ⟨p + 1, q, by omega, ?_⟩
        rw [hv, mul_assoc, ← ofAdd_add, Nat.cast_add, Nat.cast_one]
        congr 2
        ring
      · refine ⟨p, q + 1, by omega, ?_⟩
        rw [hv, mul_assoc, ← ofAdd_add, Nat.cast_add, Nat.cast_one]
        congr 2
        ring

private lemma shortest_cyc_endpoints (m : ℕ) {b : ℕ} {u v : Multiplicative (ZMod m)}
    (hw : Walk (cycGen m) b u v) (hmin : ∀ k < b, ¬ Walk (cycGen m) k u v) :
    v = u * Multiplicative.ofAdd (b : ZMod m) ∨
      v = u * Multiplicative.ofAdd (-(b : ZMod m)) := by
  obtain ⟨p, q, hpq, hv⟩ := walk_cyc_decomp m hw
  by_cases hle : q ≤ p
  · have hsub : ((p - q : ℕ) : ZMod m) = (p : ZMod m) - (q : ZMod m) := Nat.cast_sub hle
    have hshort : Walk (cycGen m) (p - q) u v := by
      rw [hv, ← hsub]
      exact walk_cyc_pos m u (p - q)
    have hnotlt : ¬ p - q < b := fun hlt => hmin (p - q) hlt hshort
    have hq0 : q = 0 := by omega
    have hpb : p = b := by omega
    left
    rw [hv, hq0, hpb, Nat.cast_zero, sub_zero]
  · have hle' : p ≤ q := by omega
    have hsub : -((q - p : ℕ) : ZMod m) = (p : ZMod m) - (q : ZMod m) := by
      rw [Nat.cast_sub hle']
      ring
    have hshort : Walk (cycGen m) (q - p) u v := by
      rw [hv, ← hsub]
      exact walk_cyc_neg m u (q - p)
    have hnotlt : ¬ q - p < b := fun hlt => hmin (q - p) hlt hshort
    have hp0 : p = 0 := by omega
    have hqb : q = b := by omega
    right
    rw [hv, hp0, hqb, Nat.cast_zero, zero_sub]

end OMA.S_mo_90923

theorem OMA.solution : type_of% @OMA.S_mo_90923.main := by
  intro G _ _ S _ hgen m _ x r
  classical
  let dG : G → ℕ := fun g => Nat.find (hgen x.1 g)
  have hdG_walk : ∀ g, OMA.S_mo_90923.Walk S (dG g) x.1 g := fun g =>
    Nat.find_spec (hgen x.1 g)
  have hdG_min : ∀ g a, OMA.S_mo_90923.Walk S a x.1 g → dG g ≤ a := fun g _ h =>
    Nat.find_min' (hgen x.1 g) h
  have hfiber : ∀ y : OMA.S_mo_90923.Sphere (OMA.S_mo_90923.axes S m) x r,
      y.1.2 = x.2 * Multiplicative.ofAdd ((r - dG y.1.1 : ℕ) : ZMod m) ∨
      y.1.2 = x.2 * Multiplicative.ofAdd (-((r - dG y.1.1 : ℕ) : ZMod m)) := by
    intro ⟨y, hyw, hymin⟩
    obtain ⟨a, b, hab, h1, h2⟩ := OMA.S_mo_90923.walk_split S m hyw
    have ha_ge : dG y.1 ≤ a := hdG_min y.1 a h1
    have ha_eq : a = dG y.1 := by
      by_contra hne
      have hlt : dG y.1 + b < r := by omega
      exact hymin (dG y.1 + b) hlt (OMA.S_mo_90923.walk_combine S m (hdG_walk y.1) h2)
    have hb_eq : b = r - dG y.1 := by omega
    subst hb_eq
    apply OMA.S_mo_90923.shortest_cyc_endpoints m h2
    intro k hk hwk
    have hlt : a + k < r := by omega
    exact hymin (a + k) hlt (OMA.S_mo_90923.walk_combine S m h1 hwk)
  let φ : OMA.S_mo_90923.Sphere (OMA.S_mo_90923.axes S m) x r → G × Bool := fun y =>
    (y.1.1, decide (y.1.2 = x.2 * Multiplicative.ofAdd ((r - dG y.1.1 : ℕ) : ZMod m)))
  have hφ_inj : Function.Injective φ := by
    intro y z hyz
    have h1 : y.1.1 = z.1.1 := congrArg (Prod.fst : G × Bool → G) hyz
    have h2 : decide (y.1.2 = x.2 * Multiplicative.ofAdd ((r - dG y.1.1 : ℕ) : ZMod m)) =
        decide (z.1.2 = x.2 * Multiplicative.ofAdd ((r - dG z.1.1 : ℕ) : ZMod m)) :=
      congrArg (Prod.snd : G × Bool → Bool) hyz
    apply Subtype.ext
    apply Prod.ext h1
    by_cases hy : y.1.2 = x.2 * Multiplicative.ofAdd ((r - dG y.1.1 : ℕ) : ZMod m)
    · have hz : z.1.2 = x.2 * Multiplicative.ofAdd ((r - dG z.1.1 : ℕ) : ZMod m) := by
        simpa [hy] using h2.symm
      rw [hy, hz, h1]
    · have hz : z.1.2 ≠ x.2 * Multiplicative.ofAdd ((r - dG z.1.1 : ℕ) : ZMod m) := by
        simpa [hy] using h2.symm
      have hy' := (hfiber y).resolve_left hy
      have hz' := (hfiber z).resolve_left hz
      rw [hy', hz', h1]
  calc Nat.card (OMA.S_mo_90923.Sphere (OMA.S_mo_90923.axes S m) x r)
      ≤ Nat.card (G × Bool) := Nat.card_le_card_of_injective φ hφ_inj
    _ = Fintype.card (G × Bool) := Nat.card_eq_fintype_card
    _ = 2 * Fintype.card G := by
        rw [Fintype.card_prod, Fintype.card_bool]
        ring
