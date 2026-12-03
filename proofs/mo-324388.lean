import OMAStatements.S_mo_324388

open Function OMA.S_mo_324388

private def signedValue (a : ℕ → ℝ) (k : ℤ) : ℝ :=
  if k < 0 then -a k.natAbs else if k = 0 then 0 else a k.natAbs

private lemma signedValue_pos (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (k : ℤ) :
    0 < signedValue a k ↔ 0 < k := by
  unfold signedValue
  split_ifs with h₁ h₂
  · have h := ha k.natAbs
    constructor <;> intro q
    · linarith
    · omega
  · subst k
    simp
  · have h := ha k.natAbs
    have hk : 0 < k := by omega
    simp [h, hk]

private lemma signedValue_neg (a : ℕ → ℝ) (k : ℤ) :
    signedValue a (-k) = -signedValue a k := by
  by_cases h : k = 0
  · simp [h, signedValue]
  · have hn : -k ≠ 0 := by omega
    by_cases hk : k < 0
    · simp [signedValue, hn, hk, show ¬ 0 < k by omega]
    · simp [signedValue, h, hk, show ¬ k ≤ 0 by omega]

private def decode (a : ℕ → ℝ) (p : Point ℤ) : Point ℝ :=
  (signedValue a p.1, signedValue a p.2.1, signedValue a p.2.2)

private lemma decode_step (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    Semiconj (decode a) step step := by
  have hx (p : Point ℤ) : decode a (turnX p) = turnX (decode a p) := by
    by_cases h : 0 < p.1 <;>
      simp [turnX, decode, signedValue_pos a ha, h, signedValue_neg]
  have hz (p : Point ℤ) : decode a (turnZ p) = turnZ (decode a p) := by
    by_cases h : 0 < p.2.2 <;>
      simp [turnZ, decode, signedValue_pos a ha, h, signedValue_neg]
  intro p
  exact (hz _).trans (congrArg turnZ (hx p))

private noncomputable def seed (i : ℕ) (x : ℝ) : ℤ :=
  if x < 0 then -(i : ℤ) else if x = 0 then 0 else i

private noncomputable def positiveMagnitude (x : ℝ) : ℝ := if x = 0 then 1 else |x|

private lemma magnitude_pos (x : ℝ) : 0 < positiveMagnitude x := by
  by_cases h : x = 0 <;> simp [positiveMagnitude, h, abs_pos]

private lemma decode_seed (a : ℕ → ℝ) (i : ℕ) (hi : 0 < i) (x : ℝ)
    (h : a i = positiveMagnitude x) : signedValue a (seed i x) = x := by
  have hpos : (0 : ℤ) < i := by exact_mod_cast hi
  by_cases hx : x < 0
  · simp [seed, hx, signedValue, hi.ne', h, positiveMagnitude, ne_of_lt hx, abs_of_neg hx]
  · by_cases hz : x = 0
    · simp [seed, hz, signedValue]
    · have hnl : ¬ (i : ℤ) < 0 := by omega
      simp [seed, hx, hz, signedValue, hi.ne', hnl, h, positiveMagnitude, abs_of_nonneg (le_of_not_gt hx)]

private lemma seed_cases (i : ℕ) (x : ℝ) :
    seed i x = -(i : ℤ) ∨ seed i x = 0 ∨ seed i x = i := by
  unfold seed
  split_ifs <;> simp

private noncomputable def magnitudes (p : Point ℝ) (i : ℕ) : ℝ :=
  positiveMagnitude (if i = 1 then p.1 else if i = 2 then p.2.1 else p.2.2)

private noncomputable def seedPoint (p : Point ℝ) : Point ℤ :=
  (seed 1 p.1, seed 2 p.2.1, seed 3 p.2.2)

private lemma transfer_relation (p : Point ℝ) (n : ℕ)
    (hq : (step^[n]) (seedPoint p) = seedPoint p) : (step^[n]) p = p := by
  have hp : decode (magnitudes p) (seedPoint p) = p := by
    rcases p with ⟨x,y,z⟩
    exact congrArg₂ Prod.mk
      (decode_seed _ 1 (by decide) x rfl)
      (congrArg₂ Prod.mk (decode_seed _ 2 (by decide) y rfl)
        (decode_seed _ 3 (by decide) z rfl))
  have hs := (decode_step (magnitudes p) (fun i => magnitude_pos _)).iterate_right n (seedPoint p)
  rw [hq, hp] at hs
  exact hs.symm

-- The certificate uses one signed label per nonzero coordinate; zero is its own label.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma mixed_relation (p : Point ℝ) : (step^[105]) p = p := by
  apply transfer_relation
  rcases seed_cases 1 p.1 with h₁ | h₁ | h₁ <;>
    rcases seed_cases 2 p.2.1 with h₂ | h₂ | h₂ <;>
    rcases seed_cases 3 p.2.2 with h₃ | h₃ | h₃ <;>
    dsimp [seedPoint] <;> rw [h₁, h₂, h₃] <;> decide

private lemma seed_nonzero_cases (i : ℕ) (x : ℝ) (h : x ≠ 0) :
    seed i x = -(i : ℤ) ∨ seed i x = i := by
  by_cases hx : x < 0 <;> simp [seed, hx, h]

set_option maxRecDepth 4096 in
private lemma mixed_relation_off_boundaries (p : Point ℝ)
    (hx : p.1 ≠ 0) (hy : p.2.1 ≠ 0) (hz : p.2.2 ≠ 0) : (step^[15]) p = p := by
  apply transfer_relation
  rcases seed_nonzero_cases 1 p.1 hx with h₁ | h₁ <;>
    rcases seed_nonzero_cases 2 p.2.1 hy with h₂ | h₂ <;>
    rcases seed_nonzero_cases 3 p.2.2 hz with h₃ | h₃ <;>
    dsimp [seedPoint] <;> rw [h₁, h₂, h₃] <;> decide

private lemma mapsX : Set.MapsTo (@turnX ℝ _ _ _ _) sphere sphere := by
  rintro ⟨x,y,z⟩ hp
  change x ^ 2 + y ^ 2 + z ^ 2 = 1 at hp
  by_cases hx : 0 < x
  · change (if 0 < x then (x,-z,y) else (x,y,z)) ∈ sphere
    rw [if_pos hx]
    change x ^ 2 + (-z) ^ 2 + y ^ 2 = 1
    nlinarith
  · simpa [turnX, hx, sphere] using hp

private lemma mapsZ : Set.MapsTo (@turnZ ℝ _ _ _ _) sphere sphere := by
  rintro ⟨x,y,z⟩ hp
  change x ^ 2 + y ^ 2 + z ^ 2 = 1 at hp
  by_cases hz : 0 < z
  · change (if 0 < z then (-y,x,z) else (x,y,z)) ∈ sphere
    rw [if_pos hz]
    change (-y) ^ 2 + x ^ 2 + z ^ 2 = 1
    nlinarith
  · simpa [turnZ, hz, sphere] using hp

private lemma bijOn_of_fourth {α : Type} (f : α → α) (s : Set α)
    (hf : Set.MapsTo f s s) (h : ∀ p, f (f (f (f p))) = p) : Set.BijOn f s s := by
  refine ⟨hf, ?_, ?_⟩
  · intro p _ q _ hpq
    simpa only [h] using congrArg (fun x => f (f (f x))) hpq
  · intro p hp
    exact ⟨f (f (f p)), hf (hf (hf hp)), h p⟩

private lemma fourthX (p : Point ℝ) : turnX (turnX (turnX (turnX p))) = p := by
  rcases p with ⟨x,y,z⟩
  by_cases hx : 0 < x <;> simp [turnX, hx]

private lemma fourthZ (p : Point ℝ) : turnZ (turnZ (turnZ (turnZ p))) = p := by
  rcases p with ⟨x,y,z⟩
  by_cases hz : 0 < z <;> simp [turnZ, hz]

private lemma noncommuting (p : Point ℝ) (_ : p ∈ sphere)
    (hx : 0 < p.1) (hy : 0 < p.2.1) (hz : 0 < p.2.2) :
    turnZ (turnX p) ≠ turnX (turnZ p) := by
  rcases p with ⟨x,y,z⟩
  change 0 < x at hx
  change 0 < y at hy
  change 0 < z at hz
  have hny : ¬ 0 < -y := by linarith
  intro h
  have h' : z = -y := by
    simpa [turnX, turnZ, hx, hy, hz, hny] using congrArg Prod.fst h
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_324388.main := by
  exact ⟨bijOn_of_fourth turnX sphere mapsX fourthX, bijOn_of_fourth turnZ sphere mapsZ fourthZ,
    noncommuting, (fun p _ => mixed_relation p), fun p _ => mixed_relation_off_boundaries p⟩
