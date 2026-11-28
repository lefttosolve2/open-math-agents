import OMAStatements.S_oeis_a283798

-- Problem: A283798: Triangle T(n,k) read by rows: the number of symmetric q-circulant n X n {0,1}-matrices where each column sum, each row sum and the trace equal k.
-- Upstream: statements/oeis-a283798.lean (declaration OMA.S_oeis_a283798.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)

/-!
Disproof of the conjecture in OEIS A283798 (T(n,k) = binomial(n,k) for odd n).
Counterexample: n = 15, k = 3. The 455 matrices M[i][j] = [i + j in s], s a
3-subset of Z/15, are all counted (q = 14), and the 4-circulant matrix with
first row the indicator of {0, 1, 11} is counted too and is not of that form.
So T(15,3) >= 456 > 455 = binomial(15,3). (In fact T(15,3) = 475, as the
example table of the OEIS entry itself shows.)
AI-assisted (Claude).
-/

namespace OMA.P_oeis_a283798

open OMA.S_oeis_a283798

def hank (s : Finset (Fin 15)) : Mat 15 := fun i j => decide (i + j ∈ s)

def wit : Mat 15 := fun i j =>
  decide ((j.val + 11 * i.val) % 15 = 0 ∨ (j.val + 11 * i.val) % 15 = 1 ∨
    (j.val + 11 * i.val) % 15 = 11)

lemma hank_inj : Function.Injective hank := by
  intro s t h
  ext x
  have := congrFun (congrFun h 0) x
  simpa [hank] using this

lemma hank_good (s : Finset (Fin 15)) (hs : s.card = 3) : hank s ∈ good 15 3 := by
  refine ⟨⟨14, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i j i' j' hi hj
    have : i' + j' = i + j := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add]
      omega
    simp [hank, this]
  · intro i j
    simp [hank, add_comm]
  · intro i
    have : (Finset.univ.filter fun j => hank s i j = true) = s.image (fun x => x - i) := by
      ext j
      simp only [hank, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro h
        exact ⟨i + j, h, by abel⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [this, Finset.card_image_of_injective _ sub_left_injective, hs]
  · intro j
    have : (Finset.univ.filter fun i => hank s i j = true) = s.image (fun x => x - j) := by
      ext i
      simp only [hank, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro h
        exact ⟨i + j, h, by abel⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [this, Finset.card_image_of_injective _ sub_left_injective, hs]
  · have h8 : ∀ x : Fin 15, 8 * x + 8 * x = x := by decide
    have h8' : ∀ x : Fin 15, 8 * (x + x) = x := by decide
    have : (Finset.univ.filter fun i => hank s i i = true) = s.image (fun x => 8 * x) := by
      ext i
      simp only [hank, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro h
        exact ⟨i + i, h, h8' i⟩
      · rintro ⟨x, hx, rfl⟩
        rw [h8]
        exact hx
    have inj : Function.Injective (fun x : Fin 15 => 8 * x) := by
      intro a b hab
      have hab' : (8 : Fin 15) * a = 8 * b := hab
      rw [← h8 a, ← h8 b, hab']
    rw [this, Finset.card_image_of_injective _ inj, hs]

set_option maxRecDepth 100000 in
lemma wit_symm : ∀ i j : Fin 15, wit i j = wit j i := by decide

set_option maxRecDepth 100000 in
lemma wit_row : ∀ i : Fin 15, (Finset.univ.filter fun j => wit i j = true).card = 3 := by
  decide

set_option maxRecDepth 100000 in
lemma wit_tr : (Finset.univ.filter fun i : Fin 15 => wit i i = true).card = 3 := by
  decide

lemma wit_good : wit ∈ good 15 3 := by
  refine ⟨⟨4, ?_⟩, wit_symm, wit_row, ?_, wit_tr⟩
  · intro i j i' j' hi hj
    have : (j'.val + 11 * i'.val) % 15 = (j.val + 11 * i.val) % 15 := by omega
    simp [wit, this]
  · intro j
    have : (Finset.univ.filter fun i => wit i j = true)
        = (Finset.univ.filter fun i => wit j i = true) := by
      ext i
      simp [wit_symm i j]
    rw [this]
    exact wit_row j

lemma wit_ne (s : Finset (Fin 15)) : hank s ≠ wit := by
  intro h
  have h1 : hank s 0 0 = hank s 1 14 := by
    have : (0 : Fin 15) + 0 = 1 + 14 := by decide
    simp [hank, this]
  have h2 : wit 0 0 ≠ wit 1 14 := by decide
  rw [h] at h1
  exact h2 h1

lemma big : 456 ≤ T 15 3 := by
  classical
  let A : Finset (Finset (Fin 15)) := (Finset.univ : Finset (Fin 15)).powersetCard 3
  let B : Finset (Mat 15) := insert wit (A.image hank)
  have hB : B.card = 456 := by
    have hw : wit ∉ A.image hank := by
      intro hm
      obtain ⟨s, -, hs⟩ := Finset.mem_image.mp hm
      exact wit_ne s hs
    have hA : A.card = 455 := by
      simp only [A, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    rw [Finset.card_insert_of_notMem hw, Finset.card_image_of_injective _ hank_inj, hA]
  have hsub : (B : Set (Mat 15)) ⊆ good 15 3 := by
    intro M hM
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hM) with rfl | hM
    · exact wit_good
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hM
      exact hank_good s (Finset.mem_powersetCard.mp hs).2
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hB] at this
  exact this

end OMA.P_oeis_a283798

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283798.main) := by
  intro h
  have h1 := h 15 3 (by decide) (by decide)
  have h2 := OMA.P_oeis_a283798.big
  rw [h1] at h2
  exact absurd h2 (by decide)
