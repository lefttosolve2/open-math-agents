import OMAStatements.S_mo_329901

namespace OMA.S_mo_329901
open Matrix CongruenceSubgroup ModularGroup
open scoped MatrixGroups

lemma cand_mono (k : ℕ) : ∀ x ∈ candidates k, x ∈ candidates (k+1) := by
  intro x hx; simp [candidates, hx]

lemma cand_mono' (k j : ℕ) : ∀ x ∈ candidates k, x ∈ candidates (k+j) := by
  induction j with
  | zero => simp
  | succ j ih => intro x hx; exact cand_mono _ _ (ih x hx)

lemma cand_mul (a : ℕ) : ∀ b, ∀ x ∈ candidates a, ∀ y ∈ candidates b, x * y ∈ candidates (b + a) := by
  induction a with
  | zero => intro b x hx y hy; simp [candidates] at hx; subst hx; simpa using hy
  | succ a ih =>
    intro b x hx y hy
    simp only [candidates, List.mem_append, List.mem_map] at hx
    rw [← Nat.add_assoc]
    rcases hx with (hx | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · exact cand_mono _ _ (ih b x hx y hy)
    · simp only [candidates, List.mem_append, List.mem_map]
      exact Or.inl (Or.inr ⟨z * y, ih b z hz y hy, by rw [mul_assoc]⟩)
    · simp only [candidates, List.mem_append, List.mem_map]
      exact Or.inr ⟨z * y, ih b z hz y hy, by rw [mul_assoc]⟩

lemma part2 (M : ℕ) (g w : ZGroup) : reduce M g = reduce M w ↔ g⁻¹ * w ∈ Gamma M := by
  rw [Gamma_mem']
  change _ ↔ reduce M (g⁻¹ * w) = 1
  rw [map_mul, map_inv, inv_mul_eq_one]

lemma reach (M : ℕ) [NeZero M] (g : ZGroup) : ∃ k, ∃ w ∈ candidates k, reduce M w = reduce M g := by
  have h1 : reduce M g ∈ Subgroup.closure {reduce M S, reduce M T} := by
    have : reduce M g ∈ (Subgroup.closure {S, T}).map (reduce M) := by
      rw [SpecialLinearGroup.SL2Z_generators]; exact ⟨g, trivial, rfl⟩
    rw [MonoidHom.map_closure] at this
    simpa [Set.image_insert_eq] using this
  have h2 : reduce M g ∈ Submonoid.closure {reduce M S, reduce M T} := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]; exact h1
  suffices H : ∀ x ∈ Submonoid.closure {reduce M S, reduce M T}, ∃ k, ∃ w ∈ candidates k, reduce M w = x from H _ h2
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, S, by simp [candidates], rfl⟩
    · exact ⟨1, T, by simp [candidates], rfl⟩
  | one => exact ⟨0, 1, by simp [candidates], by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, u, hu, rfl⟩ := hx
    obtain ⟨b, v, hv, rfl⟩ := hy
    exact ⟨b + a, u * v, cand_mul a b u hu v hv, by simp⟩


noncomputable def F (M : ℕ) [NeZero M] (k : ℕ) : Finset (SL(2, ZMod M)) :=
  ((candidates k).map (reduce M)).toFinset

lemma memF (M : ℕ) [NeZero M] (k : ℕ) (x) : x ∈ F M k ↔ ∃ w ∈ candidates k, reduce M w = x := by
  simp [F]

lemma memF_succ (M : ℕ) [NeZero M] (k : ℕ) (x) : x ∈ F M (k+1) ↔
    x ∈ F M k ∨ (reduce M S)⁻¹ * x ∈ F M k ∨ (reduce M T)⁻¹ * x ∈ F M k := by
  simp only [memF, candidates, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨w, (hw | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr (Or.inl ⟨z, hz, by simp⟩)
    · exact Or.inr (Or.inr ⟨z, hz, by simp⟩)
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, hx⟩ | ⟨w, hw, hx⟩)
    · exact ⟨w, Or.inl (Or.inl hw), rfl⟩
    · exact ⟨S * w, Or.inl (Or.inr ⟨w, hw, rfl⟩), by rw [map_mul, hx, mul_inv_cancel_left]⟩
    · exact ⟨T * w, Or.inr ⟨w, hw, rfl⟩, by rw [map_mul, hx, mul_inv_cancel_left]⟩

lemma F_sub (M : ℕ) [NeZero M] (k j : ℕ) : F M k ⊆ F M (k + j) := by
  intro x hx
  rw [memF] at *
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨w, cand_mono' k j w hw, rfl⟩

lemma F_stable (M : ℕ) [NeZero M] (k : ℕ) (h : F M k = F M (k+1)) : ∀ j, F M (k + j) = F M k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    ext x
    rw [← Nat.add_assoc, memF_succ, ih, ← memF_succ, ← h]

lemma card_SL (M : ℕ) [NeZero M] : Fintype.card (SL(2, ZMod M)) ≤ M ^ 4 := by
  have := Fintype.card_le_of_injective
    (fun x : SL(2, ZMod M) => (fun i j => (x : Matrix (Fin 2) (Fin 2) (ZMod M)) i j : Fin 2 → Fin 2 → ZMod M))
    (fun a b h => Subtype.ext (by funext i j; exact congrFun (congrFun h i) j))
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card] at this
  calc _ ≤ _ := this
    _ = M ^ 4 := by simp; ring

lemma F_final (M : ℕ) [NeZero M] (j : ℕ) : F M j ⊆ F M (M ^ 4) := by
  have hex : ∃ k < M ^ 4, F M k = F M (k+1) := by
    by_contra hne
    push Not at hne
    have hc : ∀ k ≤ M ^ 4, k + 1 ≤ (F M k).card := by
      intro k
      induction k with
      | zero => intro _; simp only [zero_add, Finset.one_le_card]; exact ⟨1, (memF M 0 1).2 ⟨1, by simp [candidates], by simp⟩⟩
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hss : F M k ⊂ F M (k+1) := Finset.ssubset_iff_subset_ne.2 ⟨F_sub M k 1, hne k (by omega)⟩
        have := Finset.card_lt_card hss
        omega
    have h1 := hc (M ^ 4) le_rfl
    have h2 := Finset.card_le_univ (F M (M ^ 4))
    have h3 := card_SL M
    omega
  obtain ⟨k, hk, hkk⟩ := hex
  have e1 := F_stable M k hkk (j + M ^ 4 - k)
  have e2 := F_stable M k hkk (M ^ 4 - k)
  have : k + (j + M ^ 4 - k) = j + (M ^ 4) := by omega
  rw [this] at e1
  have : k + (M ^ 4 - k) = M ^ 4 := by omega
  rw [this] at e2
  rw [e2, ← e1]
  exact F_sub M j (M ^ 4)

end OMA.S_mo_329901

open OMA.S_mo_329901 CongruenceSubgroup in
theorem OMA.solution : type_of% @OMA.S_mo_329901.main := by
  intro N M hM hNM
  have : NeZero M := ⟨by omega⟩
  refine ⟨?_, part2 M⟩
  intro g hg
  obtain ⟨k, w, hw, hwg⟩ := reach M g
  have hmem : reduce M g ∈ F M (M ^ 4) := F_final M k ((memF M k _).2 ⟨w, hw, hwg⟩)
  obtain ⟨w', hw', hw'g⟩ := (memF M _ _).1 hmem
  have hgw : g⁻¹ * w' ∈ Gamma M := (part2 M g w').1 hw'g.symm
  refine ⟨w', hw', ?_, hgw⟩
  have hle : g⁻¹ * w' ∈ Gamma N := by
    rw [Gamma_mem] at hgw ⊢
    obtain ⟨a, b, c, d⟩ := hgw
    have key : ∀ (z : ℤ) (u : ZMod M), (z : ZMod M) = u → (z : ZMod N) = ZMod.castHom hNM (ZMod N) u := by
      intro z u h; rw [← h, map_intCast]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [key _ _ a, map_one]
    · rw [key _ _ b, map_zero]
    · rw [key _ _ c, map_zero]
    · rw [key _ _ d, map_one]
  have := mul_mem hg hle
  simpa using this
