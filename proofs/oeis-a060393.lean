import OMAStatements.S_oeis_a060393

/-! OEIS A060393: the sequence is well defined. For every prime p, the Chinese remainder theorem gives m >= 2 with p | m such that no prime q < p divides any value j^2 + j + m (modulo q, the map j -> -(j^2+j) is not surjective, since j = 0 and j = -1 collide). The least such m and the least k with p | k^2 + k + m are then unique. -/

namespace A060393Proof
open OMA.S_oeis_a060393

/-- Modulo a prime `q`, some residue `r` is never of the form `-(j^2+j)`. -/
theorem good_residue (q : ℕ) (hq : q.Prime) : ∃ r : ℕ, ∀ j : ℕ, ¬ q ∣ j ^ 2 + j + r := by
  have := Fact.mk hq
  let g : ZMod q → ZMod q := fun x => -(x ^ 2 + x)
  have hni : ¬ Function.Injective g := by
    intro h
    have h0 : g 0 = g (-1) := by simp [g]
    have := h h0
    have h1 : ((1 : ℕ) : ZMod q) = 0 := by
      have : (0 : ZMod q) + 1 = -1 + 1 := by rw [this]
      simpa using this
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
  have hns : ¬ Function.Surjective g := fun h => hni (Finite.injective_iff_surjective.mpr h)
  obtain ⟨r0, hr0⟩ := not_forall.mp hns
  refine ⟨r0.val, fun j hj => hr0 ⟨(j : ZMod q), ?_⟩⟩
  rw [← ZMod.natCast_eq_zero_iff] at hj
  push_cast at hj
  rw [ZMod.natCast_zmod_val] at hj
  simp only [g]
  linear_combination -hj

theorem exists_m (p : ℕ) (hp : p.Prime) :
    ∃ m, 2 ≤ m ∧ IsSmallestEulerTrinomialPrime m p := by
  classical
  let t : Finset ℕ := (Finset.range (p + 1)).filter Nat.Prime
  let a : ℕ → ℕ := fun q => if h : q.Prime ∧ q < p then Classical.choose (good_residue q h.1) else 0
  have hs : ∀ i ∈ t, (id i : ℕ) ≠ 0 := by
    intro i hi
    simp only [t, Finset.mem_filter] at hi
    exact hi.2.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro i hi j hj hij
    simp only [t, Finset.coe_filter, Set.mem_setOf_eq] at hi hj
    exact (Nat.coprime_primes hi.2 hj.2).mpr hij
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a id t hs pp
  let P : ℕ := ∏ q ∈ t, q
  have hPq : ∀ q ∈ t, q ∣ P := fun q hq => Finset.dvd_prod_of_mem _ hq
  have hpt : p ∈ t := by simp [t, hp]
  have hP2 : 2 ≤ P := le_trans hp.two_le (Nat.le_of_dvd (Finset.prod_pos fun q hq => by
    simp only [t, Finset.mem_filter] at hq; exact hq.2.pos) (hPq p hpt))
  let m := k + P
  have hm : ∀ q ∈ t, m ≡ a q [MOD q] := by
    intro q hq
    have h1 : m ≡ k [MOD q] := by
      have := Nat.ModEq.add_left k ((Nat.modEq_zero_iff_dvd).mpr (hPq q hq))
      rwa [Nat.add_zero] at this
    exact h1.trans (hk q hq)
  refine ⟨m, le_trans hP2 (Nat.le_add_left _ _), hp, 0, ?_, ?_⟩
  · have h := hm p hpt
    simp only [a, lt_irrefl, and_false, dite_false] at h
    simpa using (Nat.modEq_zero_iff_dvd).mp h
  · intro q hq ⟨j, hj⟩
    by_contra hlt'
    have hlt : q < p := not_le.mp hlt'
    have hqt : q ∈ t := by simp [t, hq]; omega
    have h := hm q hqt
    have hspec := Classical.choose_spec (good_residue q hq)
    simp only [a, hq, hlt, and_self, dite_true] at h
    have h2 : j ^ 2 + j + m ≡ j ^ 2 + j + Classical.choose (good_residue q hq) [MOD q] :=
      Nat.ModEq.add_left _ h
    exact hspec j ((Nat.ModEq.dvd_iff h2 dvd_rfl).mp hj)

end A060393Proof

open A060393Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a060393.main := by
  intro n _
  classical
  have hp : (Nat.nth Nat.Prime (n - 1)).Prime := Nat.prime_nth_prime (n - 1)
  have hex := exists_m _ hp
  have hm := Nat.find_spec hex
  have hk : ∃ k, Nat.nth Nat.Prime (n - 1) ∣ k ^ 2 + k + Nat.find hex := by
    obtain ⟨k, hk1, _⟩ := hm.2.2
    exact ⟨k, hk1⟩
  refine ⟨Nat.find hk, ⟨Nat.find hex, hm.1, hm.2, fun m' h2 hlt h => Nat.find_min hex hlt ⟨h2, h⟩,
    Nat.find_spec hk, fun j hj => Nat.find_min hk hj⟩, ?_⟩
  rintro k' ⟨m', h2, hs, hmin', hdvd, hmin2⟩
  have hmm : m' = Nat.find hex := by
    apply le_antisymm
    · by_contra h
      exact hmin' _ hm.1 (not_le.mp h) hm.2
    · exact Nat.find_min' hex ⟨h2, hs⟩
  subst hmm
  apply le_antisymm
  · by_contra h
    exact hmin2 _ (not_le.mp h) (Nat.find_spec hk)
  · exact Nat.find_min' hk hdvd
