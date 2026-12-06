import OMAStatements.S_mse_2861089

/-!
# Proof of MSE 2861089

Proves the binomial upper bound `R(a + 1, b + 1) ≤ C(a + b, a)` for finite two-coloured
complete graphs by induction on `a + b`, and deduces the `4^n` bound via `C(2n, n) ≤ 4^n`.
-/

namespace OMA.S_mse_2861089.Proof

private lemma mono_insert {V : Type} [DecidableEq V] {colour : V → V → Bool}
    (hsym : ∀ x y, colour x y = colour y x) {c : Bool} {v : V} {t : Finset V}
    (ht : monochromatic colour c t) (hv : ∀ w ∈ t, colour v w = c) :
    monochromatic colour c (insert v t) := by
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hxt <;>
    rcases Finset.mem_insert.mp hy with rfl | hyt
  · exact absurd rfl hxy
  · exact hv y hyt
  · rw [hsym]
    exact hv x hxt
  · exact ht x hxt y hyt hxy

private lemma choose_ramsey {V : Type} [DecidableEq V] (colour : V → V → Bool)
    (hsym : ∀ x y, colour x y = colour y x) :
    ∀ k a b : ℕ, a + b = k → ∀ s : Finset V, (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ monochromatic colour false t) := by
  intro k
  induction k with
  | zero =>
    intro a b hab s hs
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha
    subst hb
    simp only [Nat.zero_add, Nat.choose_self] at hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨v, hv⟩
    left
    refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | succ k ih =>
    intro a b hab s hs
    rcases a with _ | a
    · have hpos : 0 < (0 + b).choose 0 := by simp
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨v, hv⟩
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · rcases b with _ | b
      · have hpos : 0 < ((a + 1) + 0).choose (a + 1) := by simp
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨v, hv⟩
        right
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
        intro x hx y hy hxy
        simp only [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      · have hchoose_pos : 0 < ((a + 1) + (b + 1)).choose (a + 1) :=
          Nat.choose_pos (by omega)
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨v, hv⟩
        let s' := s.erase v
        let sT := s'.filter (fun w => colour v w = true)
        let sF := s'.filter (fun w => colour v w = false)
        have hsplit : sT.card + sF.card = s'.card := by
          have hdisj : Disjoint sT sF := by
            refine Finset.disjoint_left.mpr ?_
            intro w hwT hwF
            have hT := (Finset.mem_filter.mp hwT).2
            have hF := (Finset.mem_filter.mp hwF).2
            rw [hT] at hF
            exact absurd hF (by decide)
          have hunion : sT ∪ sF = s' := by
            ext w
            simp only [sT, sF, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h
              cases hc : colour v w
              · right; exact ⟨h, rfl⟩
              · left; exact ⟨h, rfl⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hcard_s' : s'.card = s.card - 1 := Finset.card_erase_of_mem hv
        have hpascal : ((a + 1) + (b + 1)).choose (a + 1) =
            (a + (b + 1)).choose a + (a + (b + 1)).choose (a + 1) := by
          rw [show (a + 1) + (b + 1) = (a + b + 1) + 1 by omega,
            show a + (b + 1) = a + b + 1 by omega]
          exact Nat.choose_succ_succ (a + b + 1) a
        by_cases hT : (a + (b + 1)).choose a ≤ sT.card
        · rcases ih a (b + 1) (by omega) sT hT with
              ⟨t, hts, hcard, hmono⟩ | ⟨t, hts, hcard, hmono⟩
          · left
            have hts' : t ⊆ s' := hts.trans (Finset.filter_subset _ _)
            have hvnot : v ∉ t := fun hvt => (Finset.mem_erase.mp (hts' hvt)).1 rfl
            refine ⟨insert v t,
              Finset.insert_subset_iff.mpr ⟨hv, hts'.trans (Finset.erase_subset _ _)⟩,
              ?_, ?_⟩
            · rw [Finset.card_insert_eq_ite, if_neg hvnot]
              omega
            · exact mono_insert hsym hmono (fun w hw => (Finset.mem_filter.mp (hts hw)).2)
          · right
            exact ⟨t, hts.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)),
              by omega, hmono⟩
        · have hF : (a + (b + 1)).choose (a + 1) ≤ sF.card := by omega
          rw [show a + (b + 1) = (a + 1) + b by omega] at hF
          rcases ih (a + 1) b (by omega) sF hF with
              ⟨t, hts, hcard, hmono⟩ | ⟨t, hts, hcard, hmono⟩
          · left
            exact ⟨t, hts.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)),
              by omega, hmono⟩
          · right
            have hts' : t ⊆ s' := hts.trans (Finset.filter_subset _ _)
            have hvnot : v ∉ t := fun hvt => (Finset.mem_erase.mp (hts' hvt)).1 rfl
            refine ⟨insert v t,
              Finset.insert_subset_iff.mpr ⟨hv, hts'.trans (Finset.erase_subset _ _)⟩,
              ?_, ?_⟩
            · rw [Finset.card_insert_eq_ite, if_neg hvnot]
              omega
            · exact mono_insert hsym hmono (fun w hw => (Finset.mem_filter.mp (hts hw)).2)

end OMA.S_mse_2861089.Proof

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  refine ⟨?_, ?_⟩
  · intro a b s hs
    exact OMA.S_mse_2861089.Proof.choose_ramsey colour hsym (a + b) a b rfl s hs
  · intro n s hs
    have hsum : (2 * n).choose n ≤ 4 ^ n := by
      have h1 : (2 * n).choose n ≤ ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      rw [Nat.sum_range_choose] at h1
      calc
        (2 * n).choose n ≤ 2 ^ (2 * n) := h1
        _ = (2 ^ 2) ^ n := by rw [pow_mul]
        _ = 4 ^ n := by norm_num
    have hbin : (n + n).choose n ≤ s.card := by
      rw [show n + n = 2 * n by omega]
      exact hsum.trans hs
    rcases OMA.S_mse_2861089.Proof.choose_ramsey colour hsym (n + n) n n rfl s hbin with
        ⟨t, hts, hcard, hmono⟩ | ⟨t, hts, hcard, hmono⟩
    · exact ⟨true, t, hts, hcard, hmono⟩
    · exact ⟨false, t, hts, hcard, hmono⟩
