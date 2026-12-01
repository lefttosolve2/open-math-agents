import OMAStatements.S_mo_488706
import Mathlib

/-! Proof. Write `S d` for the permutations whose graph contains the cell set `d`. A permutation is
admissible iff its graph contains no forbidden pattern, so `count n = #(⋂_{d ∈ patterns} (S d)ᶜ)`, and
inclusion–exclusion (`Finset.inclusion_exclusion_card_inf_compl`) gives
`∑_{t ⊆ patterns} (-1)^{|t|} #(⋂_{d ∈ t} S d)`, where `⋂_{d ∈ t} S d = S (⋃ t)`.
Finally `#(S s) = weight s`: if `s` is not a partial injection no permutation contains it; otherwise
fix one extension `π₀` (`Equiv.extendSubtype`), and `σ ↦ π₀ σ` is a bijection from the permutations
supported off the rows of `s` (`permsOfFinset`, of size `(n - |s|)!`) onto `S s`. -/

namespace OMA.P488706

theorem card_extend {n : ℕ} (s : Finset (Fin n × Fin n)) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ p ∈ s, π p.1 = p.2)).card =
      if (Function.Injective (fun p : s => p.val.1) ∧ Function.Injective (fun p : s => p.val.2))
      then (n - s.card).factorial else 0 := by
  classical
  split_ifs with hc
  · obtain ⟨hc1, hc2⟩ := hc
    set A := s.image Prod.fst with hA
    set B := s.image Prod.snd with hB
    let f1 : s → {x // x ∈ A} := fun p => ⟨p.1.1, Finset.mem_image_of_mem _ p.2⟩
    let f2 : s → {y // y ∈ B} := fun p => ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩
    have hf1 : Function.Bijective f1 := by
      refine ⟨fun p q h => hc1 (congrArg Subtype.val h), fun x => ?_⟩
      obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp x.2
      exact ⟨⟨p, hp⟩, Subtype.ext hpx⟩
    have hf2 : Function.Bijective f2 := by
      refine ⟨fun p q h => hc2 (congrArg Subtype.val h), fun y => ?_⟩
      obtain ⟨p, hp, hpy⟩ := Finset.mem_image.mp y.2
      exact ⟨⟨p, hp⟩, Subtype.ext hpy⟩
    let e : {x // x ∈ A} ≃ {y // y ∈ B} :=
      (Equiv.ofBijective f1 hf1).symm.trans (Equiv.ofBijective f2 hf2)
    let π0 : Equiv.Perm (Fin n) := e.extendSubtype
    have hπ0 : ∀ p ∈ s, π0 p.1 = p.2 := by
      intro p hp
      have hpA : p.1 ∈ A := Finset.mem_image_of_mem _ hp
      have h1 : (Equiv.ofBijective f1 hf1).symm ⟨p.1, hpA⟩ = ⟨p, hp⟩ := by
        rw [Equiv.symm_apply_eq]
        rfl
      show e.extendSubtype p.1 = p.2
      rw [Equiv.extendSubtype_apply_of_mem e p.1 hpA]
      simp only [e, Equiv.trans_apply, h1]
      rfl
    have hAcard : A.card = s.card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq h
      have := hc1 (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h
      simpa using this
    have hcompl : Aᶜ.card = n - s.card := by
      rw [Finset.card_compl, Fintype.card_fin, hAcard]
    rw [← hcompl, ← card_perms_of_finset]
    symm
    refine Finset.card_nbij' (fun σ => π0 * σ) (fun π => π0⁻¹ * π) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p hp
      have hpA : p.1 ∈ A := Finset.mem_image_of_mem _ hp
      have hfix : σ p.1 = p.1 := by
        by_contra hne
        exact (Finset.mem_compl.mp (mem_perms_of_finset_iff.mp hσ hne)) hpA
      rw [Equiv.Perm.mul_apply, hfix, hπ0 p hp]
    · intro π hπ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      rw [Finset.mem_coe, mem_perms_of_finset_iff]
      intro x hx
      rw [Finset.mem_compl]
      intro hxA
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxA
      apply hx
      rw [Equiv.Perm.mul_apply, hπ p hp, ← hπ0 p hp]
      exact π0.symm_apply_apply p.1
    · intro σ _
      simp only [inv_mul_cancel_left]
    · intro π _
      simp only [mul_inv_cancel_left]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ
    apply hc
    refine ⟨fun p q h => ?_, fun p q h => ?_⟩
    · have h' : p.1.1 = q.1.1 := h
      have h2 : p.1.2 = q.1.2 := by
        rw [← hπ p.1 p.2, ← hπ q.1 q.2, h']
      exact Subtype.ext (Prod.ext h' h2)
    · have h' : p.1.2 = q.1.2 := h
      have h1 : p.1.1 = q.1.1 := π.injective (by rw [hπ p.1 p.2, hπ q.1 q.2]; exact h')
      exact Subtype.ext (Prod.ext h1 h')

end OMA.P488706

open OMA.S_mo_488706 in
theorem OMA.solution : type_of% @OMA.S_mo_488706.main := by
  intro n
  classical
  set S : Finset (Cell n) → Finset (Equiv.Perm (Fin n)) :=
    fun d => Finset.univ.filter (fun π => ∀ p ∈ d, π p.1 = p.2) with hS
  have hadm : ∀ π : Equiv.Perm (Fin n),
      Admissible π ↔ ∀ d ∈ patterns n, ¬ ∀ p ∈ d, π p.1 = p.2 := by
    intro π
    constructor
    · rintro ⟨hfix, hadj⟩ d hd hG
      unfold patterns at hd
      rw [Finset.mem_filter] at hd
      rcases hd.2 with ⟨i, rfl⟩ | ⟨i, j, u, v, hij, huv, rfl⟩
      · exact hfix i (hG (i, i) (by simp))
      · have hu : π i = u := hG (i, u) (by simp)
        have hv : π j = v := hG (j, v) (by simp)
        have := hadj i j hij
        rw [hu, hv] at this
        unfold Nat.dist at this
        omega
    · intro h
      refine ⟨fun i hi => ?_, fun i j hij => ?_⟩
      · apply h {(i, i)}
        · unfold patterns
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨i, rfl⟩⟩
        · intro p hp
          rw [Finset.mem_singleton] at hp
          subst hp
          exact hi
      · by_contra hle
        have hne : (π i).val ≠ (π j).val := by
          intro e
          have := π.injective (Fin.ext e)
          rw [this] at hij
          omega
        have hcons : (π i).val + 1 = (π j).val ∨ (π j).val + 1 = (π i).val := by
          unfold Nat.dist at hle
          omega
        apply h {(i, π i), (j, π j)}
        · unfold patterns
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨i, j, π i, π j, hij, hcons, rfl⟩⟩
        · intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> rfl
  have h1 : (count n : ℤ) = (((patterns n).inf fun d => (S d)ᶜ).card : ℤ) := by
    unfold count
    congr 2
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inf, Finset.mem_compl,
      hS, hadm]
  have h2 : ∀ t : Finset (Finset (Cell n)), t.inf S = S (t.biUnion id) := by
    intro t
    ext π
    simp only [Finset.mem_inf, hS, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, id]
    constructor
    · rintro h p ⟨d, hd, hp⟩
      exact h d hd p hp
    · intro h d hd p hp
      exact h p ⟨d, hd, hp⟩
  have h3 : ∀ s : Finset (Cell n), ((S s).card : ℤ) = weight s := by
    intro s
    rw [hS]
    simp only
    rw [OMA.P488706.card_extend s]
    unfold weight Compatible
    split_ifs <;> simp_all
  rw [h1, Finset.inclusion_exclusion_card_inf_compl]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [h2, h3]
